#![cfg(all(target_os = "macos", target_arch = "x86_64"))]

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

const TARGET: &str = "x86_64-apple-darwin";
const LOCK: &str = "package.x86_64-apple-darwin.lock";
const TEXT: usize = 4096;
// push rbp; mov rbp, rsp; call main; movzx eax, al; pop rbp; ret
const ENTRY: usize = 14;
const PROLOGUE: [u8; 4] = [0x55, 0x48, 0x89, 0xe5];

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let sequence = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "truss-macho-amd64-{}-{nonce}-{sequence}",
            std::process::id()
        ));
        fs::create_dir(&path).unwrap();
        // Dependency directories must not pass through a symbolic link.
        Self(path.canonicalize().unwrap())
    }

    // The checked amd64 lowering is shared with Linux, so its target-neutral
    // fixtures serve both systems. Host behavior has macOS fixtures.
    fn package(&self, name: &str) -> PathBuf {
        let checkout = Path::new(env!("CARGO_MANIFEST_DIR"));
        let fixtures = checkout.join("tests/fixtures");
        let source = match name {
            "stdio" | "bytes-io" | "traps" => fixtures.join("darwin-amd64").join(name),
            "regions" | "image-identity" => fixtures.join(format!("linux-{name}")),
            _ => fixtures.join("linux-amd64").join(name),
        };
        let path = self.0.join(name);
        fs::create_dir(&path).unwrap();
        for file in ["main.truss", "package.truss", LOCK] {
            fs::copy(source.join(file), path.join(file)).unwrap();
        }
        if matches!(
            name,
            "bytes" | "regions" | "owned-aggregates" | "owned-storage" | "image-identity"
        ) {
            fetch_fixture(&path);
        }
        if matches!(name, "indirect" | "mutable-loan") {
            success(
                Command::new("cp")
                    .arg("-R")
                    .arg(source.join("packages"))
                    .arg(&path),
            );
        }
        path
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn truss(command: &str, package: &Path) -> Command {
    let mut run = Command::new(env!("CARGO_BIN_EXE_truss"));
    run.arg(command).arg("--target").arg(TARGET).arg(package);
    run
}

fn fetch_fixture(package: &Path) {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    success(
        truss("fetch", package)
            .env("TRUSS_LIBRARY_ROOT", checkout)
            .args(["--offline", "--locked"]),
    );
}

fn success(command: &mut Command) -> Output {
    let output = command.output().unwrap();
    assert!(
        output.status.success(),
        "{command:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

fn word(image: &[u8], at: usize) -> usize {
    u32::from_le_bytes(image[at..at + 4].try_into().unwrap()) as usize
}

// The __text section follows the __PAGEZERO and __TEXT segment commands.
fn text_end(image: &[u8]) -> usize {
    assert_eq!(&image[176..182], b"__text");
    TEXT + word(image, 216)
}

fn calls(image: &[u8]) -> impl Iterator<Item = (usize, usize)> + '_ {
    (TEXT..text_end(image) - 4).filter_map(|site| {
        if image[site] != 0xe8 {
            return None;
        }
        let displacement = i32::from_le_bytes(image[site + 1..site + 5].try_into().unwrap());
        let target = (site + 5).checked_add_signed(displacement as isize)?;
        Some((site, target))
    })
}

fn image_path(package: &Path, name: &str) -> PathBuf {
    package.join("build").join(TARGET).join(name)
}

// Check, build, and replay the locked fixture, then verify its image.
fn locked_fixture_image(package: &Path, name: &str) -> PathBuf {
    let lock = fs::read(package.join(LOCK)).unwrap();
    success(truss("lock", package).arg("--offline"));
    assert_eq!(fs::read(package.join(LOCK)).unwrap(), lock);
    for command in ["check", "build"] {
        success(truss(command, package).args(["--offline", "--locked"]));
    }
    let path = image_path(package, name);
    let image = fs::read(&path).unwrap();
    for command in ["check", "build"] {
        success(truss(command, package).args(["--offline", "--locked", "--replay-only"]));
    }
    assert_eq!(fs::read(&path).unwrap(), image);
    let report = success(truss("verify", package).arg("--image").arg(&path));
    assert!(
        String::from_utf8_lossy(&report.stdout).contains("verified complete amd64 Mach-O image")
    );
    path
}

fn reject_image(package: &Path, modified: Vec<u8>, expected: &str) {
    let changed = package.join("mutated.macho");
    fs::write(&changed, modified).unwrap();
    let result = truss("verify", package)
        .arg("--image")
        .arg(&changed)
        .output()
        .unwrap();
    let diagnostic = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success(), "accepted a change: {expected}");
    assert!(diagnostic.contains(expected), "{diagnostic}");
}

fn run_with_input(path: &Path, package: &Path, input: &[u8]) -> Output {
    let input_path = package.join("stdin");
    fs::write(&input_path, input).unwrap();
    Command::new(path)
        .stdin(fs::File::open(input_path).unwrap())
        .output()
        .unwrap()
}

#[test]
fn amd64_macos_source_locks_checks_builds_replays_runs_and_rejects_link_changes() {
    let fixture = Fixture::new();
    for name in ["exit", "stdio"] {
        let package = fixture.package(name);
        let path = locked_fixture_image(&package, &format!("amd64-{name}"));
        let image = fs::read(&path).unwrap();
        assert_eq!(&image[..4], &[0xcf, 0xfa, 0xed, 0xfe]); // MH_MAGIC_64
        assert_eq!(&image[4..12], &[7, 0, 0, 1, 3, 0, 0, 0]); // x86-64, all
        assert_eq!(word(&image, 12), 2); // MH_EXECUTE
        assert_eq!(&image[TEXT..TEXT + 5], &[0x55, 0x48, 0x89, 0xe5, 0xe8]);
        assert!(!package.join("package.lock").exists());
        success(Command::new("codesign").arg("--verify").arg(&path));

        if name == "exit" {
            // Another target leaves this target's lock and image in place.
            let lock = fs::read(package.join(LOCK)).unwrap();
            let linux = "x86_64-unknown-linux-gnu";
            for command in ["lock", "build"] {
                success(
                    Command::new(env!("CARGO_BIN_EXE_truss"))
                        .arg(command)
                        .args(["--offline", "--target", linux])
                        .arg(&package),
                );
            }
            assert_eq!(fs::read(package.join(LOCK)).unwrap(), lock);
            let linux_image = fs::read(package.join("build").join(linux).join("amd64-exit")).unwrap();
            assert_eq!(&linux_image[..4], b"\x7fELF");
            assert_eq!(fs::read(&path).unwrap(), image);
        }

        let end = text_end(&image);
        reject_image(&package, flipped(&image, 4), "changed amd64 Mach-O image");
        reject_image(&package, flipped(&image, TEXT), "changed amd64 entry adapter");
        reject_image(&package, flipped(&image, TEXT + ENTRY), "changed amd64 program text");
        reject_image(&package, flipped(&image, image.len() - 1), "changed amd64 Mach-O image");
        if name == "stdio" {
            // The read adapter is a tail branch to its loader stub.
            let (site, adapter) = calls(&image)
                .find(|&(_, target)| target > TEXT + ENTRY && image[target] == 0xe9)
                .unwrap();
            assert!(adapter < end);
            reject_image(&package, flipped(&image, site + 1), "changed amd64 call destination");
            reject_image(&package, flipped(&image, adapter), "adapter");
            reject_image(&package, flipped(&image, adapter + 1), "adapter binding");
            reject_image(&package, flipped(&image, end), "changed amd64 import stub");
        }

        if name == "exit" {
            assert_eq!(Command::new(&path).status().unwrap().code(), Some(42));
        } else {
            for (input, expected, diagnostic) in [
                (&b"A\0BC99"[..], &b"A\0BC"[..], &b"!"[..]),
                (&b"xy"[..], &b"xy"[..], &b"!"[..]),
                (&b""[..], &b""[..], &b""[..]),
            ] {
                let response = run_with_input(&path, &package, input);
                assert_eq!(response.status.code(), Some(42));
                assert_eq!(response.stdout, expected);
                assert_eq!(response.stderr, diagnostic);
            }
        }
    }
}

fn flipped(image: &[u8], offset: usize) -> Vec<u8> {
    let mut copy = image.to_vec();
    copy[offset] ^= 1;
    copy
}

#[test]
fn amd64_macos_byte_builtins_use_buffered_streams_and_audited_adapters() {
    let fixture = Fixture::new();
    let package = fixture.package("bytes-io");
    let path = locked_fixture_image(&package, "amd64-bytes-io");
    for input in [&b"hello\n"[..], &b"\0\xff"[..], &b""[..]] {
        let response = run_with_input(&path, &package, input);
        assert_eq!(response.status.code(), Some(input.len() as i32));
        assert_eq!(response.stdout, input);
        assert_eq!(response.stderr, b"!");
    }

    // Each of the three adapters is checked by its own audited digest.
    let image = fs::read(&path).unwrap();
    let mut adapters: Vec<_> = calls(&image)
        .map(|(_, target)| target)
        .filter(|&target| image[target..target + 4] != PROLOGUE && target < text_end(&image))
        .collect();
    adapters.sort_unstable();
    adapters.dedup();
    assert_eq!(adapters.len(), 3);
    let mut names = Vec::new();
    for adapter in adapters {
        let changed = package.join("mutated.macho");
        fs::write(&changed, flipped(&image, adapter)).unwrap();
        let result = truss("verify", &package).arg("--image").arg(&changed).output().unwrap();
        assert!(!result.status.success());
        names.push(String::from_utf8_lossy(&result.stderr).trim().to_owned());
    }
    names.sort();
    assert_eq!(
        names,
        [
            "truss: changed amd64 byte_read adapter",
            "truss: changed amd64 byte_write adapter",
            "truss: changed amd64 byte_write_error adapter",
        ]
    );
}

#[test]
fn amd64_macos_unsupported_source_does_not_replace_an_existing_image() {
    let fixture = Fixture::new();
    let package = fixture.package("exit");
    success(truss("build", &package).args(["--offline", "--locked"]));
    let path = image_path(&package, "amd64-exit");
    let image = fs::read(&path).unwrap();
    fs::write(
        package.join("main.truss"),
        "function helper(input: Storage<ByteRegion>) -> Storage<ByteRegion> { input }\n\
         function main() -> UInt8 { 42 }\n",
    )
    .unwrap();
    success(truss("lock", &package).arg("--offline"));
    for command in ["check", "build"] {
        let result = truss(command, &package)
            .args(["--offline", "--locked"])
            .output()
            .unwrap();
        assert!(!result.status.success());
        let diagnostic = String::from_utf8_lossy(&result.stderr);
        assert!(
            diagnostic.contains("amd64 call ABI for helper"),
            "{diagnostic}"
        );
    }
    assert_eq!(fs::read(path).unwrap(), image);
}

// The Linux suite inspects the instructions of each of these fixtures. Here
// each one replays, verifies, and runs natively on the shared lowering.
#[test]
fn amd64_macos_checked_lowering_fixtures_replay_verify_and_run() {
    let fixture = Fixture::new();
    for name in [
        "bitwise",
        "borrowed-result",
        "bytes",
        "checked-integer",
        "compact-records",
        "indirect",
        "inline-record-array",
        "large-frame",
        "masked-modulo",
        "mutable-loan",
        "owned-aggregates",
        "owned-storage",
        "record-storage",
        "self-hosted-record-array",
        "signed-integer",
        "typed-sequence",
        "wide-arguments",
    ] {
        let package = fixture.package(name);
        let manifest = fs::read_to_string(package.join("package.truss")).unwrap();
        let image = manifest.split('"').nth(1).unwrap();
        let path = locked_fixture_image(&package, image);
        let result = Command::new(&path).output().unwrap();
        assert_eq!(result.status.code(), Some(42), "{name}");
        assert!(result.stdout.is_empty() && result.stderr.is_empty(), "{name}");
    }
}

#[test]
fn amd64_macos_rejects_local_call_redirection() {
    let fixture = Fixture::new();
    let package = fixture.package("indirect");
    let manifest = fs::read_to_string(package.join("package.truss")).unwrap();
    let path = locked_fixture_image(&package, manifest.split('"').nth(1).unwrap());
    let image = fs::read(&path).unwrap();
    let local: Vec<_> = calls(&image)
        .filter(|&(site, target)| {
            site >= TEXT + ENTRY && image.get(target..target + 4) == Some(&PROLOGUE)
        })
        .collect();
    let (site, expected) = local[0];
    let new_target = local.iter().find(|(_, target)| *target != expected).unwrap().1;
    let mut redirected = image.clone();
    let delta = i32::try_from(new_target as i64 - (site + 5) as i64).unwrap();
    redirected[site + 1..site + 5].copy_from_slice(&delta.to_le_bytes());
    reject_image(&package, redirected, "changed amd64 call destination");
}

// The names of the adapters that an image reaches, found by changing the
// first byte of each call destination and reading the verifier's finding. A
// local function reports changed program text.
fn reached_adapters(package: &Path, image: &[u8]) -> Vec<String> {
    let mut targets: Vec<_> = calls(image)
        .map(|(_, target)| target)
        .filter(|&target| target >= TEXT + ENTRY && target < text_end(image))
        .collect();
    targets.sort_unstable();
    targets.dedup();
    let changed = package.join("mutated.macho");
    let mut names = Vec::new();
    for target in targets {
        fs::write(&changed, flipped(image, target)).unwrap();
        let result = truss("verify", package).arg("--image").arg(&changed).output().unwrap();
        assert!(!result.status.success());
        let finding = String::from_utf8_lossy(&result.stderr).trim().to_owned();
        if let Some(name) = finding
            .strip_prefix("truss: changed amd64 ")
            .and_then(|rest| rest.strip_suffix(" adapter"))
        {
            names.push(name.to_owned());
        } else {
            assert_eq!(finding, "truss: changed amd64 program text");
        }
    }
    names.sort();
    names
}

#[test]
fn amd64_macos_regions_replay_run_and_verify_mapping_adapters() {
    let fixture = Fixture::new();
    let package = fixture.package("regions");
    let path = locked_fixture_image(&package, "linux-regions");
    let image = fs::read(&path).unwrap();
    assert_eq!(reached_adapters(&package, &image), ["runtime_map", "runtime_unmap"]);

    let result = Command::new(&path).output().unwrap();
    assert_eq!(result.status.code(), Some(42));
    assert!(result.stdout.is_empty() && result.stderr.is_empty());

    let source = package.join("main.truss");
    let valid = fs::read_to_string(&source).unwrap();
    let invalid = valid.replace(
        "Memory.release(grown)",
        "Memory.release(grown)\n    Memory.release(grown)",
    );
    assert_ne!(invalid, valid);
    fs::write(source, invalid).unwrap();
    let result = truss("build", &package)
        .args(["--offline", "--locked"])
        .output()
        .unwrap();
    assert!(!result.status.success());
    assert!(
        String::from_utf8_lossy(&result.stderr).contains("may be uninitialized"),
        "{result:?}"
    );
    assert_eq!(fs::read(path).unwrap(), image);
}

#[test]
fn amd64_macos_image_identity_reads_the_loaded_uuid() {
    let fixture = Fixture::new();
    let package = fixture.package("image-identity");
    let path = locked_fixture_image(&package, "linux-image-identity");
    let image = fs::read(&path).unwrap();
    assert_eq!(reached_adapters(&package, &image), ["byte_write", "process_image_uuid"]);

    // Find LC_UUID among the load commands.
    let mut at = 32;
    let uuid = loop {
        let (command, size) = (word(&image, at), word(&image, at + 4));
        if command == 27 {
            break image[at + 8..at + 24].to_vec();
        }
        at += size;
    };
    assert!(uuid.iter().any(|&byte| byte != 0));
    let result = Command::new(&path).output().unwrap();
    assert_eq!(result.status.code(), Some(42));
    assert_eq!(result.stdout, uuid);

    reject_image(&package, flipped(&image, at + 8), "changed amd64 Mach-O image");
}

#[test]
fn amd64_macos_scoped_threads_and_channels_replay_run_and_verify() {
    let fixture = Fixture::new();
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let source = checkout.join("programs/parallel-pipeline");
    let package = fixture.0.join("parallel-pipeline");
    fs::create_dir(&package).unwrap();
    for file in ["main.truss", "worker.truss", "package.truss", LOCK] {
        fs::copy(source.join(file), package.join(file)).unwrap();
    }
    fetch_fixture(&package);
    let path = locked_fixture_image(&package, "parallel-pipeline");
    let image = fs::read(&path).unwrap();
    let adapters = reached_adapters(&package, &image);
    for runtime in [
        "runtime_channel_create",
        "runtime_channel_receive",
        "runtime_channel_reclaim",
        "runtime_channel_send",
        "runtime_thread_join",
        "runtime_thread_spawn",
    ] {
        assert!(adapters.iter().any(|name| name == runtime), "{runtime}: {adapters:?}");
    }
    for _ in 0..8 {
        let result = Command::new(&path).output().unwrap();
        assert_eq!(result.status.code(), Some(0));
        assert_eq!(
            result.stdout,
            b"parallel pipeline verified both frames, backpressure, and cancellation\n"
        );
    }
}

#[test]
fn amd64_macos_debug_traps_name_their_source_and_symbolize() {
    use std::os::unix::process::ExitStatusExt;

    let fixture = Fixture::new();
    let package = fixture.package("traps");
    let path = package.join("debug");
    success(
        truss("build", &package)
            .args(["--offline", "--locked", "--debug-traps", "-o"])
            .arg(&path),
    );
    success(truss("verify", &package).arg("--image").arg(&path));
    assert_eq!(run_with_input(&path, &package, b"A").status.code(), Some(196));
    // 122 * 3 leaves UInt8, so the checked product stops at its trap.
    assert_eq!(run_with_input(&path, &package, b"z").status.signal(), Some(4));

    let report = success(truss("symbolize", &package).arg("--image").arg(&path));
    let report = String::from_utf8(report.stdout).unwrap();
    assert!(report.contains(r#""target":"x86_64-apple-darwin""#), "{report}");
    assert!(report.contains(r#""name":"scale""#), "{report}");
    for expression in ["value * factor", "value * factor + 1"] {
        assert!(
            report.contains(&format!(r#""expression":"{expression}""#)),
            "{report}"
        );
    }

    // An ordinary build shares one trap and names no expressions.
    let plain = locked_fixture_image(&package, "amd64-traps");
    assert_eq!(run_with_input(&plain, &package, b"z").status.signal(), Some(4));
    let report = success(truss("symbolize", &package).arg("--image").arg(&plain));
    assert!(!String::from_utf8(report.stdout).unwrap().contains("arithmetic_traps"));
}
