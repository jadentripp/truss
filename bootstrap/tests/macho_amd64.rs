#![cfg(all(target_os = "macos", target_arch = "x86_64"))]

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::{
        OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
    time::{SystemTime, UNIX_EPOCH},
};

#[path = "support/compiler_package.rs"]
mod compiler_package;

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
            "stdio" | "bytes-io" | "traps" | "closed-calls" | "closed-heap" | "scalar-calls"
            | "cyclic-probe" | "byte-fold" | "packed-heap" | "rotates" | "register-leaves" => {
                fixtures.join("darwin-amd64").join(name)
            }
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
        if matches!(name, "indirect" | "mutable-loan" | "byte-fold") {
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

    // A self-hosted image names its function ranges, which its calls bind.
    let hosted = fixture.0.join("self-hosted-debug");
    success(
        Command::new(stage_one(&fixture))
            .env("PATH", "/nonexistent")
            .args(["build", "--target", TARGET, "--debug-traps"])
            .arg(&package)
            .arg("-o")
            .arg(&hosted),
    );
    assert_eq!(run_with_input(&hosted, &package, b"z").status.signal(), Some(4));
    let report = success(truss("symbolize", &package).arg("--image").arg(&hosted));
    let report = String::from_utf8(report.stdout).unwrap();
    for expression in ["value * factor", "value * factor + 1"] {
        assert!(
            report.contains(&format!(r#""expression":"{expression}""#)),
            "{report}"
        );
    }
}

// The self-hosted compiler, which the bootstrap builds once from the checkout.
fn stage_one(fixture: &Fixture) -> PathBuf {
    static IMAGE: OnceLock<Vec<u8>> = OnceLock::new();
    let image = IMAGE.get_or_init(|| {
        let fixture = Fixture::new();
        let compiler = fixture.0.join("compiler");
        compiler_package::copy_sources(&compiler);
        let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        success(truss("lock", &compiler).env("TRUSS_LIBRARY_ROOT", &checkout).arg("--offline"));
        fetch_fixture(&compiler);
        let output = fixture.0.join("truss-c1");
        success(truss("build", &compiler).arg("-o").arg(&output));
        fs::read(output).unwrap()
    });
    let destination = fixture.0.join("truss-c1");
    fs::write(&destination, image).unwrap();
    success(Command::new("chmod").arg("755").arg(&destination));
    destination
}

// Build a locked fixture with the self-hosted compiler and run it.
fn self_hosted_image(fixture: &Fixture, name: &str) -> (PathBuf, Vec<u8>) {
    let package = fixture.package(name);
    let image = self_hosted_build(fixture, &package, name);
    (package, image)
}

fn self_hosted_build(fixture: &Fixture, package: &Path, name: &str) -> Vec<u8> {
    let path = fixture.0.join(format!("{name}-native"));
    success(
        Command::new(stage_one(fixture))
            .env("PATH", "/nonexistent")
            .args(["build", "--target", TARGET])
            .arg(&package)
            .arg("-o")
            .arg(&path),
    );
    assert_eq!(Command::new(&path).status().unwrap().code(), Some(0), "{name}");
    fs::read(&path).unwrap()
}

fn verify_scope(package: &Path, image: &[u8], scope: &[&str]) -> Output {
    let path = package.join("checked.macho");
    fs::write(&path, image).unwrap();
    truss("verify", package)
        .args(scope)
        .arg("--image")
        .arg(&path)
        .output()
        .unwrap()
}

fn reject_scope(package: &Path, image: &[u8], scope: &[&str], expected: &str) {
    let result = verify_scope(package, image, scope);
    let diagnostic = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success(), "accepted a change: {expected}");
    assert!(diagnostic.contains(expected), "{expected}: {diagnostic}");
}

// The file range of a function that a verification report names.
fn reported_function(report: &str, name: &str) -> std::ops::Range<usize> {
    let line = report
        .lines()
        .find_map(|line| line.strip_prefix(&format!("function {name} at __text+")))
        .unwrap();
    let (start, end) = line.split_once("..").unwrap();
    let offset = |text: &str| usize::from_str_radix(text.trim_start_matches("0x"), 16).unwrap();
    TEXT + offset(start)..TEXT + offset(end)
}

// Replace the first occurrence of an instruction sequence in a function.
fn replace_in(image: &[u8], function: std::ops::Range<usize>, from: &[u8], to: &[u8]) -> Vec<u8> {
    assert_eq!(from.len(), to.len());
    let site = function
        .clone()
        .find(|&at| at + from.len() <= function.end && image[at..at + from.len()] == *from)
        .expect("the lowering emits the instruction");
    let mut changed = image.to_vec();
    changed[site..site + to.len()].copy_from_slice(to);
    changed
}

// movabs rax, value
fn literal(value: u64) -> Vec<u8> {
    [&[0x48, 0xb8][..], &value.to_le_bytes()].concat()
}

#[test]
fn amd64_macos_self_hosted_closed_execution_binds_calls_and_rejects_changed_instructions() {
    let fixture = Fixture::new();
    let (package, image) = self_hosted_image(&fixture, "closed-calls");
    let result = verify_scope(&package, &image, &[]);
    let report = String::from_utf8_lossy(&result.stdout).into_owned();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert!(report.starts_with("verified main and its linked wide calls\n"), "{report}");
    assert!(report.contains(
        "scope one closed import-free entry execution, linked operand-slot arguments, \
         register results, and indirect results, borrowed storage and effects, return or trap\n\
         premises uninterrupted x86-64 execution and mapped, aligned stack space\n"
    ));
    let function = |name: &str| reported_function(&report, name);
    for name in ["swap", "spread", "total", "fill", "checked", "main"] {
        assert_eq!(image[function(name)][..4], PROLOGUE, "{name}");
    }

    // A different argument word, a different result word, and a store into
    // a different element each differ from the typed core's call tree.
    let argument = replace_in(&image, function("main"), &literal(4040), &literal(4041));
    reject_scope(&package, &argument, &[], "native call to fill passes different argument words");
    let result = replace_in(&image, function("spread"), &literal(77), &literal(76));
    reject_scope(&package, &result, &[], "native spread return or trap differs from the typed core");
    // mov [rax + rcx * 4], r8d becomes a store at twice the index.
    let store = replace_in(&image, function("fill"), &[0x44, 0x89, 0x04, 0x88], &[0x44, 0x89, 0x04, 0xc8]);
    reject_scope(&package, &store, &[], "native");
    // add rax, rcx; jnc over ud2 becomes a trap on the path without a carry.
    let guard = replace_in(
        &image,
        function("checked"),
        &[0x48, 0x01, 0xc8, 0x73, 0x02, 0x0f, 0x0b],
        &[0x48, 0x01, 0xc8, 0x72, 0x02, 0x0f, 0x0b],
    );
    reject_scope(&package, &guard, &[], "native checked return or trap differs from the typed core");
    // A skipped write leaves different borrowed memory.
    let swap = function("swap");
    let stores: Vec<_> = swap
        .clone()
        .filter(|&at| image[at..at + 3] == [0x4c, 0x89, 0x80]) // mov [rax + disp32], r8
        .collect();
    assert_eq!(stores.len(), 2);
    let mut skipped = image.clone();
    skipped[stores[1]..stores[1] + 7].copy_from_slice(&[0x0f, 0x1f, 0x80, 0, 0, 0, 0]);
    reject_scope(&package, &skipped, &[], "native swap leaves different borrowed memory");

    // A call that reaches another function's entry no longer binds.
    let local: Vec<_> = calls(&image)
        .filter(|&(site, target)| {
            function("main").contains(&site) && image.get(target..target + 4) == Some(&PROLOGUE)
        })
        .collect();
    let (site, target) = local[0];
    let other = local.iter().find(|&&(_, other)| other != target).unwrap().1;
    let mut redirected = image.clone();
    let delta = i32::try_from(other as i64 - (site + 5) as i64).unwrap();
    redirected[site + 1..site + 5].copy_from_slice(&delta.to_le_bytes());
    reject_scope(
        &package,
        &redirected,
        &[],
        "native calls disagree on the entry of an approved function",
    );
    // A call into the middle of a function reaches no declared entry.
    let delta = i32::try_from(target as i64 + 1 - (site + 5) as i64).unwrap();
    redirected[site + 1..site + 5].copy_from_slice(&delta.to_le_bytes());
    reject_scope(
        &package,
        &redirected,
        &[],
        "native call does not reach a declared function entry",
    );
    // The record borrow of one function is also checked for every input.
    let selected = verify_scope(&package, &image, &["--function", "swap"]);
    let selected = String::from_utf8_lossy(&selected.stdout).into_owned();
    assert!(selected.starts_with("verified linked x86-64 body of swap at __text+0xe.."), "{selected}");
    assert!(selected.contains(
        "a live initialized aligned record in its approved C1 layout and an exclusive mutable borrow"
    ));
    reject_scope(
        &package,
        &skipped,
        &["--function", "swap"],
        "linked memory body differs from swap: ",
    );
}

#[test]
fn amd64_macos_self_hosted_heap_scenarios_check_mappings_and_typed_accesses() {
    let fixture = Fixture::new();
    let (package, image) = self_hosted_image(&fixture, "closed-heap");
    reject_scope(&package, &image, &[], "independent verification requires import-free calls");
    let result = verify_scope(&package, &image, &["--heap"]);
    let report = String::from_utf8_lossy(&result.stdout).into_owned();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert!(report.starts_with("verified 4 closed linked heap scenarios\n"), "{report}");
    for line in [
        "target x86_64-apple-darwin",
        "typed heap scope initialized element access by allocation, offset, bytes, and direction",
        "scenario all allocations succeed, 3 mapped, 3 released, exit 0",
        "scenario allocation request 1 fails, 0 mapped, 0 released, exit 0",
        "scenario allocation request 2 fails, 1 mapped, 1 released, exit 0",
        "scenario allocation request 3 fails, 2 mapped, 2 released, exit 0",
        "assumption darwin.libSystem.mmap.zeroed-private-byte-region.v1",
        "assumption darwin.libSystem.munmap.owned-byte-region.v1",
    ] {
        assert!(report.lines().any(|reported| reported == line), "{line}\n{report}");
    }

    // The initialized element, the requested extent, and the release of
    // each mapping are events of the typed core.
    let program = TEXT + ENTRY..text_end(&image);
    let element = replace_in(&image, program.clone(), &literal(23), &literal(24));
    reject_scope(&package, &element, &["--heap"], "native typed heap access differs");
    let value = replace_in(&image, program, &literal(41), &literal(42));
    reject_scope(&package, &value, &["--heap"], "passes different argument words");
    // The functions precede the adapters, and `finish` makes the last
    // adapter call of the program when it releases its third owner.
    let (release, _) = calls(&image)
        .filter(|&(_, target)| image.get(target..target + 4).is_some_and(|code| *code != PROLOGUE))
        .filter(|&(site, _)| image[site + 5..site + 9] == [0x48, 0x81, 0xc4, 0x20]) // add rsp, 32
        .last()
        .unwrap();
    let mut leaked = image.clone();
    leaked[release..release + 5].copy_from_slice(&[0x0f, 0x1f, 0x44, 0x00, 0x00]);
    reject_scope(&package, &leaked, &["--heap"], "heap scenario 0: ");
}

// The site lines of a host report, as (function, text offset, operation).
fn reported_sites(report: &str) -> Vec<(&str, usize, &str)> {
    report
        .lines()
        .filter_map(|line| line.strip_prefix("site "))
        .map(|line| {
            let mut fields = line.split(' ');
            let function = fields.next().unwrap();
            let offset = fields.next().unwrap().trim_start_matches("__text+0x");
            let operation = fields.next().unwrap();
            (function, usize::from_str_radix(offset, 16).unwrap(), operation)
        })
        .collect()
}

#[test]
fn amd64_macos_self_hosted_host_sites_match_their_operations_and_adapters() {
    let fixture = Fixture::new();
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let source = checkout.join("programs/parallel-pipeline");
    let package = fixture.0.join("parallel-pipeline");
    fs::create_dir(&package).unwrap();
    for file in ["main.truss", "worker.truss", "package.truss", LOCK] {
        fs::copy(source.join(file), package.join(file)).unwrap();
    }
    fetch_fixture(&package);
    let image = self_hosted_build(&fixture, &package, "parallel-pipeline");
    let result = verify_scope(&package, &image, &["--host"]);
    let report = String::from_utf8_lossy(&result.stdout).into_owned();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert!(report.starts_with("verified 25 linked host ABI sites\n"), "{report}");
    assert!(report.contains(
        "scope exact site instructions, audited adapter instructions, \
         and resolved Darwin dylib targets in source-bound functions\n"
    ));
    let sites = reported_sites(&report);
    let site = |function: &str, operation: &str| {
        sites
            .iter()
            .find(|&&(name, _, reached)| name == function && reached == operation)
            .map(|&(_, offset, _)| TEXT + offset)
            .unwrap_or_else(|| panic!("{function} {operation}: {report}"))
    };
    for (function, operation) in [
        ("pipeline", "runtime_channel_create"),
        ("pipeline", "runtime_map"),
        ("pipeline", "runtime_thread_spawn"),
        ("pipeline", "runtime_thread_join"),
        ("pipeline", "runtime_unmap"),
        ("submit_frame", "runtime_channel_send"),
        ("drain", "runtime_channel_receive"),
        ("reclaim", "runtime_channel_reclaim"),
        ("reserve", "memory_map"),
        ("release", "memory_unmap"),
        ("announce_success", "byte_write"),
    ] {
        assert_eq!(image[site(function, operation)], 0xe8, "{function} {operation}");
    }
    for inline in ["channel_close_sender", "request_cancellation", "cancellation_requested"] {
        assert!(
            report.lines().any(|line| line.starts_with("inline site ") && line.ends_with(inline)),
            "{inline}: {report}"
        );
    }
    for assumption in [
        "darwin.libSystem.mmap.zeroed-private-byte-region.v1",
        "darwin.libSystem.pthread_create.scoped-view.v1",
        "darwin.libSystem.pthread_join.visibility.v1",
    ] {
        assert!(
            report.lines().any(|line| line.strip_prefix("assumption ") == Some(assumption)),
            "{assumption}: {report}"
        );
    }

    // A site that reaches another adapter, passes another element stride,
    // or skips a result projection differs from its approved operation.
    let send = site("submit_frame", "runtime_channel_send");
    let receive = site("drain", "runtime_channel_receive");
    let target = |at: usize| {
        let field = i32::from_le_bytes(image[at + 1..at + 5].try_into().unwrap());
        (at + 5).checked_add_signed(field as isize).unwrap()
    };
    let mut redirected = image.clone();
    let delta = i32::try_from(target(receive) as i64 - (send + 5) as i64).unwrap();
    redirected[send + 1..send + 5].copy_from_slice(&delta.to_le_bytes());
    reject_scope(
        &package,
        &redirected,
        &["--host"],
        "linked channel_send site differs from approved function submit_frame",
    );
    // The stride is the immediate of the movabs rcx before the call.
    let mut stride = image.clone();
    assert_eq!(stride[send - 10..send - 8], [0x48, 0xb9]);
    stride[send - 8] ^= 8;
    reject_scope(
        &package,
        &stride,
        &["--host"],
        "linked channel_send site differs from approved function submit_frame",
    );
    let map = site("reserve", "memory_map");
    let mut unprojected = image.clone();
    // After the call drops its argument, sub rsp, 8; push rax becomes
    // sub rsp, 8; push rdx.
    assert_eq!(unprojected[map + 12..map + 17], [0x48, 0x83, 0xec, 0x08, 0x50]);
    unprojected[map + 16] = 0x52;
    reject_scope(
        &package,
        &unprojected,
        &["--host"],
        "linked memory_map site differs from approved function reserve",
    );
    reject_scope(
        &package,
        &image,
        &["--mutex"],
        "mutex verification requires linked construction and update sites",
    );

}

#[test]
fn amd64_macos_self_hosted_mutex_sites_bind_their_callbacks() {
    let fixture = Fixture::new();
    let package = fixture.0.join("mutex-callbacks");
    fs::create_dir(&package).unwrap();
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    fs::copy(fixtures.join("mutex-transactions.truss"), package.join("main.truss")).unwrap();
    fs::write(package.join("package.truss"), "package \"mutex-callbacks\" {}").unwrap();
    success(truss("lock", &package).arg("--offline"));
    let image = self_hosted_build(&fixture, &package, "mutex-callbacks");
    let result = verify_scope(&package, &image, &["--host"]);
    let report = String::from_utf8_lossy(&result.stdout).into_owned();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    for premise in [
        "os_unfair_lock_lock.acquire",
        "os_unfair_lock_trylock.acquire",
        "os_unfair_lock_unlock.release",
        "immutable thunk installed by its constructor",
    ] {
        assert!(report.contains(premise), "{report}");
    }
    let sites = reported_sites(&report);
    let (_, lock, _) = *sites
        .iter()
        .find(|&&(_, _, operation)| operation == "runtime_mutex_try_lock")
        .unwrap();
    // An update that skips its lock is no longer the approved transaction.
    let mut unlocked = image.clone();
    unlocked[TEXT + lock..TEXT + lock + 5].copy_from_slice(&[0x0f, 0x1f, 0x44, 0x00, 0x00]);
    reject_scope(&package, &unlocked, &["--host"], "site differs from approved function");

    let result = verify_scope(&package, &image, &["--mutex"]);
    let transaction = String::from_utf8_lossy(&result.stdout).into_owned();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    for claim in [
        "verified 4 linked mutex callbacks",
        "mutex predicate ordered",
        "mutex update increment",
        "mutex update invalid",
        "mutex update valid",
        "Busy and Rejected make no protected-state writes",
    ] {
        assert!(transaction.contains(claim), "{transaction}");
    }
    // A predicate that compares in the other direction accepts other states.
    let line = transaction
        .lines()
        .find_map(|line| line.strip_prefix("mutex predicate ordered __text+"))
        .unwrap();
    let (start, end) = line.split_once("..").unwrap();
    let offset = |text: &str| usize::from_str_radix(text.trim_start_matches("0x"), 16).unwrap();
    let predicate = TEXT + offset(start)..TEXT + offset(end);
    let compare = predicate
        .clone()
        .find(|&at| image[at..at + 3] == [0x48, 0x39, 0xc8] && image[at + 3] == 0x0f)
        .expect("the predicate compares two fields");
    let mut reversed = image.clone();
    // The condition of the setcc after cmp rax, rcx.
    reversed[compare + 4] ^= 1;
    reject_scope(
        &package,
        &reversed,
        &["--mutex"],
        "linked mutex predicate ordered differs from the approved candidate behavior",
    );
}

#[test]
fn amd64_macos_self_hosted_scalar_bodies_validate_for_every_input() {
    let fixture = Fixture::new();
    let (package, image) = self_hosted_image(&fixture, "scalar-calls");
    let result = verify_scope(&package, &image, &[]);
    let report = String::from_utf8_lossy(&result.stdout).into_owned();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert!(report.starts_with("verified main and its scalar call graph\n"), "{report}");
    assert!(report.contains(
        "scope import-free entry call graph with scalar inputs satisfying declared preconditions\n"
    ));
    let plus = reported_function(&report, "plus");
    let selected = verify_scope(&package, &image, &["--function", "plus"]);
    let selected = String::from_utf8_lossy(&selected.stdout).into_owned();
    assert!(
        selected.starts_with(&format!(
            "verified linked x86-64 body of plus at __text+{:#x}..{:#x}\n",
            plus.start - TEXT,
            plus.end - TEXT
        )),
        "{selected}"
    );
    assert!(selected.contains("premises valid call with zero-extended scalar arguments in operand slots"));

    // The closed execution never overflows, so only validation over every
    // input rejects a missing overflow trap or a different operation.
    let unguarded = replace_in(&image, plus.clone(), &[0x48, 0x01, 0xc8, 0x71], &[0x48, 0x01, 0xc8, 0xeb]);
    assert_eq!(Command::new(self_hosted_file(&fixture, &unguarded)).status().unwrap().code(), Some(0));
    for scope in [&[][..], &["--function", "plus"]] {
        reject_scope(
            &package,
            &unguarded,
            scope,
            "plus: native return or trap behavior differs from the typed core",
        );
    }
    let difference = replace_in(&image, plus, &[0x48, 0x01, 0xc8], &[0x48, 0x29, 0xc8]);
    reject_scope(&package, &difference, &[], "linked body differs from plus: native return");
    // A call that passes its arguments in the other order.
    let compose = reported_function(&report, "compose");
    let loads: Vec<_> = compose
        .clone()
        .filter(|&at| image[at..at + 3] == [0x48, 0x8b, 0x85]) // mov rax, [rbp + disp32]
        .collect();
    let mut swapped = image.clone();
    let (first, second) = (loads[0] + 3, loads[1] + 3);
    let (left, right) = (image[first..first + 4].to_vec(), image[second..second + 4].to_vec());
    assert_ne!(left, right);
    swapped[first..first + 4].copy_from_slice(&right);
    swapped[second..second + 4].copy_from_slice(&left);
    reject_scope(
        &package,
        &swapped,
        &["--function", "compose"],
        "linked scalar body differs from compose: native call passes a different scalar argument",
    );
    reject_scope(
        &package,
        &image,
        &["--function", "absent"],
        "unknown approved function absent",
    );
}

fn self_hosted_file(fixture: &Fixture, image: &[u8]) -> PathBuf {
    let path = fixture.0.join("changed-native");
    fs::write(&path, image).unwrap();
    success(Command::new("chmod").arg("755").arg(&path));
    // A changed image needs a fresh ad hoc signature to run.
    success(Command::new("codesign").args(["-f", "-s", "-"]).arg(&path));
    path
}

#[test]
fn amd64_macos_self_hosted_probe_transfers_to_identical_relocated_bodies() {
    let fixture = Fixture::new();
    let (probe, probe_image) = self_hosted_image(&fixture, "closed-heap");
    let probe_path = probe.join("probe.macho");
    fs::write(&probe_path, &probe_image).unwrap();

    // The target passes another value through the same linked function.
    let package = fixture.0.join("probe-target");
    fs::create_dir(&package).unwrap();
    let source = fs::read_to_string(probe.join("main.truss")).unwrap();
    let changed = source.replacen("roundtrip(41, 19, initial)", "roundtrip(43, 19, initial)", 1);
    assert_ne!(changed, source);
    fs::write(package.join("main.truss"), changed).unwrap();
    fs::write(package.join("package.truss"), "package \"probe-target\" {}").unwrap();
    success(truss("lock", &package).arg("--offline"));
    let image = self_hosted_build(&fixture, &package, "probe-target");
    assert_ne!(image, probe_image);

    let scope = [
        "--function",
        "roundtrip",
        "--probe-package",
        probe.to_str().unwrap(),
        "--probe-image",
        probe_path.to_str().unwrap(),
    ];
    let result = verify_scope(&package, &image, &scope);
    let report = String::from_utf8_lossy(&result.stdout).into_owned();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    for line in [
        "scope exact relocated instructions for the selected function and its complete reachable Truss callee set",
        "probe verified 4 closed linked heap scenarios",
    ] {
        assert!(report.lines().any(|reported| reported == line), "{line}\n{report}");
    }
    let validated = report
        .lines()
        .find_map(|line| line.strip_prefix("validated function roundtrip at __text+"))
        .unwrap();
    let (start, end) = validated.split_once("..").unwrap();
    let offset = |text: &str| usize::from_str_radix(text.trim_start_matches("0x"), 16).unwrap();
    let body = TEXT + offset(start)..TEXT + offset(end);

    // A changed instruction no longer matches the body that the probe ran.
    let store = body
        .clone()
        .find(|&at| image[at..at + 3] == [0x44, 0x88, 0x04]) // mov [base + index], r8b
        .expect("roundtrip stores its value");
    let mut changed = image.clone();
    changed[store + 3] ^= 0x40;
    reject_scope(
        &package,
        &changed,
        &scope,
        "linked body differs from closed probe for roundtrip",
    );
    // A function that reaches a host adapter is outside a closed call graph.
    let mut hosted = scope;
    hosted[1] = "finish";
    reject_scope(
        &package,
        &image,
        &hosted,
        "linked probe requires a closed Truss call graph for finish",
    );
}

// The text range of a function that a source map names.
fn mapped_function(package: &Path, image: &Path, name: &str) -> std::ops::Range<usize> {
    let report = success(truss("symbolize", package).arg("--image").arg(image));
    let report = String::from_utf8(report.stdout).unwrap();
    let entry = report
        .split("{\"start\":")
        .find(|entry| entry.contains(&format!("\"name\":\"{name}\"")))
        .unwrap_or_else(|| panic!("{name}: {report}"));
    let (start, rest) = entry.split_once(",\"end\":").unwrap();
    let (end, _) = rest.split_once(',').unwrap();
    start.parse().unwrap()..end.parse().unwrap()
}

#[test]
fn amd64_macos_self_hosted_caller_objects_stub_provider_bodies() {
    let fixture = Fixture::new();
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let package = fixture.0.join("frame-check");
    success(
        Command::new("cp")
            .arg("-R")
            .arg(checkout.join("programs/frame-check"))
            .arg(&package),
    );
    let _ = fs::remove_dir_all(package.join("build"));
    let image = self_hosted_build(&fixture, &package, "frame-check");
    let built = fixture.0.join("frame-check-native");
    let object = fixture.0.join("frame-check.object");
    success(
        Command::new(stage_one(&fixture))
            .env("PATH", "/nonexistent")
            .args(["caller-object", "--target", TARGET])
            .arg(&package)
            .arg("-o")
            .arg(&object),
    );
    // The provider operation keeps its entry as one trap, and the caller's
    // own functions keep their linked bodies.
    let stub = mapped_function(&package, &object, "read");
    let body = mapped_function(&package, &built, "read");
    let caller = fs::read(&object).unwrap();
    assert_eq!(caller[TEXT + stub.start..TEXT + stub.end], [0x0f, 0x0b]);
    assert_eq!(stub.start, body.start);
    assert!(body.len() > stub.len());
    assert_eq!(image[TEXT + body.start..][..4], PROLOGUE);
    for name in ["payload_fits", "main"] {
        let range = mapped_function(&package, &object, name);
        assert_eq!(range, mapped_function(&package, &built, name), "{name}");
        assert_eq!(
            caller[TEXT + range.start..TEXT + range.end],
            image[TEXT + range.start..TEXT + range.end],
            "{name}"
        );
    }
}

// A provider package store with one contract and one implementation.
struct Provider<'a> {
    contract: &'a str,
    requirement: &'a str,
    provider: &'a str,
    contract_source: &'a str,
    provider_source: &'a str,
}

impl Provider<'_> {
    // A client package of the provider, with or without its dependency store.
    fn client(&self, root: &Path, name: &str, source: &str, store: bool) {
        fs::create_dir(root).unwrap();
        fs::write(
            root.join("package.truss"),
            format!(
                "package \"{name}\" {{\nrequires {} from \"{}\" version \"1.0.0\"\n\
                 bind {} to provider \"{}\" version \"1.0.0\"\n}}\n",
                self.contract, self.requirement, self.contract, self.provider
            ),
        )
        .unwrap();
        fs::write(root.join("main.truss"), source).unwrap();
        if !store {
            return;
        }
        for (coordinate, source) in [
            (self.requirement, self.contract_source),
            (self.provider, self.provider_source),
        ] {
            let directory = root.join("packages").join(coordinate).join("1.0.0");
            fs::create_dir_all(&directory).unwrap();
            fs::write(
                directory.join("package.truss"),
                format!("package \"{coordinate}\" {{}}\n"),
            )
            .unwrap();
            fs::write(directory.join("module.truss"), source).unwrap();
        }
        success(truss("lock", root).arg("--offline"));
    }
}

fn pin(path: &Path) -> String {
    let output = success(Command::new("shasum").args(["-a", "256"]).arg(path));
    String::from_utf8(output.stdout).unwrap()[..64].to_owned()
}

// Publish a provider release from a probe that the self-hosted compiler
// builds, and prove the caller of another client of the same provider.
fn publish_release(
    fixture: &Fixture,
    provider: &Provider<'_>,
    probe: &str,
    caller: &str,
    heap: bool,
) -> (PathBuf, PathBuf) {
    let publisher = fixture.0.join("publisher");
    provider.client(&publisher, "probe", probe, true);
    let image = fixture.0.join("probe-image");
    fs::write(&image, self_hosted_build(fixture, &publisher, "probe")).unwrap();
    let release = fixture.0.join("provider.release");
    let mut publish = truss("publish-provider", &publisher);
    publish.arg("--image").arg(&image).arg("-o").arg(&release);
    if heap {
        publish.arg("--heap");
    }
    success(&mut publish);
    let author = fixture.0.join("author");
    provider.client(&author, "client", caller, true);
    let proof = fixture.0.join("caller.proof");
    success(truss("prove-caller", &author).arg("-o").arg(&proof));
    (release, proof)
}

fn link_release(fixture: &Fixture, consumer: &Path, release: &Path, proof: &Path, image: &Path) -> Output {
    success(
        truss("lock-providers", consumer)
            .arg("--artifact")
            .arg(release)
            .args(["--pin", &pin(release)]),
    );
    truss("link-providers", consumer)
        .arg("--artifact")
        .arg(release)
        .arg("--caller-evidence")
        .arg(proof)
        .args(["--caller-pin", &pin(proof)])
        .arg("--compiler")
        .arg(stage_one(fixture))
        .arg("-o")
        .arg(image)
        .output()
        .unwrap()
}

const ADJUST: Provider<'static> = Provider {
    contract: "ByteAdjust",
    requirement: "net/byte-adjust",
    provider: "charlie/plus-one",
    contract_source: "contract ByteAdjust {
    function adjust(value: UInt8) -> UInt8
        requires value < 255 ensures result == value + 1 terminates
    function preserve(value: UInt8) -> UInt8 ensures result == value terminates
}
",
    provider_source: "implementation PlusOne of ByteAdjust {
    function preserve(value: UInt8) -> UInt8 { value }
    function adjust(value: UInt8) -> UInt8 { preserve(value) + 1 }
}
",
};
const ADJUST_PROBE: &str = "function main() -> UInt8 imports B = ByteAdjust {
    if B.adjust(28) == 29 { 0 } else { 1 }
}
";

#[test]
fn amd64_macos_links_a_pinned_release_into_closed_and_hosted_callers() {
    let fixture = Fixture::new();
    let hosted = "function quiet(seed: UInt8) -> UInt8 imports B = ByteAdjust
    requires seed < 255 ensures result == seed + 1 { B.adjust(seed) }
function main() -> UInt8 imports B = ByteAdjust effects { read_stdin, write_stdout } {
    if read_byte() != 120 { return 2 }
    let adjusted = quiet(64)
    proof { assert adjusted == 65 }
    write_byte(adjusted)
    write_byte(adjusted)
    0
}
";
    let (release, proof) = publish_release(&fixture, &ADJUST, ADJUST_PROBE, hosted, false);

    // The publisher's own image replays against its release.
    let publisher = fixture.0.join("publisher");
    let closed = fixture.0.join("closed.proof");
    success(truss("prove-caller", &publisher).arg("-o").arg(&closed));
    let report = success(
        truss("check-provider", &publisher)
            .arg("--artifact")
            .arg(&release)
            .args(["--pin", &pin(&release)])
            .arg("--caller-evidence")
            .arg(&closed)
            .args(["--caller-pin", &pin(&closed)])
            .arg("--image")
            .arg(fixture.0.join("probe-image")),
    );
    let report = String::from_utf8(report.stdout).unwrap();
    assert!(report.starts_with("replayed provider and caller evidence\n"), "{report}");
    assert!(report.contains("target x86_64-apple-darwin"), "{report}");

    // A consumer without a dependency store links the released bodies.
    let consumer = fixture.0.join("consumer");
    ADJUST.client(&consumer, "client", hosted, false);
    let image = consumer.join("client-image");
    let linked = link_release(&fixture, &consumer, &release, &proof, &image);
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    let report = String::from_utf8(linked.stdout).unwrap();
    for line in [
        "verified linked provider bodies and hosted ABI sites",
        "verified 3 linked host ABI sites",
        "resolved 3 adapter sites in the bound call graph, 2 audited adapters in the full image",
        "assumption darwin.libSystem.getchar.v1",
        "assumption darwin.libSystem.putchar.v1",
    ] {
        assert!(report.lines().any(|reported| reported == line), "{line}\n{report}");
    }
    assert!(!consumer.join("packages").exists());
    let run = run_with_input(&image, &consumer, b"x");
    assert_eq!((run.status.code(), run.stdout.as_slice()), (Some(0), &b"AA"[..]));

    // A linked image whose provider body changed no longer matches its pin.
    let range = reported_function(&report, "preserve");
    let bytes = fs::read(&image).unwrap();
    let changed = consumer.join("changed-image");
    fs::write(&changed, flipped(&bytes, range.start + 4)).unwrap();
    let check = |image: &Path| {
        truss("check-linked-providers", &consumer)
            .arg("--artifact")
            .arg(&release)
            .arg("--caller-evidence")
            .arg(&proof)
            .args(["--caller-pin", &pin(&proof)])
            .arg("--image")
            .arg(image)
            .output()
            .unwrap()
    };
    assert!(check(&image).status.success());

    // A function that leaves standard output alone has only direct control
    // and frames that restore their caller's.
    let audit = |name: &str| {
        truss("check-linked-providers", &consumer)
            .arg("--artifact")
            .arg(&release)
            .arg("--caller-evidence")
            .arg(&proof)
            .args(["--caller-pin", &pin(&proof)])
            .arg("--image")
            .arg(&image)
            .args(["--stdout-return-frames", name])
            .output()
            .unwrap()
    };
    let audited = audit("quiet");
    assert!(audited.status.success(), "{}", String::from_utf8_lossy(&audited.stderr));
    let audited = String::from_utf8(audited.stdout).unwrap();
    for line in [
        "checked native stdout control of quiet",
        "checked scalar leaf frame preserve",
        "scope 3 of 3 local frames, 2 with calls, 3 transitive through Truss, 3 transitive with audited host premises",
    ] {
        assert!(audited.lines().any(|reported| reported == line), "{line}\n{audited}");
    }
    for name in ["adjust", "preserve", "quiet"] {
        assert!(audited.contains(&format!("return-frame transitive-truss {name} __text+")), "{audited}");
    }
    let writer = audit("main");
    assert!(String::from_utf8_lossy(&writer.stderr)
        .contains("preserves_stdout cannot establish the host call effects of main"));
    let rejected = check(&changed);
    assert!(!rejected.status.success());
    assert!(
        String::from_utf8_lossy(&rejected.stderr)
            .contains("linked code differs from pinned provider operation"),
        "{}",
        String::from_utf8_lossy(&rejected.stderr)
    );

    // An ARM64 command does not read this target's evidence or lock.
    let arm64 = Command::new(env!("CARGO_BIN_EXE_truss"))
        .arg("check-linked-providers")
        .arg(&consumer)
        .arg("--artifact")
        .arg(&release)
        .arg("--caller-evidence")
        .arg(&proof)
        .args(["--caller-pin", &pin(&proof)])
        .arg("--image")
        .arg(&image)
        .output()
        .unwrap();
    assert!(!arm64.status.success());

    // A release whose body traps instead of returning has another pin, and
    // its linked image no longer matches the typed core.
    let mut body = fs::read(&release).unwrap();
    let returns: Vec<_> = body
        .windows(3)
        .enumerate()
        .filter_map(|(at, bytes)| (bytes == [0x58, 0xc9, 0xc3]).then_some(at)) // pop rax; leave; ret
        .collect();
    assert_eq!(returns.len(), 2, "one return for each released body");
    body[returns[0] + 1..returns[0] + 3].copy_from_slice(&[0x0f, 0x0b]);
    let bad = fixture.0.join("bad.release");
    fs::write(&bad, body).unwrap();
    let rejected = link_release(&fixture, &consumer, &bad, &proof, &consumer.join("bad-image"));
    assert!(!rejected.status.success());
    assert!(!consumer.join("bad-image").exists());
}

#[test]
fn amd64_macos_replays_a_heap_release_and_links_its_bodies() {
    let fixture = Fixture::new();
    let scratch = Provider {
        contract: "Scratch",
        requirement: "demo/scratch",
        provider: "demo/heap-scratch",
        contract_source: "contract Scratch {
    function echo(value: UInt8) -> UInt8 effects { host_io }
}
",
        provider_source: "implementation Heap of Scratch {
    function echo(value: UInt8) -> UInt8 {
        let mutable cells = match allocate<UInt8>(2) {
            Success(owner) => owner,
            Error(_) => { return 0 },
        }
        if initialize_next(cells, value) == false { release_storage(cells); return 0 }
        let stored = cells[0]
        release_storage(cells)
        stored
    }
}
",
    };
    let client = "function main() -> UInt8 imports S = Scratch effects { host_io } {
    if S.echo(7) == 7 { 0 } else { 1 }
}
";
    let (release, proof) = publish_release(&fixture, &scratch, client, client, true);
    let consumer = fixture.0.join("consumer");
    scratch.client(&consumer, "client", client, false);
    let image = consumer.join("client-image");
    let linked = link_release(&fixture, &consumer, &release, &proof, &image);
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    let report = String::from_utf8(linked.stdout).unwrap();
    for line in [
        "verified 2 closed linked heap scenarios",
        "scenario all allocations succeed, 1 mapped, 1 released, exit 0",
        "scenario allocation request 1 fails, 0 mapped, 0 released, exit 1",
        "replayed publisher heap evidence",
    ] {
        assert!(report.lines().any(|reported| reported == line), "{line}\n{report}");
    }
    assert_eq!(Command::new(&image).status().unwrap().code(), Some(0));
}

// The claim of a named-function verification, or its diagnostic.
fn function_claim(package: &Path, image: &[u8], name: &str) -> Result<String, String> {
    let result = verify_scope(package, image, &["--function", name]);
    if result.status.success() {
        Ok(String::from_utf8(result.stdout).unwrap())
    } else {
        Err(String::from_utf8_lossy(&result.stderr).into_owned())
    }
}

fn claimed_function(report: &str, name: &str) -> std::ops::Range<usize> {
    let line = report
        .lines()
        .find_map(|line| line.strip_prefix(&format!("verified linked x86-64 body of {name} at __text+")))
        .unwrap_or_else(|| panic!("{name}: {report}"));
    let (start, end) = line.split_once("..").unwrap();
    let offset = |text: &str| usize::from_str_radix(text.trim_start_matches("0x"), 16).unwrap();
    TEXT + offset(start)..TEXT + offset(end)
}

#[test]
fn amd64_macos_self_hosted_loops_match_their_models_by_cutpoint_induction() {
    let fixture = Fixture::new();

    // A symbolic-length fill with its linked helper.
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fill = fixture.0.join("clear-words");
    fs::create_dir(&fill).unwrap();
    for file in ["main.truss", "package.truss"] {
        fs::copy(checkout.join("tests/fixtures/clear-words").join(file), fill.join(file)).unwrap();
    }
    success(truss("lock", &fill).arg("--offline"));
    let image = self_hosted_build(&fixture, &fill, "clear-words");
    let report = function_claim(&fill, &image, "clear_words").unwrap();
    for claim in [
        "scope symbolic-length UInt64 slice fill, including linked helper clear_at at __text+0xe..",
        "claim loop entry, back edge, and exit establish termination, zero-filled extent, returned extent",
        "helper claim one in-bounds UInt64 read followed by one zero write to the same cell",
        "core-model-sha256 ",
    ] {
        assert!(report.contains(claim), "{claim}\n{report}");
    }
    // A helper that writes one instead of zero, and a loop that skips a cell.
    let helper = TEXT + ENTRY..claimed_function(&report, "clear_words").start;
    let stored = replace_in(&image, helper, &literal(0), &literal(1));
    assert!(function_claim(&fill, &stored, "clear_words")
        .unwrap_err()
        .contains("linked word fill differs from clear_words"));
    let skipped = replace_in(&image, claimed_function(&report, "clear_words"), &literal(1), &literal(2));
    assert!(function_claim(&fill, &skipped, "clear_words")
        .unwrap_err()
        .contains("word fill back edge must advance one cell"));

    // A read-only byte fold of a provider.
    let (fold, image) = self_hosted_image(&fixture, "byte-fold");
    let report = function_claim(&fold, &image, "fingerprint").unwrap();
    for claim in [
        "scope selected linked read-only byte fingerprint",
        "claim termination, one in-bounds byte read per element in order, wrapping 64-bit XOR-and-multiply fold",
        "core-model-sha256 ",
    ] {
        assert!(report.contains(claim), "{claim}\n{report}");
    }
    let body = claimed_function(&report, "fingerprint");
    let prime = replace_in(&image, body.clone(), &literal(1_099_511_628_211), &literal(1_099_511_628_213));
    assert!(function_claim(&fold, &prime, "fingerprint")
        .unwrap_err()
        .contains("byte fold must multiply the mixed word by its prime"));
    // xor rax, rcx becomes or rax, rcx.
    let mixed = replace_in(&image, body, &[0x48, 0x31, 0xc8], &[0x48, 0x09, 0xc8]);
    assert!(function_claim(&fold, &mixed, "fingerprint")
        .unwrap_err()
        .contains("linked byte fingerprint differs from fingerprint"));

    // A cyclic probe over two-word records.
    let (probe, image) = self_hosted_image(&fixture, "cyclic-probe");
    let report = function_claim(&probe, &image, "bump").unwrap();
    for claim in [
        "scope symbolic-length cyclic probe over two-UInt64 records",
        "count-overflow trap before any write, exact key/count reads and ordered count/key writes",
    ] {
        assert!(report.contains(claim), "{claim}\n{report}");
    }
    let body = claimed_function(&report, "bump");
    // mov [rdi + 8], rax becomes a store over the key.
    let count = replace_in(&image, body.clone(), &[0x48, 0x89, 0x47, 0x08], &[0x48, 0x89, 0x47, 0x00]);
    assert!(function_claim(&probe, &count, "bump")
        .unwrap_err()
        .contains("linked cyclic record probe differs from bump"));
    // The wrap to row zero becomes a wrap to row one.
    let wraps: Vec<_> = body
        .clone()
        .filter(|&at| image[at..at + 10] == literal(0)[..])
        .collect();
    let mut wrapped = image.clone();
    let last = *wraps.last().unwrap();
    wrapped[last + 2] = 1;
    let error = function_claim(&probe, &wrapped, "bump").unwrap_err();
    assert!(error.contains("linked cyclic record probe differs from bump"), "{error}");
}

// Build a locked fixture with the bootstrap and run it.
fn bootstrap_build(package: &Path, name: &str) -> Vec<u8> {
    let path = package.join("bootstrap.macho");
    success(truss("build", package).arg("--offline").arg("-o").arg(&path));
    assert_eq!(Command::new(&path).status().unwrap().code(), Some(0), "{name}");
    fs::read(path).unwrap()
}

fn scope_report(package: &Path, image: &[u8], scope: &[&str]) -> String {
    let result = verify_scope(package, image, scope);
    assert!(result.status.success(), "{scope:?}: {}", String::from_utf8_lossy(&result.stderr));
    String::from_utf8(result.stdout).unwrap()
}

// A scoped check regenerates a bootstrap image and then validates the
// bootstrap's own lowering: its argument array, five value registers,
// packed frame cells, ascending records, and literals in the text.
#[test]
fn amd64_macos_bootstrap_images_verify_in_every_scope() {
    let fixture = Fixture::new();

    let heap = fixture.package("closed-heap");
    let image = bootstrap_build(&heap, "closed-heap");
    let report = scope_report(&heap, &image, &["--heap"]);
    for line in [
        "verified 4 closed linked heap scenarios",
        "scenario all allocations succeed, 3 mapped, 3 released, exit 0",
        "checked 8 typed heap element accesses",
    ] {
        assert!(report.lines().any(|reported| reported == line), "{line}\n{report}");
    }
    let report = scope_report(&heap, &image, &["--host"]);
    assert!(report.starts_with("verified 15 linked host ABI sites\n"), "{report}");
    assert!(report.contains("scope regenerated site instructions"), "{report}");
    let sites = reported_sites(&report);
    assert_eq!(sites.len(), 15);
    assert!(sites.iter().all(|&(function, at, adapter)| {
        matches!(function, "make_bag" | "finish")
            && matches!(adapter, "runtime_map" | "runtime_unmap")
            && image[TEXT + at] == 0xe8
    }));
    // Regeneration rejects any other text before a scope reads it.
    for scope in ["--heap", "--host"] {
        reject_scope(&heap, &flipped(&image, TEXT + ENTRY + 20), &[scope], "changed amd64 program text");
    }
    reject_scope(
        &heap,
        &image,
        &["--mutex"],
        "mutex verification requires linked construction and update sites",
    );

    // A borrowed literal in the text, a record with an inline array as an
    // argument, a result, and a borrow, and a frame with a one-byte local.
    let packed = fixture.package("packed-heap");
    let image = bootstrap_build(&packed, "packed-heap");
    let report = scope_report(&packed, &image, &["--heap"]);
    assert!(report.starts_with("verified 2 closed linked heap scenarios\n"), "{report}");
    let literal = [0x48, 0x8d, 0x05, 5, 0, 0, 0, 0xe9]; // lea rax, [rip + 5]; jmp
    assert!(image.windows(literal.len()).any(|window| window == literal));

    let scalar = fixture.package("scalar-calls");
    let image = bootstrap_build(&scalar, "scalar-calls");
    for name in ["difference", "plus", "compose", "guarded", "main"] {
        let report = function_claim(&scalar, &image, name).unwrap();
        assert!(report.contains("zero-extended scalar arguments in its argument array"), "{report}");
    }

    let checkout = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fill = fixture.0.join("clear-words");
    fs::create_dir(&fill).unwrap();
    for file in ["main.truss", "package.truss"] {
        fs::copy(checkout.join("tests/fixtures/clear-words").join(file), fill.join(file)).unwrap();
    }
    success(truss("lock", &fill).arg("--offline"));
    let image = bootstrap_build(&fill, "clear-words");
    let report = function_claim(&fill, &image, "clear_words").unwrap();
    assert!(report.contains("scope symbolic-length UInt64 slice fill"), "{report}");
    assert!(report.contains("its length in its argument array"), "{report}");

    let fold = fixture.package("byte-fold");
    let image = bootstrap_build(&fold, "byte-fold");
    let report = function_claim(&fold, &image, "fingerprint").unwrap();
    assert!(report.contains("scope selected linked read-only byte fingerprint"), "{report}");

    let probe = fixture.package("cyclic-probe");
    let image = bootstrap_build(&probe, "cyclic-probe");
    let report = function_claim(&probe, &image, "bump").unwrap();
    assert!(report.contains("exact key/count reads and ordered key/count writes"), "{report}");

    let mutex = fixture.0.join("mutex-callbacks");
    fs::create_dir(&mutex).unwrap();
    fs::copy(checkout.join("tests/fixtures/mutex-transactions.truss"), mutex.join("main.truss"))
        .unwrap();
    fs::write(mutex.join("package.truss"), "package \"mutex-callbacks\" {}").unwrap();
    success(truss("lock", &mutex).arg("--offline"));
    let image = bootstrap_build(&mutex, "mutex-callbacks");
    let report = scope_report(&mutex, &image, &["--mutex"]);
    for claim in [
        "verified 4 linked mutex callbacks",
        "mutex predicate ordered",
        "mutex update increment",
    ] {
        assert!(report.contains(claim), "{claim}\n{report}");
    }
}

// A probe built by the bootstrap transfers its scenarios to a bootstrap
// image whose selected function has the same relocated instructions.
#[test]
fn amd64_macos_bootstrap_probe_transfers_to_identical_relocated_bodies() {
    let fixture = Fixture::new();
    let probe = fixture.package("closed-heap");
    let probe_path = probe.join("probe.macho");
    fs::write(&probe_path, bootstrap_build(&probe, "closed-heap")).unwrap();
    let package = fixture.0.join("probe-target");
    fs::create_dir(&package).unwrap();
    let source = fs::read_to_string(probe.join("main.truss")).unwrap();
    let changed = source.replacen("roundtrip(41, 19, initial)", "roundtrip(43, 19, initial)", 1);
    assert_ne!(changed, source);
    fs::write(package.join("main.truss"), changed).unwrap();
    fs::write(package.join("package.truss"), "package \"probe-target\" {}").unwrap();
    success(truss("lock", &package).arg("--offline"));
    let image = bootstrap_build(&package, "probe-target");
    let scope = [
        "--function",
        "roundtrip",
        "--probe-package",
        probe.to_str().unwrap(),
        "--probe-image",
        probe_path.to_str().unwrap(),
    ];
    let report = scope_report(&package, &image, &scope);
    for line in [
        "scope exact relocated instructions for the selected function and its complete reachable Truss callee set",
        "probe verified 4 closed linked heap scenarios",
    ] {
        assert!(report.lines().any(|reported| reported == line), "{line}\n{report}");
    }
}

// The x86-64 macOS lowering keeps the rotate leaf out of a frame and
// replaces its calls with a literal amount by a rotate of the operand slot,
// as the ARM64 lowering does.
#[test]
fn amd64_macos_self_hosted_rotates_inline_their_literal_calls() {
    let fixture = Fixture::new();
    let (package, image) = self_hosted_image(&fixture, "rotates");
    // ror dword [rsp], 1; ror qword [rsp], 63; ror dword [rsp], 8
    let sites: [&[u8]; 3] =
        [&[0xc1, 0x0c, 0x24, 1], &[0x48, 0xc1, 0x0c, 0x24, 63], &[0xc1, 0x0c, 0x24, 8]];
    for site in sites {
        assert_eq!(image.windows(site.len()).filter(|window| window == &site).count(), 1);
    }
    let report = scope_report(&package, &image, &[]);
    assert!(report.starts_with("verified main's closed execution\n"), "{report}");
    // The leaf that a literal call never reaches is outside the call graph.
    for (name, bound) in [("rotate32", false), ("rotate64", true), ("mix", true), ("main", true)] {
        assert_eq!(report.contains(&format!("function {name} at __text+")), bound, "{name}\n{report}");
    }
    // ror rax, cl; ret ends the 64-bit leaf, which mix calls with its amount.
    let leaf = reported_function(&report, "rotate64");
    assert!(image[leaf.clone()].ends_with(&[0x48, 0xd3, 0xc8, 0xc3]));
    assert_eq!(leaf.len(), 26);

    let at = |site: &[u8]| image.windows(site.len()).position(|window| window == site).unwrap();
    let mut amount = image.clone();
    amount[at(sites[1]) + 4] = 62;
    reject_scope(&package, &amount, &[], "inline rotate differs from the approved callee or admitted literal shift");
    let mut width = image.clone();
    width[at(sites[1])] = 0x90; // nop; ror dword [rsp], 63
    reject_scope(&package, &width, &[], "inline rotate differs from the approved callee or admitted literal shift");
    let mut bound = image.clone();
    bound[leaf.start + 12] = 62; // cmp rax, 62 admits one amount fewer
    let unchanged = scope_report(&package, &bound, &[]);
    assert!(unchanged.contains("function rotate64 at __text+"));
    let mut direction = image.clone();
    direction[leaf.end - 2] = 0xc0; // rol rax, cl
    assert!(!verify_scope(&package, &direction, &[]).status.success());

    let error = function_claim(&package, &image, "main").unwrap_err();
    assert!(error.contains("symbolic scalar validation does not admit an inline rotate"), "{error}");
    assert!(function_claim(&package, &image, "mix").is_ok());
}

// The x86-64 macOS lowering keeps the locals and operands of a small loop
// leaf in registers, as the ARM64 lowering does. The leaf has no frame and
// keeps every bounds and overflow check.
#[test]
fn amd64_macos_self_hosted_loop_leaves_run_in_registers() {
    let fixture = Fixture::new();
    let (package, image) = self_hosted_image(&fixture, "register-leaves");
    let report = scope_report(&package, &image, &[]);
    assert!(report.starts_with("verified main and its linked borrowed calls\n"), "{report}");
    for name in ["tally", "fill"] {
        let body = &image[reported_function(&report, name)];
        // mov rsi, [rsp + 40]: the first argument word, with no frame.
        assert!(body.starts_with(&[0x48, 0x8b, 0x74, 0x24, 0x28]), "{name}");
        assert!(!body.windows(PROLOGUE.len()).any(|window| window == PROLOGUE), "{name}");
        assert_eq!(body.last(), Some(&0xc3), "{name}");
        // Each indexed access keeps its guard: jb over ud2.
        assert!(body.windows(4).any(|window| window == [0x72, 0x02, 0x0f, 0x0b]), "{name}");
    }
    assert!(image[reported_function(&report, "main")].starts_with(&PROLOGUE));

    // The byte count adds each sixteen-byte group's matches before the
    // scalar loop counts the tail: movdqu, pcmpeqb, pmovmskb, popcnt.
    let tally = reported_function(&report, "tally");
    let group = [0x66, 0x0f, 0x74, 0xc1, 0x66, 0x0f, 0xd7, 0xc0, 0xf3, 0x0f, 0xb8, 0xc0];
    assert!(image[tally.clone()].windows(group.len()).any(|window| window == group));
    // add r9, 16 becomes add r9, 15, which counts one byte of each group twice.
    let advance = [0x49, 0x83, 0xc1, 0x10];
    let overlapped = replace_in(&image, tally.clone(), &advance, &[0x49, 0x83, 0xc1, 0x0f]);
    reject_scope(&package, &overlapped, &[], "return or trap differs from the typed core");
    // Another vector operand does not decode.
    let compare = [0x66, 0x0f, 0x74, 0xc1];
    let swapped = replace_in(&image, tally.clone(), &compare, &[0x66, 0x0f, 0x74, 0xc0]);
    reject_scope(&package, &swapped, &[], "unsupported amd64 opcode");

    // sete al becomes setne al in the comparison with the marker.
    let equal = [0x40, 0x0f, 0x94, 0xc0];
    let changed = replace_in(&image, tally.clone(), &equal, &[0x40, 0x0f, 0x95, 0xc0]);
    reject_scope(&package, &changed, &[], "return or trap differs from the typed core");
    // The store writes one element below its index.
    let fill = reported_function(&report, "fill");
    let store = [0x44, 0x89, 0x14, 0x90]; // mov [rax + rdx * 4], r10d
    let shifted = replace_in(&image, fill, &store, &[0x44, 0x89, 0x14, 0x50]);
    assert!(!verify_scope(&package, &shifted, &[]).status.success());
}

// The x86-64 macOS lowering keeps the most used scalar locals of a framed
// loop function in preserved registers, as the ARM64 lowering does. The
// function saves each register in its frame and restores it before it
// returns, and the loop models find their state in those registers.
#[test]
fn amd64_macos_self_hosted_framed_loops_keep_locals_in_preserved_registers() {
    let fixture = Fixture::new();
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR"));
    let package = fixture.0.join("clear-words");
    fs::create_dir(&package).unwrap();
    for file in ["main.truss", "package.truss"] {
        fs::copy(checkout.join("tests/fixtures/clear-words").join(file), package.join(file)).unwrap();
    }
    success(truss("lock", &package).arg("--offline"));
    let image = self_hosted_build(&fixture, &package, "clear-words");
    let report = function_claim(&package, &image, "clear_words").unwrap();
    assert!(report.contains("scope symbolic-length UInt64 slice fill"), "{report}");
    let body = claimed_function(&report, "clear_words");
    assert!(image[body.clone()].starts_with(&PROLOGUE));
    // mov [rbp + disp32], rbx saves the register, and pop rbx; add rsp, 8
    // stores the loop index in it.
    let save = [0x48, 0x89, 0x9d];
    let store = [0x5b, 0x48, 0x83, 0xc4, 0x08];
    let restore = [0x48, 0x8b, 0x9d];
    for sequence in [&save[..], &store[..], &restore[..]] {
        assert!(image[body.clone()].windows(sequence.len()).any(|window| window == sequence));
    }
    assert!(scope_report(&package, &image, &[]).starts_with("verified main"));

    // Without the restore, the function returns with the caller's RBX lost.
    let at = body.clone().rev().find(|&at| image[at..].starts_with(&restore)).unwrap();
    let mut lost = image.clone();
    lost[at..at + 7].copy_from_slice(&[0x0f, 0x1f, 0x80, 0, 0, 0, 0]); // a seven-byte nop
    assert!(function_claim(&package, &lost, "clear_words").is_err());
    reject_scope(&package, &lost, &[], "native return fails to restore its frame and return address");
}
