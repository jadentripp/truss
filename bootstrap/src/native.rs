// Copyright Bret Taylor

use std::{
    collections::BTreeSet,
    fs,
    io::{self, Write as _},
    path::{Path, PathBuf},
    process,
    sync::atomic::{AtomicU64, Ordering},
};

use truss::digest::{Digest, sha256};

use crate::{
    artifact, asm, core_codegen, elf_exec,
    host::Import,
    ir::Program,
    linked, linked_elf, macho_exec,
    native_dependencies,
    native_evidence, native_validate,
    package::Loaded,
    target::Target,
    verify_image::native_host,
};

const EVIDENCE: &[u8] = b"TRUSS\0\0\x03";
const HOST_EVIDENCE: &[u8] = b"TRUSS\0\0\x04";
const AMD64_DARWIN_EVIDENCE: &[u8] = b"TRUSS\0\0\x05";

pub fn link(
    program: &Program,
    lock_id: Digest,
    source_id: Digest,
    destination: &Path,
) -> Result<Executable, String> {
    link_with_traps(program, lock_id, source_id, destination, false)
}

pub(crate) fn link_with_traps(
    program: &Program,
    lock_id: Digest,
    source_id: Digest,
    destination: &Path,
    debug_traps: bool,
) -> Result<Executable, String> {
    let compiled = compile_image(
        program,
        lock_id,
        source_id,
        debug_traps,
        Target::DarwinArm64,
    )?;
    write_image(
        &compiled.code,
        &compiled.evidence,
        &compiled.symbols,
        destination,
    )
}

pub(crate) fn link_linux(
    program: &Program,
    lock_id: Digest,
    source_id: Digest,
    destination: &Path,
) -> Result<Executable, String> {
    let compiled = compile_image(program, lock_id, source_id, false, Target::LinuxArm64)?;
    let image = elf_exec::link_source(&compiled.code)?;
    stage_checked_linux_image(&image, &compiled.code, destination)
}

pub(crate) fn link_linux_amd64(program: &Program, destination: &Path) -> Result<Executable, String> {
    let code = crate::amd64_codegen::generate(program)?;
    let image = crate::elf_amd64::link(&code)?;
    crate::linked_elf_amd64::verify(&image, &code)?;
    stage_executable(&image, destination)
}

/// The checked x86-64 macOS object with the evidence and local symbols that
/// bind its image to the package inputs.
struct DarwinAmd64 {
    code: crate::elf_amd64::Object,
    sites: Vec<crate::amd64_codegen::Site>,
    evidence: Vec<u8>,
    symbols: Vec<macho_exec::LocalSymbol>,
}

fn darwin_amd64_object(
    program: &Program,
    lock_id: Digest,
    source_id: Digest,
    debug_traps: bool,
) -> Result<DarwinAmd64, String> {
    let (code, sites) = crate::amd64_codegen::generate_darwin_sites(program, debug_traps)?;
    let mut evidence = AMD64_DARWIN_EVIDENCE.to_vec();
    evidence.extend_from_slice(lock_id.as_bytes());
    evidence.extend_from_slice(source_id.as_bytes());
    evidence.extend_from_slice(sha256(&code.text).as_bytes());
    // These assumptions describe symbols that the Darwin loader resolves.
    let assumptions = crate::macho_amd64::host_symbols(&code)?;
    evidence.extend_from_slice(&(assumptions.len() as u32).to_le_bytes());
    for symbol in assumptions {
        let name = crate::macho_amd64::symbol_assumption(symbol);
        evidence.extend_from_slice(&(name.len() as u32).to_le_bytes());
        evidence.extend_from_slice(name.as_bytes());
    }
    let mut symbols = Vec::new();
    for (id, function) in program.functions.iter().enumerate() {
        if Some(id) == program.entry {
            continue;
        }
        let Some(&offset) = code.functions.get(id) else { continue };
        let mut name = match function.representation_scope {
            Some(scope) => format!("_truss$provider{scope}${}", function.name),
            None => format!("_truss${}", function.name),
        };
        // Displayed type names can repeat across nominal scopes. Keep
        // every specialization distinguishable in native tools.
        if function.name.contains('<') {
            name.push_str(&format!("${id}"));
        }
        symbols.push(macho_exec::LocalSymbol {
            name,
            offset: u32::try_from(offset).map_err(|_| "amd64 text exceeds the Mach-O format")?,
        });
    }
    symbols.sort_by_key(|symbol| symbol.offset);
    symbols.dedup_by_key(|symbol| symbol.offset);
    Ok(DarwinAmd64 { code, sites, evidence, symbols })
}

pub(crate) fn link_darwin_amd64(
    program: &Program,
    lock_id: Digest,
    source_id: Digest,
    destination: &Path,
    debug_traps: bool,
) -> Result<Executable, String> {
    let object = darwin_amd64_object(program, lock_id, source_id, debug_traps)?;
    if crate::macho_amd64::managed_import(&object.code)? {
        return Err("Rustls native import requires truss build-native".into());
    }
    stage_executable(&darwin_amd64_image(&object)?, destination)
}

fn darwin_amd64_image(object: &DarwinAmd64) -> Result<Vec<u8>, String> {
    let image = crate::macho_amd64::link(&object.code, &object.evidence, &object.symbols)?.image;
    crate::macho_amd64::verify(&image, &object.code, &object.evidence, &object.symbols)
        .map_err(|error| format!("native link verification failed: {error}"))?;
    Ok(image)
}

pub(crate) fn verify_darwin_amd64(
    path: &Path,
    program: &Program,
    lock: Digest,
    source: Digest,
    scope: crate::verify_image::amd64::Scope<'_>,
) -> Result<String, String> {
    let image = artifact::read_bytes(path)?;
    // The self-hosted lowering differs from the bootstrap's, so its images
    // are validated instruction by instruction rather than by regeneration.
    // A scoped check of a bootstrap image regenerates it and then validates
    // its instructions in the same way.
    if !matches!(scope, crate::verify_image::amd64::Scope::Closed)
        || crate::macho_amd64::Bound::read(&image).is_ok_and(|bound| bound.self_hosted())
    {
        return crate::verify_image::amd64::verify(&image, program, lock, source, scope);
    }
    darwin_amd64_checked(&image, program, lock, source)?;
    Ok(format!(
        "verified complete amd64 Mach-O image\ntarget {}\npackage-lock-sha256 {lock}\nsource-sha256 {source}\nimage-sha256 {}\npremise the Darwin loader binds each host symbol to its documented operation",
        Target::DarwinAmd64.name(),
        sha256(&image),
    ))
}

// Regenerate the object for an image and verify the image against it. A
// debug-trap build and an ordinary build are both admitted.
fn darwin_amd64_checked(
    image: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<DarwinAmd64, String> {
    let check = |debug_traps| {
        let mut object = darwin_amd64_object(program, lock, source, debug_traps)?;
        darwin_amd64_verify(image, &mut object)?;
        Ok(object)
    };
    check(false).or_else(|error: String| check(true).map_err(|_| error))
}

/// The function byte ranges of a verified bootstrap image, relative to
/// `__text`, and the text itself.
pub(crate) fn darwin_amd64_source_ranges(
    image: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<(std::collections::BTreeMap<usize, std::ops::Range<usize>>, Vec<u8>), String> {
    let object = darwin_amd64_checked(image, program, lock, source)?;
    let entry = crate::macho_amd64::ENTRY_BYTES;
    let mut starts: Vec<_> = object.code.functions.iter().copied().enumerate().collect();
    starts.sort_by_key(|&(_, start)| start);
    let mut ranges = std::collections::BTreeMap::new();
    for (index, &(id, start)) in starts.iter().enumerate() {
        let end = starts.get(index + 1).map_or(object.code.text.len(), |&(_, next)| next);
        ranges.insert(id, entry + start..entry + end);
    }
    let text = image
        .get(macho_exec::CODE_OFFSET..macho_exec::CODE_OFFSET + entry + object.code.text.len())
        .ok_or("truncated amd64 Mach-O text")?
        .to_vec();
    Ok((ranges, text))
}

/// The function ranges of a bootstrap image in address order, relative to
/// `__text`, once the image is the regenerated object of this program.
pub(crate) fn darwin_amd64_function_ranges(
    image: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<Vec<std::ops::Range<usize>>, String> {
    let object = darwin_amd64_checked(image, program, lock, source)?;
    let entry = crate::macho_amd64::ENTRY_BYTES;
    let mut starts = object.code.functions.clone();
    starts.sort_unstable();
    // Each function ends with `leave; ret`. The shared trap follows the last.
    let text = &object.code.text;
    let end = if text.ends_with(&[0xc9, 0xc3, 0x0f, 0x0b]) { text.len() - 2 } else { text.len() };
    Ok(starts
        .iter()
        .enumerate()
        .map(|(index, &start)| entry + start..entry + starts.get(index + 1).copied().unwrap_or(end))
        .collect())
}

/// A source site of a bootstrap image: the extent of its lowering in
/// `__text` and each adapter call within it.
pub(crate) struct DarwinAmd64Site {
    pub(crate) function: usize,
    pub(crate) source: crate::verify_image::CallSite,
    pub(crate) range: std::ops::Range<usize>,
    pub(crate) adapters: Vec<(usize, &'static str)>,
}

/// The source sites of a bootstrap image in emitted order, once the image is
/// the regenerated object of this program. Every instruction of a site is
/// therefore what the checked lowering emits for its source operation.
pub(crate) fn darwin_amd64_sites(
    image: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<Vec<DarwinAmd64Site>, String> {
    use crate::elf_amd64::CallTarget;

    let object = darwin_amd64_checked(image, program, lock, source)?;
    let entry = crate::macho_amd64::ENTRY_BYTES;
    let mut calls = object.code.calls.iter().peekable();
    let mut sites = Vec::new();
    let mut previous: Option<(usize, usize)> = None;
    for site in &object.sites {
        let start = match previous {
            Some((function, end)) if function == site.function => end,
            _ => *object
                .code
                .functions
                .get(site.function)
                .ok_or("regenerated site names an unemitted function")?,
        };
        if site.end < start {
            return Err("regenerated sites are not in emitted order".into());
        }
        let mut adapters = Vec::new();
        while let Some(call) = calls.next_if(|call| call.offset < site.end) {
            if matches!(call.target, CallTarget::Local(_)) {
                continue;
            }
            if call.offset < start {
                return Err("regenerated host call lies outside every source site".into());
            }
            adapters.push((entry + call.offset, crate::macho_amd64::adapter(call.target)?.name));
        }
        previous = Some((site.function, site.end));
        sites.push(DarwinAmd64Site {
            function: site.function,
            source: site.source,
            range: entry + start..entry + site.end,
            adapters,
        });
    }
    if calls.any(|call| !matches!(call.target, CallTarget::Local(_))) {
        return Err("regenerated host call lies outside every source site".into());
    }
    Ok(sites)
}

fn darwin_amd64_verify(image: &[u8], object: &mut DarwinAmd64) -> Result<(), String> {
    // A managed image carries its approved native lock after the evidence.
    // A malformed image has none, and fails the structural check below.
    let bound = crate::macho_amd64::Bound::read(image).ok();
    if let Some(native_lock) = bound.and_then(|bound| bound.native_lock) {
        if !crate::macho_amd64::managed_import(&object.code)? {
            return Err("unexpected native lock identity on an ordinary image".into());
        }
        native_evidence::append(&mut object.evidence, native_lock);
    }
    crate::macho_amd64::verify(image, &object.code, &object.evidence, &object.symbols)
}

pub(crate) fn verify_linux_amd64(
    path: &Path, program: &Program, lock: Digest, source: Digest,
) -> Result<String, String> {
    use crate::elf_amd64::{CallTarget, Syscall};

    let code = crate::amd64_codegen::generate(program)?;
    let image = artifact::read_bytes(path)?;
    crate::linked_elf_amd64::verify(&image, &code)?;
    let uses = |binding| code.calls.iter().any(|call| call.target == CallTarget::Host(binding));
    let descriptor_path = if uses(Syscall::StoreDescriptorPath) {
        "\nchecked workspace descriptor path link and thunk\npremise Linux procfs maps /proc/self/fd entries to the live descriptors, and readlinkat writes at most the offered path extent"
    } else {
        ""
    };
    let threads = if uses(Syscall::ThreadSpawn) || uses(Syscall::ThreadJoin) {
        "\nchecked scoped thread links and thunks\npremises Linux applies the guard mapping, starts the child on the selected stack, clears and wakes its TID on exit, and makes completed worker writes visible to the joiner"
    } else {
        ""
    };
    let synchronization = if uses(Syscall::MutexTryLock)
        || uses(Syscall::MutexLock)
        || uses(Syscall::ChannelSend)
        || uses(Syscall::ChannelReceive)
    {
        "\nchecked synchronization links and thunks\npremises amd64 provides coherent aligned atomic accesses and load-acquire and store-release ordering, and Linux implements private futex wait and wake for mutexes"
    } else {
        ""
    };
    Ok(format!(
        "verified complete amd64 ELF image\ntarget {}\npackage-lock-sha256 {lock}\nsource-sha256 {source}\nimage-sha256 {}{descriptor_path}{threads}{synchronization}",
        Target::LinuxAmd64.name(), sha256(&image),
    ))
}

pub(crate) struct LinuxCompiler<'a> {
    pub(crate) compiler: &'a Path,
    pub(crate) package: &'a Path,
    pub(crate) replay_only: bool,
}

impl LinuxCompiler<'_> {
    pub(crate) fn verify_static(
        &self,
        path: &Path,
        target: Target,
        loaded: &Loaded,
    ) -> Result<String, String> {
        let machine = match target {
            Target::LinuxArm64 => 183u16,
            Target::LinuxAmd64 => 62u16,
            _ => return Err("static image reproduction requires a Linux target".into()),
        };
        let image = artifact::read_bytes(path)?;
        let stage = Stage::near(&std::env::temp_dir().join("image"))?;
        let rebuilt = stage.path().join("image");
        let mut command = process::Command::new(self.compiler);
        command
            .env_clear()
            .env("PATH", "/nonexistent")
            .args(["build", "--offline", "--locked", "--target", target.name()])
            .arg(self.package)
            .arg("-o")
            .arg(&rebuilt);
        if self.replay_only {
            command.arg("--replay-only");
        }
        let status = command.status().map_err(|error| io_error(self.compiler, error))?;
        if !status.success() {
            return Err(format!("static Linux image rebuild exited with {status}"));
        }
        if artifact::read_bytes(&rebuilt)? != image {
            return Err("Linux ELF image differs from the supplied compiler's rebuild".into());
        }
        if !image.starts_with(b"\x7fELF\x02\x01\x01")
            || image.get(16..18) != Some(&2u16.to_le_bytes())
            || image.get(18..20) != Some(&machine.to_le_bytes())
        {
            return Err("reproduced image is not an ELF64 executable for the selected target".into());
        }
        Ok(format!(
            "reproduced complete Linux ELF image\ntarget {}\npackage-lock-sha256 {}\nsource-sha256 {}\nimage-sha256 {}\nscope byte equality under the supplied compiler\npremises supplied compiler's source and proof checking, lowering, and ELF emission",
            target.name(), loaded.lock_id, loaded.source_id, sha256(&image),
        ))
    }

    fn link(
        self,
        destination: &Path,
        target: Target,
        profile: &str,
        seal: impl FnOnce(&mut [u8]) -> Result<(), String>,
    ) -> Result<(Executable, Digest), String> {
        let stage = Stage::near(destination)?;
        let candidate = stage.path().join("candidate");
        let mut command = process::Command::new(self.compiler);
        command.env_clear().env("PATH", "/nonexistent");
        let architecture = match target {
            Target::LinuxAmd64 => {
                command.arg("linux-amd64-native-candidate").arg(profile);
                "amd64"
            }
            Target::LinuxArm64 => {
                let candidate = if profile == "sqlite-probe" {
                    "linux-sqlite-candidate".into()
                } else {
                    format!("linux-{profile}-candidate")
                };
                command.arg(candidate);
                "ARM64"
            }
            _ => return Err("unsupported target for self-hosted Linux native candidate".into()),
        };
        command.arg(self.package).arg(&candidate);
        if self.replay_only {
            command.arg("--replay-only");
        }
        let status = command.status().map_err(|error| io_error(self.compiler, error))?;
        if !status.success() {
            return Err(format!("self-hosted {architecture} native candidate build exited with {status}"));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if candidate.symlink_metadata().map_err(|error| io_error(&candidate, error))?
                .permissions().mode() & 0o111 != 0
            {
                return Err(format!("self-hosted {architecture} native candidate must be nonexecutable"));
            }
        }
        let maximum = crate::elf_amd64::MAX_TEXT + 3 * 65536;
        let mut image = crate::linux_sqlite_bundle::read_local(stage.path(), "candidate", maximum)?;
        seal(&mut image)?;
        let path = stage.path().join("program");
        write_executable(&path, &image).map_err(|error| io_error(&path, error))?;
        Ok((Executable { stage, path }, sha256(&image)))
    }
}

fn sqlite_candidate_profile(profile: crate::linux_sqlite_bundle::Profile) -> &'static str {
    use crate::linux_sqlite_bundle::Profile;
    match profile {
        Profile::Version => "sqlite-probe",
        Profile::Lifecycle => "sqlite-lifecycle",
        Profile::Query => "sqlite-query",
        Profile::Shared => "sqlite-shared",
        Profile::Tool => "sqlite-tool",
    }
}

fn link_linux_amd64_sqlite(
    program: &Program,
    source: Digest,
    destination: &Path,
    approval: &crate::linux_sqlite_bundle::TargetApproval,
    producer: Option<LinuxCompiler<'_>>,
) -> Result<(Executable, Digest), String> {
    let profile = approval.evidence.profile;
    let code = crate::amd64_codegen::generate_sqlite(program, profile)?;
    if let Some(producer) = producer {
        return producer.link(
            destination,
            approval.target,
            sqlite_candidate_profile(profile),
            |image| crate::elf_amd64_dynamic::seal_sqlite_candidate(image, &code, approval, source),
        );
    }
    let image = crate::elf_amd64_dynamic::link_profile(&code, approval, source)?;
    crate::elf_amd64_dynamic::verify_profile(&image, &code, approval, source)?;
    Ok((stage_executable(&image, destination)?, sha256(&image)))
}

pub(crate) fn verify_linux_sqlite(
    path: &Path,
    program: &Program,
    source: Digest,
    approval: &crate::linux_sqlite_bundle::TargetApproval,
    producer: Option<LinuxCompiler<'_>>,
) -> Result<String, String> {
    let image = artifact::read_bytes(path)?;
    let evidence = &approval.evidence;
    let architecture = match (approval.target, producer) {
        (target @ (Target::LinuxArm64 | Target::LinuxAmd64), Some(producer)) => {
            let temporary = std::env::temp_dir().join("truss-sqlite-verify");
            let (regenerated, _) =
                link_linux_sqlite(program, source, &temporary, approval, Some(producer))?;
            if artifact::read_bytes(&regenerated.path)? != image {
                return Err(
                    "self-hosted SQLite image differs from the regenerated sealed candidate".into(),
                );
            }
            if target == Target::LinuxAmd64 {
                "self-hosted amd64"
            } else {
                "self-hosted ARM64"
            }
        }
        (Target::LinuxAmd64, None) => {
            let code = crate::amd64_codegen::generate_sqlite(program, evidence.profile)?;
            crate::elf_amd64_dynamic::verify_profile(&image, &code, approval, source)?;
            "amd64"
        }
        (Target::LinuxArm64, None) => {
            let code = arm64_sqlite_code(program, evidence.profile)?;
            crate::elf_sqlite::verify(&image, &code, evidence, source)?;
            "ARM64"
        }
        _ => return Err("unsupported target for Linux SQLite verification".into()),
    };
    Ok(format!(
        "verified complete {architecture} SQLite ELF image ({:?})\ntarget {}\nnative-lock-sha256 {}\npackage-lock-sha256 {}\nsource-sha256 {source}\nimage-sha256 {}",
        evidence.profile,
        approval.target.name(),
        evidence.lock,
        evidence.package,
        sha256(&image),
    ))
}

fn arm64_sqlite_code(
    program: &Program,
    profile: crate::linux_sqlite_bundle::Profile,
) -> Result<asm::ObjectCode, String> {
    asm::assemble(&core_codegen::generate_linux_sqlite(
        program,
        profile == crate::linux_sqlite_bundle::Profile::Tool,
    )?)
}

pub(crate) fn link_linux_sqlite(
    program: &Program,
    source: Digest,
    destination: &Path,
    approval: &crate::linux_sqlite_bundle::TargetApproval,
    producer: Option<LinuxCompiler<'_>>,
) -> Result<(Executable, Digest), String> {
    if approval.target == Target::LinuxAmd64 {
        return link_linux_amd64_sqlite(program, source, destination, approval, producer);
    }
    let evidence = &approval.evidence;
    let code = arm64_sqlite_code(program, evidence.profile)?;
    if let Some(producer) = producer {
        return producer.link(
            destination,
            approval.target,
            sqlite_candidate_profile(evidence.profile),
            |image| crate::elf_sqlite::seal_sqlite_candidate(image, &code, evidence, source),
        );
    }
    let image = crate::elf_sqlite::link(&code, evidence, source)?;
    crate::elf_sqlite::verify(&image, &code, evidence, source)?;
    Ok((stage_executable(&image, destination)?, sha256(&image)))
}

fn link_linux_amd64_tls(
    program: &Program,
    source: Digest,
    destination: &Path,
    approval: &crate::linux_tls_bundle::TargetApproval,
    producer: Option<LinuxCompiler<'_>>,
) -> Result<(Executable, Digest), String> {
    let code = crate::amd64_codegen::generate_tls(program)?;
    if let Some(producer) = producer {
        return producer.link(destination, approval.target, "tls-engine", |image| {
            crate::elf_amd64_dynamic::seal_tls_candidate(image, &code, approval, source)
        });
    }
    let image = crate::elf_amd64_dynamic::link_tls(&code, approval, source)?;
    crate::elf_amd64_dynamic::verify_tls(&image, &code, approval, source)?;
    Ok((stage_executable(&image, destination)?, sha256(&image)))
}

pub(crate) fn verify_linux_tls(
    path: &Path,
    program: &Program,
    source: Digest,
    approval: &crate::linux_tls_bundle::TargetApproval,
    producer: Option<LinuxCompiler<'_>>,
) -> Result<String, String> {
    let image = artifact::read_bytes(path)?;
    let evidence = approval.evidence;
    let architecture = match (approval.target, producer) {
        (target @ (Target::LinuxAmd64 | Target::LinuxArm64), Some(producer)) => {
            let temporary = std::env::temp_dir().join("truss-tls-verify");
            let (regenerated, _) = link_linux_tls(program, source, &temporary, approval, Some(producer))?;
            if artifact::read_bytes(&regenerated.path)? != image {
                return Err("self-hosted TLS image differs from the regenerated sealed candidate".into());
            }
            if target == Target::LinuxAmd64 { "self-hosted amd64" } else { "self-hosted ARM64" }
        }
        (Target::LinuxAmd64, None) => {
            let code = crate::amd64_codegen::generate_tls(program)?;
            crate::elf_amd64_dynamic::verify_tls(&image, &code, approval, source)?;
            "amd64"
        }
        (Target::LinuxArm64, None) => {
            let code = asm::assemble(&core_codegen::generate_linux_tls(program)?)?;
            crate::elf_tls::verify(&image, &code, evidence, source)?;
            "ARM64"
        }
        _ => return Err("unsupported target for Linux TLS verification".into()),
    };
    Ok(format!(
        "verified complete {architecture} TLS ELF image\ntarget {}\nnative-lock-sha256 {}\npackage-lock-sha256 {}\nsource-sha256 {source}\nimage-sha256 {}",
        approval.target.name(), evidence.lock, evidence.package, sha256(&image),
    ))
}

pub(crate) fn link_linux_tls(
    program: &Program,
    source: Digest,
    destination: &Path,
    approval: &crate::linux_tls_bundle::TargetApproval,
    producer: Option<LinuxCompiler<'_>>,
) -> Result<(Executable, Digest), String> {
    if approval.target == Target::LinuxAmd64 {
        return link_linux_amd64_tls(program, source, destination, approval, producer);
    }
    let code = asm::assemble(&core_codegen::generate_linux_tls(program)?)?;
    if let Some(producer) = producer {
        return producer.link(destination, approval.target, "tls-engine", |image| {
            crate::elf_tls::seal_engine_candidate(image, &code, approval.evidence, source)
        });
    }
    let image = crate::elf_tls::link(&code, approval.evidence, source)?;
    Ok((stage_executable(&image, destination)?, sha256(&image)))
}

pub(crate) fn link_approved(
    program: &Program,
    lock_id: Digest,
    source_id: Digest,
    destination: &Path,
    approval: &native_dependencies::Approval,
    target: Target,
) -> Result<(Executable, Digest), String> {
    if target == Target::DarwinAmd64 {
        let mut object = darwin_amd64_object(program, lock_id, source_id, false)?;
        if !crate::macho_amd64::managed_import(&object.code)? {
            return Err("native build has no Rustls native imports".into());
        }
        native_evidence::append(&mut object.evidence, approval.lock_identity());
        let image = darwin_amd64_image(&object)?;
        native_dependencies::check_build_image(approval, &image, target)?;
        let digest = sha256(&image);
        return Ok((stage_executable(&image, destination)?, digest));
    }
    let mut compiled = compile_image(program, lock_id, source_id, false, Target::DarwinArm64)?;
    native_evidence::append(&mut compiled.evidence, approval.lock_identity());
    let image = checked_macho_image(
        &compiled.code,
        &compiled.evidence,
        &compiled.symbols,
        Some(approval),
    )?;
    let digest = sha256(&image);
    Ok((stage_executable(&image, destination)?, digest))
}

pub(crate) fn link_self_hosted(
    compiler: &Path,
    package: &Path,
    program: &Program,
    loaded: &Loaded,
    destination: &Path,
    approval: &native_dependencies::Approval,
    target: Target,
) -> Result<(Executable, Digest), String> {
    if target == Target::DarwinAmd64 {
        return link_self_hosted_darwin_amd64(compiler, package, program, loaded, destination, approval);
    }
    let stage = Stage::near(destination)?;
    let status = process::Command::new(compiler)
        .env_clear()
        .env("PATH", "/nonexistent")
        .arg("native-candidate")
        .arg(package)
        .arg(stage.path().join("candidate"))
        .status()
        .map_err(|error| io_error(compiler, error))?;
    if !status.success() {
        return Err(format!(
            "self-hosted native candidate build exited with {status}"
        ));
    }
    let image = native_dependencies::read_candidate(stage.path(), target)?;
    let image = linked::bind_native_lock(&image, approval.lock_identity())?;
    native_dependencies::check_build_image(approval, &image, target)?;
    native_host::verify_bytes(&image, program, loaded.lock_id, loaded.source_id)
        .map_err(|error| format!("self-hosted native candidate verification failed: {error}"))?;
    let directory = destination
        .parent()
        .ok_or("expected a native bundle directory")?;
    if native_dependencies::approve_build(directory, loaded.lock_id, target)? != *approval {
        return Err("native dependency approval changed during self-hosted compilation".into());
    }
    let path = stage.path().join("program");
    write_executable(&path, &image).map_err(|error| io_error(&path, error))?;
    Ok((Executable { stage, path }, sha256(&image)))
}

// The self-hosted compiler emits an inert candidate. Bind the approved native
// lock into its evidence, relink, and accept the result only when it is the
// image that this bootstrap would bind for the same candidate.
fn link_self_hosted_darwin_amd64(
    compiler: &Path,
    package: &Path,
    program: &Program,
    loaded: &Loaded,
    destination: &Path,
    approval: &native_dependencies::Approval,
) -> Result<(Executable, Digest), String> {
    let target = Target::DarwinAmd64;
    let _ = program;
    let stage = Stage::near(destination)?;
    let status = process::Command::new(compiler)
        .env_clear()
        .env("PATH", "/nonexistent")
        .arg("darwin-amd64-native-candidate")
        .arg(package)
        .arg(stage.path().join("candidate"))
        .status()
        .map_err(|error| io_error(compiler, error))?;
    if !status.success() {
        return Err(format!(
            "self-hosted native candidate build exited with {status}"
        ));
    }
    let candidate = native_dependencies::read_candidate(stage.path(), target)?;
    let image = crate::macho_amd64::bind_native_lock(&candidate, approval.lock_identity())?;
    native_dependencies::check_build_image(approval, &image, target)?;
    crate::macho_amd64::check_self_hosted(&image, loaded.lock_id, loaded.source_id)
        .map_err(|error| format!("self-hosted native candidate verification failed: {error}"))?;
    let directory = destination
        .parent()
        .ok_or("expected a native bundle directory")?;
    if native_dependencies::approve_build(directory, loaded.lock_id, target)? != *approval {
        return Err("native dependency approval changed during self-hosted compilation".into());
    }
    let path = stage.path().join("program");
    write_executable(&path, &image).map_err(|error| io_error(&path, error))?;
    Ok((Executable { stage, path }, sha256(&image)))
}

pub(crate) fn link_linux_assembly(
    assembly: &str,
    destination: &Path,
) -> Result<Executable, String> {
    let code = asm::assemble(assembly)?;
    let image = elf_exec::link(&code)?;
    stage_checked_linux_image(&image, &code, destination)
}

fn stage_checked_linux_image(
    image: &[u8],
    code: &asm::ObjectCode,
    destination: &Path,
) -> Result<Executable, String> {
    linked_elf::verify(image, code)
        .map_err(|error| format!("ELF link verification failed: {error}"))?;
    stage_executable(image, destination)
}

pub(crate) fn verify_linux(
    path: &Path,
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<String, String> {
    let compiled = compile_image(program, lock, source, false, Target::LinuxArm64)?;
    let image = artifact::read_bytes(path)?;
    let checked = linked_elf::verify(&image, &compiled.code)?;
    let stdio = if checked.standard_io {
        "\nchecked standard byte I/O links and thunks\npremises Linux read/write on descriptors 0 and 1 honor the single-byte stack buffers"
    } else {
        ""
    };
    let memory = if checked.memory_mapping {
        "\nchecked memory mapping links and thunks\npremises Linux mmap provides a fresh anonymous read/write extent or a raw errno, and munmap releases the submitted live extent"
    } else {
        ""
    };
    let clock = if checked.clock_read {
        "\nchecked clock read links and thunks\npremises Linux clock_gettime writes the signed seconds and nanoseconds to the private timespec on success, with the kernel providing monotonic order and realtime epoch semantics"
    } else {
        ""
    };
    let descriptors = if checked.descriptor_io {
        "\nchecked file descriptor I/O links and thunks\npremises Linux read and write honor the supplied buffer extents and report raw counts or errors, and close acts on the supplied descriptor"
    } else {
        ""
    };
    let open = if checked.open_path {
        "\npremise Linux openat reads through the first NUL of the admitted path and honors the submitted access and descriptor flags. For the exclusive directory shape, Linux flock supplies blocking advisory locking on the opened directory until the descriptor is released"
    } else {
        ""
    };
    let files = if checked.file_operations {
        "\npremise Linux pread64 and pwrite64 honor the counted spans and signed 64-bit offsets on nonappend regular-file descriptors, fsync acts on the supplied descriptor, and ftruncate uses the supplied signed 64-bit length"
    } else {
        ""
    };
    let stable_read = if checked.stable_read_at {
        "\nchecked stable-file pread64 failure normalization to the all-ones sentinel"
    } else {
        ""
    };
    let stat = if checked.descriptor_stat {
        "\npremise Linux fstat writes the ARM64 128-byte stat layout to the private scratch on success, with mode at byte 16 and signed size at byte 48"
    } else {
        ""
    };
    let directory = if checked.directory_batches {
        "\npremise Linux getdents64 honors the submitted mutable span up to INT_MAX and returns the byte count or a raw error, with the kernel defining the directory position and record layout"
    } else {
        ""
    };
    let publication = if checked.publication {
        "\nchecked file publication links and thunks\npremises Linux renameat2 with flags zero performs ordinary atomic replacement, unlinkat with flags zero removes a nondirectory path, mkdirat applies the submitted mode and umask, and fchmod sets the ordinary permissions of the submitted descriptor"
    } else {
        ""
    };
    let arguments = if checked.process_arguments {
        "\nchecked process argument entry and links\npremises Linux supplies an aligned initial stack, argc, and live NUL-terminated argv strings, and preserves TPIDR_EL0 for this thread"
    } else {
        ""
    };
    let process = if checked.process_run {
        "\nchecked process run entry, links, and thunk\npremises Linux supplies the aligned startup stack, argv and envp, preserves TPIDR_EL0, supplies process-copy semantics for clone(SIGCHLD), closes the private failure pipe on successful execve, and returns the exact child's wait status from wait4"
    } else {
        ""
    };
    let descriptor_path = if checked.descriptor_path {
        "\nchecked workspace descriptor path link and thunk\npremise Linux procfs maps /proc/self/fd entries to the live descriptors, and readlinkat writes at most the offered path extent"
    } else {
        ""
    };
    let identity = if checked.image_identity {
        "\nchecked the final 16-byte SHA-256 image identity and the local thunk that copies it"
    } else {
        ""
    };
    let tcp = if checked.tcp {
        "\nchecked TCP socket links and thunks\npremises Linux supplies IPv4 and IPv6 stream addresses and bounded socket transfers, honors nonblocking and close-on-exec flags, suppresses send SIGPIPE for MSG_NOSIGNAL, and reports socket readiness and errors through ppoll and SO_ERROR"
    } else {
        ""
    };
    let unix_socket = if checked.unix_socket {
        "\nchecked Unix stream socket link and thunk\npremises Linux interprets the counted pathname sockaddr and honors AF_UNIX, SOCK_STREAM, SOCK_NONBLOCK and SOCK_CLOEXEC"
    } else {
        ""
    };
    let udp = if checked.udp {
        "\nchecked UDP datagram links and thunks\npremises Linux honors the datagram socket flags and syscalls, writes at most the submitted payload and address extents, and reports a discarded datagram suffix through MSG_TRUNC"
    } else {
        ""
    };
    let signals = if checked.signals {
        "\nchecked signal mask and selection links and thunks\npremises Linux applies the selected thread-mask changes, writes one prior eight-byte mask, and returns or consumes at most one selected pending signal with zero timeout"
    } else {
        ""
    };
    let entropy = if checked.entropy {
        "\nchecked bounded kernel entropy link and thunk\npremise Linux getrandom with flags zero provides initialized cryptographic output within the submitted extent and reports the count or a raw error"
    } else {
        ""
    };
    let pipe = if checked.pipe {
        "\nchecked nonblocking pipe link and thunks\npremises Linux pipe2 atomically applies O_NONBLOCK and O_CLOEXEC, writes are bounded by the submitted extent, and the kernel permits the local SIGPIPE mask, pending inspection, and zero-time signal wait. The writer receives no unrelated concurrent SIGPIPE"
    } else {
        ""
    };
    let workers = if checked.process_workers {
        "\nchecked process worker links and thunks\npremises Linux supplies a copied single-threaded process, valid owned child PIDs, wait status, signal masks and timing. The supervisor is the sole reaper and signals only its live or unreaped children"
    } else {
        ""
    };
    let rooted = if checked.rooted {
        "\nchecked descriptor-relative rooted file links and thunks\npremises the chosen initial absolute path is trusted, supplied names are validated by the Truss caller, and Linux supplies directory identity, final-component nofollow, exclusive creation, same-directory rename, and unlink semantics"
    } else {
        ""
    };
    let poll_batch = if checked.poll_batch {
        "\nchecked bounded poll batch link and thunk\npremises Linux ppoll accesses at most the submitted 16 private eight-byte rows, reports readiness in revents, and accepts the private relative timeout without altering the signal mask"
    } else {
        ""
    };
    let environment = if checked.environment {
        "\nchecked process environment entry, local name search, and counted byte reads\npremises Linux supplies the aligned initial argc, argv and envp, preserves TPIDR_EL0, and leaves the NUL-terminated environment entries live and stable during lookup"
    } else {
        ""
    };
    let subprocess = if checked.subprocess_replace {
        "\nchecked explicit child argv and envp tables, link, and thunk\npremises Linux preserves both private pointer tables across clone and copies exactly the supplied NUL-terminated spans in execve. The close-on-exec pipe reports a returning execve and wait4 reports the selected child's state"
    } else {
        ""
    };
    let stdio_exec = if checked.subprocess_stdio {
        "\nchecked exec stdio, bounded argv/envp tables, close-on-exec launch report and selected-child routes\npremises Linux supplies pipe and exact-child wait semantics; the caller holds distinct live pipe ends with close-on-exec and is the sole reaper"
    } else {
        ""
    };
    let threads = if checked.scoped_threads {
        "\nchecked scoped thread links and thunks\npremises Linux supplies an aligned private mapping, applies the stack guard, starts the child on its selected stack, and clears and wakes the child TID on thread exit. Futex wait observes the same TID and join observes completed worker writes"
    } else {
        ""
    };
    let mutexes = if checked.mutexes {
        "\nchecked mutex synchronization links and thunks\npremises ARM64 supplies coherent acquire and release operations on the aligned lock word, and Linux supplies private futex wait and wake on the live word"
    } else {
        ""
    };
    Ok(format!(
        "verified statically linked ARM64 ELF image\n\
         target {}\n\
         lock {lock}\n\
         source {source}\n\
         image {}\n\
         entry virtual address {:#x}\n\
         checked ELF header, loader segments, entry instructions, and text at file offsets {:#x}..{:#x}\n\
         premises bootstrap ARM64 lowering and Linux ARM64 loader and exit semantics{stdio}{memory}{clock}{descriptors}{open}{files}{stable_read}{stat}{directory}{publication}{arguments}{process}{descriptor_path}{identity}{tcp}{unix_socket}{udp}{signals}{entropy}{pipe}{workers}{rooted}{poll_batch}{environment}{subprocess}{stdio_exec}{threads}{mutexes}",
        Target::LinuxArm64.name(),
        sha256(&image),
        checked.entry,
        checked.text.start,
        checked.text.end
    ))
}

struct CompiledImage {
    code: asm::ObjectCode,
    evidence: Vec<u8>,
    symbols: Vec<macho_exec::LocalSymbol>,
    starts: Vec<usize>,
}

fn compile_image(
    program: &Program,
    lock_id: Digest,
    source_id: Digest,
    debug_traps: bool,
    target: Target,
) -> Result<CompiledImage, String> {
    let assembly = core_codegen::generate_for_target(program, debug_traps, target)?;
    let (code, labels) = asm::assemble_with_labels(&assembly)?;
    let mut verified = Vec::new();
    let mut offsets = Vec::with_capacity(program.functions.len() + 1);
    let mut local_symbols = Vec::new();
    for (id, function) in program.functions.iter().enumerate() {
        let symbol = core_codegen::symbol(program, id);
        let offset = *labels
            .get(symbol.as_str())
            .ok_or("encoded function is missing its entry label")?;
        offsets.push(offset as usize);
        if Some(id) != program.entry {
            let mut name = match function.representation_scope {
                Some(scope) => format!("_truss$provider{scope}${}", function.name),
                None => format!("_truss${}", function.name),
            };
            // Displayed type names can repeat across nominal scopes. Keep
            // every specialization distinguishable in native tools.
            if function.name.contains('<') {
                name.push_str(&format!("${id}"));
            }
            local_symbols.push(macho_exec::LocalSymbol { name, offset });
        }
    }
    offsets.push(code.text.len());
    for (id, function) in program.functions.iter().enumerate() {
        if native_validate::admits(function) {
            let bytes = code
                .text
                .get(offsets[id]..offsets[id + 1])
                .ok_or("invalid encoded function range")?;
            native_validate::validate(function, bytes).map_err(|error| {
                format!(
                    "native semantic validation of {} failed: {error}",
                    function.name
                )
            })?;
            verified.push(
                u32::try_from(id).map_err(|_| "too many functions to record native evidence")?,
            );
        }
    }

    // ELF checks its local bindings directly. These assumptions describe
    // symbols that the Darwin dynamic loader resolves.
    let assumptions = if target == Target::DarwinArm64 {
        host_assumptions(&code)?
    } else {
        BTreeSet::new()
    };
    let mut evidence = if assumptions.is_empty() {
        EVIDENCE
    } else {
        HOST_EVIDENCE
    }
    .to_vec();
    evidence.extend_from_slice(lock_id.as_bytes());
    evidence.extend_from_slice(source_id.as_bytes());
    evidence.extend_from_slice(sha256(assembly.as_bytes()).as_bytes());
    evidence.extend_from_slice(sha256(&code.text).as_bytes());
    let count = u32::try_from(verified.len()).map_err(|_| "too many verified native functions")?;
    evidence.extend_from_slice(&count.to_le_bytes());
    for id in verified {
        evidence.extend_from_slice(&id.to_le_bytes());
    }
    append_host_assumptions(&mut evidence, &assumptions);

    Ok(CompiledImage {
        code,
        evidence,
        symbols: local_symbols,
        starts: offsets,
    })
}

pub(crate) fn bootstrap_source_ranges(
    image: &[u8],
    program: &Program,
    lock_id: Digest,
    source_id: Digest,
) -> Result<std::collections::BTreeMap<usize, std::ops::Range<usize>>, String> {
    let native_lock = linked::native_lock_binding(image)?;
    let verify = |mut compiled: CompiledImage| {
        if let Some(lock) = native_lock {
            if !host_assumptions(&compiled.code)?
                .into_iter()
                .any(native_evidence::managed_import)
            {
                return Err("unexpected native lock identity on an ordinary image".into());
            }
            native_evidence::append(&mut compiled.evidence, lock);
        }
        linked::verify(image, &compiled.code, &compiled.evidence)?;
        Ok(compiled)
    };
    let debug =
        compile_image(program, lock_id, source_id, true, Target::DarwinArm64).and_then(&verify);
    let compiled = match debug {
        Ok(compiled) => compiled,
        Err(_) => compile_image(program, lock_id, source_id, false, Target::DarwinArm64)
            .and_then(verify)?,
    };
    Ok(compiled
        .starts
        .windows(2)
        .enumerate()
        .map(|(id, pair)| (id, pair[0]..pair[1]))
        .collect())
}

pub fn link_assembly(assembly: &str, destination: &Path) -> Result<Executable, String> {
    let code = asm::assemble(assembly)?;
    let assumptions = host_assumptions(&code)?;
    let mut evidence = if assumptions.is_empty() {
        b"TRUSSA\0\x01"
    } else {
        b"TRUSSA\0\x02"
    }
    .to_vec();
    evidence.extend_from_slice(sha256(assembly.as_bytes()).as_bytes());
    evidence.extend_from_slice(sha256(&code.text).as_bytes());
    append_host_assumptions(&mut evidence, &assumptions);
    write_image(&code, &evidence, &[], destination)
}

fn host_assumptions(code: &asm::ObjectCode) -> Result<BTreeSet<Import>, String> {
    code.external_calls
        .iter()
        .map(|call| {
            Import::from_symbol(&call.symbol)
                .ok_or_else(|| format!("unsupported host import {}", call.symbol))
        })
        .collect()
}

fn append_host_assumptions(evidence: &mut Vec<u8>, assumptions: &BTreeSet<Import>) {
    if assumptions.is_empty() {
        return;
    }
    evidence.extend_from_slice(&(assumptions.len() as u32).to_le_bytes());
    for import in assumptions {
        let name = import.symbol_assumption();
        evidence.extend_from_slice(&(name.len() as u32).to_le_bytes());
        evidence.extend_from_slice(name.as_bytes());
    }
}

fn write_image(
    code: &asm::ObjectCode,
    evidence: &[u8],
    symbols: &[macho_exec::LocalSymbol],
    destination: &Path,
) -> Result<Executable, String> {
    let image = checked_macho_image(code, evidence, symbols, None)?;
    stage_executable(&image, destination)
}

fn checked_macho_image(
    code: &asm::ObjectCode,
    evidence: &[u8],
    symbols: &[macho_exec::LocalSymbol],
    approval: Option<&native_dependencies::Approval>,
) -> Result<Vec<u8>, String> {
    if !cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        return Err("native linking requires an arm64 macOS host".into());
    }
    let mut has_managed_imports = false;
    for import in code
        .external_calls
        .iter()
        .filter_map(|call| Import::from_symbol(&call.symbol))
    {
        if !native_evidence::managed_import(import) {
            continue;
        }
        if approval.is_none() {
            return Err("Rustls native import requires truss build-native".into());
        }
        has_managed_imports = true;
    }
    if approval.is_some() && !has_managed_imports {
        return Err("native build has no Rustls native imports".into());
    }
    let image = macho_exec::link_with_symbols(code, evidence, symbols)?;
    linked::verify(&image, code, evidence)
        .map_err(|error| format!("native link verification failed: {error}"))?;
    if let Some(approval) = approval {
        native_dependencies::check_build_image(approval, &image, Target::DarwinArm64)?;
    }
    Ok(image)
}

pub(crate) fn install_image(image: &[u8], destination: &Path) -> Result<(), String> {
    stage_executable(image, destination)?.install(destination)
}

fn stage_executable(image: &[u8], destination: &Path) -> Result<Executable, String> {
    let stage = Stage::near(destination)?;
    let executable = stage.0.join("program");
    write_executable(&executable, image).map_err(|error| io_error(&executable, error))?;
    Ok(Executable {
        stage,
        path: executable,
    })
}

fn write_executable(path: &Path, image: &[u8]) -> io::Result<()> {
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o755);
    }
    options.open(path)?.write_all(image)
}

pub struct Executable {
    stage: Stage,
    pub path: PathBuf,
}

impl Executable {
    pub fn install(self, destination: &Path) -> Result<(), String> {
        self.stage.install(&self.path, destination)
    }
}

pub fn atomic_write(destination: &Path, data: &[u8]) -> Result<(), String> {
    let stage = Stage::near(destination)?;
    let staged_file = stage.0.join("data");
    let mut file = fs::File::create(&staged_file).map_err(|error| io_error(&staged_file, error))?;
    file.write_all(data)
        .map_err(|error| io_error(&staged_file, error))?;
    stage.install(&staged_file, destination)
}

pub(crate) struct Stage(PathBuf);

impl Stage {
    pub(crate) fn path(&self) -> &Path {
        &self.0
    }

    pub(crate) fn near(destination: &Path) -> Result<Self, String> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let parent = destination.parent().ok_or("expected an output file")?;
        fs::create_dir_all(parent).map_err(|error| io_error(parent, error))?;
        let mut directory = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            directory.mode(0o700);
        }
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = parent.join(format!(".truss-{}-{id}", process::id()));
            match directory.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                Err(error) => return Err(io_error(&path, error)),
            }
        }
    }

    fn install(&self, staged: &Path, destination: &Path) -> Result<(), String> {
        fs::rename(staged, destination).map_err(|error| io_error(destination, error))
    }
}

impl Drop for Stage {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn io_error(path: &Path, error: io::Error) -> String {
    format!("{}: {error}", path.display())
}
