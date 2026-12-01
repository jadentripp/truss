// Copyright Bret Taylor

//! Check an explicitly pinned native bundle without loading its dylibs.
//! The caller owns the stability of the bundle between verification and use.

use std::{
    ffi::OsStr,
    path::{Path, PathBuf},
};

use truss::digest::Digest;

use crate::{package::Coordinate, target::Target};

pub(crate) const ENGINE_FILE: &str = "libtruss-tls-engine.dylib";

/// The native lock of a macOS bundle. Each target but the default names its
/// lock, as its package lock does.
pub(crate) const fn native_lock_name(target: Target) -> &'static str {
    match target {
        Target::DarwinAmd64 => "package.x86_64-apple-darwin.native.lock",
        _ => "package.native.lock",
    }
}

// SHA-256 of the bound contract manifest and source IDs followed by the
// provider manifest and source IDs, in the order used for provider definitions.
const RUSTLS_ENGINE_PROVIDER_DEFINITION: Digest = Digest::from_bytes([
    0xa0, 0x18, 0x7e, 0xa5, 0x33, 0xce, 0x54, 0x94, 0x5d, 0xbb, 0x76, 0x29, 0x9e, 0x68, 0xe8, 0xef,
    0xf4, 0x90, 0xdf, 0x3c, 0x9e, 0xa6, 0x85, 0xbc, 0x56, 0x9f, 0xe3, 0xd3, 0x7d, 0xe9, 0x91, 0xe4,
]);

pub(crate) fn approved_rustls_engine(
    contract: &Coordinate,
    provider: &Coordinate,
    definition: Digest,
) -> bool {
    contract.0 == "truss/network/tls-stream/engine/backend"
        && contract.1 == "1.0.0"
        && provider.0 == "truss/network/tls-stream/engine/backend/rustls"
        && matches!(provider.1.as_str(), "" | "1.0.0")
        && definition == RUSTLS_ENGINE_PROVIDER_DEFINITION
}

#[derive(PartialEq, Eq)]
pub(crate) struct Approval {
    native_lock: Digest,
    package_lock: Digest,
}

impl Approval {
    pub(crate) fn lock_identity(&self) -> Digest {
        self.native_lock
    }

    pub(crate) fn report_locks(&self) {
        println!("native-lock-sha256 {}", self.native_lock);
        println!("package-lock-sha256 {}", self.package_lock);
    }

    pub(crate) fn report(&self, image: Digest) {
        self.report_locks();
        println!("image-sha256 {image}");
    }
}

pub(crate) fn build_destination(directory: &Path, name: &OsStr) -> Result<PathBuf, String> {
    if directory.as_os_str().is_empty() {
        return Err("expected a native bundle directory".into());
    }
    let bytes = name.as_encoded_bytes();
    if bytes.is_empty()
        || bytes.len() > 255
        || matches!(bytes, b"." | b"..")
        || !bytes
            .iter()
            .all(|byte| byte.is_ascii_alphanumeric() || b"._-".contains(byte))
    {
        return Err("invalid native output file name".into());
    }
    if [Target::DarwinArm64, Target::DarwinAmd64]
        .into_iter()
        .flat_map(|target| [native_lock_name(target), target.lock_name(false)])
        .chain([ENGINE_FILE])
        .any(|reserved| bytes.eq_ignore_ascii_case(reserved.as_bytes()))
    {
        return Err("native output would replace a reserved bundle file".into());
    }
    Ok(directory.join(name))
}

#[cfg(target_os = "macos")]
mod darwin {
    use std::{
        ffi::{CString, OsStr, OsString, c_char, c_int},
        fs::{File, OpenOptions},
        io::Read,
        os::{
            fd::{AsRawFd, FromRawFd, OwnedFd},
            unix::{ffi::OsStrExt, fs::OpenOptionsExt},
        },
        path::Path,
        process::ExitCode,
    };

    use truss::digest::{Digest, sha256};

    use super::{Approval, ENGINE_FILE, native_lock_name};
    use crate::{linked, native_evidence, package::Inputs, target::Target};

    pub(crate) const MAX_ARTIFACT: usize = 8 * 1024 * 1024;
    pub(crate) const MAX_NATIVE_LOCK: usize = 512;

    const O_NONBLOCK: c_int = 0x4;
    const O_NOFOLLOW: c_int = 0x100;
    const O_DIRECTORY: c_int = 0x100000;
    const O_CLOEXEC: c_int = 0x1000000;

    unsafe extern "C" {
        fn openat(directory: c_int, path: *const c_char, flags: c_int, ...) -> c_int;
    }

    pub(crate) struct Directory(File);

    impl AsRawFd for Directory {
        fn as_raw_fd(&self) -> c_int {
            self.0.as_raw_fd()
        }
    }

    impl Directory {
        pub(crate) fn open(path: &Path) -> Option<Self> {
            let file = OpenOptions::new()
                .read(true)
                .custom_flags(O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC)
                .open(path)
                .ok()?;
            Some(Self(file))
        }

        pub(crate) fn read(&self, name: &CString, limit: usize) -> Option<Vec<u8>> {
            // The directory remains live for the call, the name is a direct
            // entry, and these flags never create a file or require a mode.
            let descriptor = unsafe {
                openat(
                    self.0.as_raw_fd(),
                    name.as_ptr(),
                    O_NONBLOCK | O_NOFOLLOW | O_CLOEXEC,
                )
            };
            if descriptor < 0 {
                return None;
            }
            // A successful openat returns a new descriptor owned by this call.
            let file = File::from(unsafe { OwnedFd::from_raw_fd(descriptor) });
            if !file.metadata().ok()?.is_file() {
                return None;
            }
            let mut output = Vec::new();
            file.take((limit + 1) as u64)
                .read_to_end(&mut output)
                .ok()?;
            (!output.is_empty() && output.len() <= limit).then_some(output)
        }
    }

    pub(crate) fn direct_name(name: &OsStr) -> Option<CString> {
        let bytes = name.as_bytes();
        if bytes.is_empty()
            || bytes.len() > 255
            || matches!(bytes, b"." | b"..")
            || bytes.contains(&b'/')
        {
            return None;
        }
        CString::new(bytes).ok()
    }

    fn read_pin<'a>(line: &'a str, marker: &str) -> Option<&'a str> {
        let digest = line.strip_prefix(marker)?;
        (digest.len() == 64
            && digest
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)))
        .then_some(digest)
    }

    fn read_pins(bytes: &[u8], target: Target) -> Option<(&str, &str)> {
        let text = std::str::from_utf8(bytes).ok()?;
        let mut lines = text.strip_suffix('\n')?.split('\n');
        if lines.next()? != "truss-native-tls-engine-lock-v1"
            || lines.next()?.strip_prefix("target ")? != target.name()
            || lines.next()? != "backend rustls"
        {
            return None;
        }
        let package = read_pin(lines.next()?, "package-lock ")?;
        let engine = read_pin(lines.next()?, "libtruss-tls-engine.dylib ")?;
        lines.next().is_none().then_some((package, engine))
    }

    const SYSTEM: u16 = 1;
    const IDENTITY: u16 = 8;
    const LOADER: u16 = 16;
    const ENTRY: u16 = 32;
    const SIGNATURE: u16 = 64;
    const PLATFORM: u16 = 128;
    const ENGINE: u16 = 512;
    const SECURITY: u16 = 1024;
    const CORE_FOUNDATION: u16 = 2048;

    const ENGINE_NAME: &[u8] = b"@loader_path/libtruss-tls-engine.dylib\0";
    const SECURITY_NAME: &[u8] =
        b"/System/Library/Frameworks/Security.framework/Versions/A/Security\0";
    const CORE_FOUNDATION_NAME: &[u8] =
        b"/System/Library/Frameworks/CoreFoundation.framework/Versions/A/CoreFoundation\0";

    const MH_MAGIC_64: u32 = 0xfeed_facf;
    const CPU_TYPE_ARM64: u32 = 0x0100_000c;
    const CPU_TYPE_X86_64: u32 = 0x0100_0007;
    const CPU_SUBTYPE_X86_64_ALL: u32 = 3;
    const MH_EXECUTE: u32 = 2;
    const MH_DYLIB: u32 = 6;
    const MH_TWOLEVEL: u32 = 0x80;
    const MH_FORCE_FLAT: u32 = 0x100;
    const LC_LOAD_DYLIB: u32 = 0xc;
    const LC_ID_DYLIB: u32 = 0xd;
    const LC_LOAD_DYLINKER: u32 = 0xe;
    const LC_CODE_SIGNATURE: u32 = 0x1d;
    const LC_BUILD_VERSION: u32 = 0x32;
    const LC_MAIN: u32 = 0x8000_0028;
    const PLATFORM_MACOS: u32 = 1;

    #[derive(Clone, Copy)]
    enum Role {
        EngineExecutable,
        Engine,
    }

    impl Role {
        fn executable(self) -> bool {
            matches!(self, Self::EngineExecutable)
        }

        fn identity(self) -> Option<&'static [u8]> {
            match self {
                Self::Engine => Some(ENGINE_NAME),
                Self::EngineExecutable => None,
            }
        }

        fn admits(self, found: u16) -> bool {
            let common = SYSTEM | SIGNATURE | PLATFORM;
            match self {
                Self::Engine => found == (common | IDENTITY | SECURITY | CORE_FOUNDATION),
                Self::EngineExecutable => found == (common | LOADER | ENTRY | ENGINE),
            }
        }
    }

    fn word(bytes: &[u8], at: usize) -> Option<u32> {
        Some(u32::from_le_bytes(*bytes.get(at..)?.first_chunk()?))
    }

    fn name(command: &[u8], offset: usize, expected: &[u8]) -> bool {
        word(command, 8) == Some(offset as u32)
            && command
                .get(offset..)
                .is_some_and(|tail| tail.starts_with(expected))
    }

    fn dependency(command: &[u8]) -> Option<u16> {
        for (label, flag) in [
            (b"/usr/lib/libSystem.B.dylib\0".as_slice(), SYSTEM),
            (ENGINE_NAME, ENGINE),
            (SECURITY_NAME, SECURITY),
            (CORE_FOUNDATION_NAME, CORE_FOUNDATION),
        ] {
            if name(command, 24, label) {
                return Some(flag);
            }
        }
        None
    }

    fn command_flag(kind: u32, command: &[u8], role: Role) -> Option<u16> {
        match kind {
            LC_LOAD_DYLIB => dependency(command),
            LC_ID_DYLIB if name(command, 24, role.identity()?) => Some(IDENTITY),
            LC_LOAD_DYLINKER if role.executable() && name(command, 12, b"/usr/lib/dyld\0") => {
                Some(LOADER)
            }
            LC_MAIN if role.executable() && command.len() == 24 => Some(ENTRY),
            LC_CODE_SIGNATURE if command.len() == 16 => Some(SIGNATURE),
            LC_BUILD_VERSION if command.len() >= 24 && word(command, 8) == Some(PLATFORM_MACOS) => {
                Some(PLATFORM)
            }
            // Thin macOS segment and link-edit metadata. Loader commands
            // outside this profile, including runpaths, are rejected.
            0x19 | 0x2 | 0xb | 0x1b | 0x26 | 0x29 | 0x2a | 0x8000_0033 | 0x8000_0034 => Some(0),
            _ => None,
        }
    }

    fn loader_graph(bytes: &[u8], role: Role, target: Target) -> Option<u16> {
        let (cpu, subtype) = match target {
            Target::DarwinAmd64 => (CPU_TYPE_X86_64, CPU_SUBTYPE_X86_64_ALL),
            _ => (CPU_TYPE_ARM64, 0),
        };
        const HEADER: usize = 32;
        let expected = if role.executable() {
            MH_EXECUTE
        } else {
            MH_DYLIB
        };
        if word(bytes, 0)? != MH_MAGIC_64
            || word(bytes, 4)? != cpu
            || word(bytes, 8)? != subtype
            || word(bytes, 12)? != expected
            || word(bytes, 24)? & (MH_TWOLEVEL | MH_FORCE_FLAT) != MH_TWOLEVEL
            || word(bytes, 28)? != 0
        {
            return None;
        }
        let count = word(bytes, 16)?;
        let size = word(bytes, 20)? as usize;
        if count == 0 || count > 64 {
            return None;
        }
        let mut remaining = bytes.get(HEADER..)?.get(..size)?;
        let mut found = 0_u16;
        for _ in 0..count {
            let kind = word(remaining, 0)?;
            let length = word(remaining, 4)? as usize;
            if length < 8 || length % 8 != 0 {
                return None;
            }
            let (command, tail) = remaining.split_at_checked(length)?;
            let flag = command_flag(kind, command, role)?;
            if found & flag != 0 {
                return None;
            }
            found |= flag;
            remaining = tail;
        }
        remaining.is_empty().then_some(found)
    }

    fn read_file(
        directory: &Directory,
        filename: &str,
        limit: usize,
        label: &str,
    ) -> Result<Vec<u8>, String> {
        let name = CString::new(filename).expect("fixed bundle leaf");
        directory
            .read(&name, limit)
            .ok_or_else(|| format!("{label} missing or unreadable"))
    }

    fn check_dylib(
        directory: &Directory,
        filename: &str,
        label: &str,
        pin: &str,
        role: Role,
        target: Target,
    ) -> Result<(), String> {
        let bytes = read_file(directory, filename, MAX_ARTIFACT, label)?;
        if sha256(&bytes).to_string() != pin {
            return Err(format!("{label} digest differs"));
        }
        if !loader_graph(&bytes, role, target).is_some_and(|graph| role.admits(graph)) {
            return Err(format!("{label} loader closure differs"));
        }
        Ok(())
    }

    struct CheckedBundle {
        directory: Directory,
        approval: Approval,
    }

    fn check_bundle(
        root: &Path,
        selected_lock: Option<Digest>,
        target: Target,
    ) -> Result<CheckedBundle, String> {
        let directory = Directory::open(root).ok_or("bundle directory unreadable")?;
        let native = read_file(
            &directory,
            native_lock_name(target),
            MAX_NATIVE_LOCK,
            "native dependency lock",
        )?;
        let (package_pin, engine_pin) =
            read_pins(&native, target).ok_or("native dependency lock malformed or unsupported")?;
        let package = read_file(
            &directory,
            target.lock_name(false),
            MAX_ARTIFACT,
            "ordinary package lock",
        )?;
        let package_digest = sha256(&package);
        if package_digest.to_string() != package_pin {
            return Err("ordinary package lock digest differs".into());
        }
        if selected_lock.is_some_and(|selected| selected != package_digest) {
            return Err("bundle package lock differs from the selected build lock".into());
        }
        check_dylib(
            &directory,
            ENGINE_FILE,
            "Rustls TLS engine",
            engine_pin,
            Role::Engine,
            target,
        )?;
        Ok(CheckedBundle {
            directory,
            approval: Approval {
                native_lock: sha256(&native),
                package_lock: package_digest,
            },
        })
    }

    pub(crate) fn approve_build(
        directory: &Path,
        lock: Digest,
        target: Target,
    ) -> Result<Approval, String> {
        Ok(check_bundle(directory, Some(lock), target)?.approval)
    }

    pub(crate) fn check_build_image(
        approval: &Approval,
        image: &[u8],
        target: Target,
    ) -> Result<(), String> {
        let role = Role::EngineExecutable;
        if image.len() > MAX_ARTIFACT
            || !loader_graph(image, role, target).is_some_and(|graph| role.admits(graph))
        {
            return Err("stock native build image loader closure differs".into());
        }
        check_native_binding(image, approval, true, target)?;
        Ok(())
    }

    fn check_native_binding(
        image: &[u8],
        approval: &Approval,
        require: bool,
        target: Target,
    ) -> Result<Option<Digest>, String> {
        if target == Target::DarwinAmd64 {
            let bound = crate::macho_amd64::Bound::read(image)?;
            let Some(digest) = bound.native_lock else {
                return if require {
                    Err("executable has no embedded native lock identity".into())
                } else {
                    Ok(None)
                };
            };
            if digest != approval.lock_identity() {
                return Err(
                    "executable native lock identity differs from the staged native lock".into(),
                );
            }
            if !bound.managed_import {
                return Err(
                    "embedded native lock identity requires a managed native import".into(),
                );
            }
            return Ok(Some(digest));
        }
        let embedded = linked::native_lock_binding(image)?;
        let Some(digest) = embedded else {
            return if require {
                Err("executable has no embedded native lock identity".into())
            } else {
                Ok(None)
            };
        };
        if digest != approval.lock_identity() {
            return Err(
                "executable native lock identity differs from the staged native lock".into(),
            );
        }
        let linked = linked::scoped_image(image)?;
        if !linked
            .external_calls
            .values()
            .copied()
            .any(native_evidence::managed_import)
        {
            return Err("embedded native lock identity requires a managed native import".into());
        }
        Ok(Some(digest))
    }

    pub(crate) fn read_candidate(stage: &Path, target: Target) -> Result<Vec<u8>, String> {
        let directory = Directory::open(stage).ok_or("native candidate directory unreadable")?;
        let mut image = read_file(
            &directory,
            "candidate",
            MAX_ARTIFACT,
            "self-hosted native candidate",
        )?;
        const TAG: &[u8; 8] = b"TRUSSC2N";
        let header_bytes: &[u8; 8] = match target {
            Target::DarwinAmd64 => b"\xcf\xfa\xed\xfe\x07\x00\x00\x01",
            _ => b"\xcf\xfa\xed\xfe\x0c\x00\x00\x01",
        };
        let header = image
            .get_mut(..TAG.len())
            .ok_or("self-hosted native candidate has an invalid header")?;
        if header != TAG {
            return Err("self-hosted native candidate has an invalid header".into());
        }
        header.copy_from_slice(header_bytes);
        Ok(image)
    }

    pub(crate) fn execute(args: &[OsString]) -> Result<ExitCode, String> {
        let usage = "usage: truss verify-native [--target TARGET] [--bound] [--package PACKAGE] BUNDLE_DIRECTORY [IMAGE_NAME]";
        let (mut package, mut bound, mut args) = (None, false, args);
        let mut target = Target::installed();
        if let [flag, name, tail @ ..] = args
            && flag == "--target"
        {
            target = Target::parse(name)
                .filter(|target| matches!(target, Target::DarwinArm64 | Target::DarwinAmd64))
                .ok_or("verify-native requires a macOS target")?;
            args = tail;
        }
        loop {
            match args {
                [flag, tail @ ..] if flag == "--bound" && !bound => {
                    bound = true;
                    args = tail;
                }
                [flag, path, tail @ ..] if flag == "--package" && package.is_none() => {
                    package = Some(Path::new(path));
                    args = tail;
                }
                [flag, ..] if flag == "--bound" || flag == "--package" => return Err(usage.into()),
                _ => break,
            }
        }
        let (directory, image) = match args {
            [directory] if !bound => (directory, None),
            [directory, image] => (
                directory,
                Some(direct_name(image).ok_or("invalid executable file name")?),
            ),
            _ => return Err(usage.into()),
        };
        let selected_lock = if let Some(package) = package {
            let inputs = Inputs::resolve_with_overrides(package, &[], target)?;
            inputs.check_saved_workspace_lock()?;
            Some(sha256(inputs.lock.as_bytes()))
        } else {
            None
        };
        let bundle = check_bundle(Path::new(directory), selected_lock, target)?;
        let embedded = if let Some(image) = image {
            let bytes = bundle
                .directory
                .read(&image, MAX_ARTIFACT)
                .ok_or("executable missing or unreadable")?;
            let role = Role::EngineExecutable;
            if !loader_graph(&bytes, role, target).is_some_and(|graph| role.admits(graph)) {
                return Err("executable loader closure differs".into());
            }
            check_native_binding(&bytes, &bundle.approval, bound, target)?
        } else {
            None
        };

        println!("verified rustls native dependency closure");
        bundle.approval.report_locks();
        if let Some(embedded) = embedded {
            println!("image-native-lock-sha256 {embedded}");
        }
        Ok(ExitCode::SUCCESS)
    }
}

#[cfg(target_os = "macos")]
pub(crate) use darwin::{
    Directory, MAX_ARTIFACT, MAX_NATIVE_LOCK, approve_build, check_build_image, direct_name,
    execute, read_candidate,
};

#[cfg(not(target_os = "macos"))]
pub(crate) fn execute(_: &[std::ffi::OsString]) -> Result<std::process::ExitCode, String> {
    Err("native dependency verification requires macOS".into())
}

#[cfg(not(target_os = "macos"))]
pub(crate) fn approve_build(_: &Path, _: Digest, _: Target) -> Result<Approval, String> {
    Err("native dependency build approval requires macOS".into())
}

#[cfg(not(target_os = "macos"))]
pub(crate) fn check_build_image(_: &Approval, _: &[u8], _: Target) -> Result<(), String> {
    Err("native dependency build approval requires macOS".into())
}

#[cfg(not(target_os = "macos"))]
pub(crate) fn read_candidate(_: &Path, _: Target) -> Result<Vec<u8>, String> {
    Err("native dependency build approval requires macOS".into())
}
