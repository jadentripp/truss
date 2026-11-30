// Copyright Bret Taylor

//! Exact target-specific Linux TLS backend closures.

use std::path::Path;
use truss::digest::{Digest, sha256};

use crate::{
    linux_elf_dependencies::{AMD64, ARM64, check_image},
    linux_sqlite_bundle::read_local,
    target::Target,
};

pub(crate) use crate::linux_sqlite_bundle::AMD64_LOCK;
pub(crate) const LOCK: &str = "package.linux-native.lock";
pub(crate) const ENGINE_FILE: &str = "libtruss_tls_engine.so.1";
pub(crate) const GCC_RUNTIME: &str = "libgcc_s.so.1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Approval {
    pub(crate) lock: Digest,
    pub(crate) package: Digest,
    pub(crate) engine: Digest,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct TargetApproval {
    pub(crate) target: Target,
    pub(crate) evidence: Approval,
}

// The native lock pins the Rustls engine and its runtime support libraries.
pub(crate) fn approve_engine_for_target(
    root: &Path,
    package: Digest,
    target: Target,
) -> Result<TargetApproval, String> {
    let (lock_name, loader) = match target {
        Target::LinuxArm64 => (LOCK, ARM64.loader),
        Target::LinuxAmd64 => (AMD64_LOCK, AMD64.loader),
        Target::DarwinArm64 | Target::DarwinAmd64 => {
            return Err("expected a Linux TLS engine target".into());
        }
    };
    let meta = root
        .symlink_metadata()
        .map_err(|error| format!("{}: {error}", root.display()))?;
    if !meta.is_dir() {
        return Err("expected a regular Linux TLS engine bundle directory".into());
    }
    let lock = read_local(root, lock_name, 2048)?;
    let mut lines = std::str::from_utf8(&lock)
        .ok()
        .and_then(|text| text.strip_suffix('\n'))
        .ok_or("invalid Linux TLS engine lock encoding")?
        .split('\n');
    if lines.next() != Some("truss-linux-rustls-engine-lock-v1")
        || lines.next() != Some(&format!("target {}", target.name()))
        || lines.next() != Some(&format!("package-lock {package}"))
    {
        return Err("Linux TLS engine native lock does not bind the checked package lock".into());
    }
    let loader_name = loader.as_bytes();
    let engine_needed: &[&[u8]] = if target == Target::LinuxAmd64 {
        &[b"libc.so.6", loader_name, GCC_RUNTIME.as_bytes()]
    } else {
        &[b"libc.so.6", GCC_RUNTIME.as_bytes()]
    };
    let dependencies: &[(&str, &[&[u8]])] = &[
        (ENGINE_FILE, engine_needed),
        (GCC_RUNTIME, &[b"libc.so.6"]),
        ("libc.so.6", &[loader_name]),
        (loader, &[]),
    ];
    let mut engine = None;
    for &(name, needed) in dependencies {
        let bytes = read_local(root, name, 8 * 1024 * 1024)?;
        let digest = sha256(&bytes);
        if lines.next() != Some(&format!("artifact {name} {digest}")) {
            return Err(format!(
                "Linux TLS engine bundle digest mismatch for {name}"
            ));
        }
        check_image(target, &bytes, name.as_bytes(), needed).ok_or_else(|| {
            format!(
                "unexpected {} TLS engine ELF identity or dependency set in {name}",
                target.name()
            )
        })?;
        if name == ENGINE_FILE {
            engine = Some(digest);
        }
    }
    if lines.next().is_some() {
        return Err("unexpected Linux TLS engine native lock record".into());
    }
    Ok(TargetApproval {
        target,
        evidence: Approval {
            lock: sha256(&lock),
            package,
            engine: engine.expect("the closure always includes the TLS engine"),
        },
    })
}
