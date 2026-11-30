// Copyright Bret Taylor

//! Admission of target-specific Linux SQLite dependency closures.

use std::{fs, io::Read, path::Path};

use truss::digest::{Digest, sha256};

use crate::{
    linux_elf_dependencies::{AMD64, ARM64, check_image},
    target::Target,
};

pub(crate) const LOCK: &str = "package.linux-native.lock";
pub(crate) const AMD64_LOCK: &str = "package.x86_64-unknown-linux-gnu.native.lock";
pub(crate) const FILES: [&str; 4] = ["libsqlite3.so.0", "libm.so.6", "libc.so.6", ARM64.loader];
pub(crate) const AMD64_FILES: [&str; 4] =
    ["libsqlite3.so.0", "libm.so.6", "libc.so.6", AMD64.loader];
const ARM64_DEPENDENCIES: [&[&[u8]]; 4] = [
    &[b"libm.so.6", b"libc.so.6", ARM64.loader.as_bytes()],
    &[b"libc.so.6", ARM64.loader.as_bytes()],
    &[ARM64.loader.as_bytes()],
    &[],
];
const AMD64_DEPENDENCIES: [&[&[u8]]; 4] = [
    &[b"libm.so.6", b"libc.so.6"],
    &[b"libc.so.6", AMD64.loader.as_bytes()],
    &[AMD64.loader.as_bytes()],
    &[],
];
// Extracted from the pinned Debian Bookworm AMD64 image used for qualification.
const AMD64_DIGESTS: [&str; 4] = [
    "2e6eef9a727f081f0d453b4e5e6cbd8b9ef8b6f86cbf7681cbad444d3b0b55c8",
    "7f2ca87f652f56b094462474b076749e90e689d0ecb9cb63c7679820b271b4e7",
    "6b4a45352fd0c540a9c7c718f35ce8c8e46a4e482f9d3885a910c32d1a0e1421",
    "02bcda52c1a5dfc236f94d9e5255b4a0e26347d8a372a5223b650e31f291ce3c",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Profile {
    Version,
    Lifecycle,
    Query,
    Shared,
    Tool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Approval {
    pub(crate) profile: Profile,
    pub(crate) lock: Digest,
    pub(crate) package: Digest,
    pub(crate) sqlite: Digest,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct TargetApproval {
    pub(crate) target: Target,
    pub(crate) evidence: Approval,
}

pub(crate) fn approve_for_target(
    root: &Path,
    package: Digest,
    profile: Profile,
    target: Target,
) -> Result<TargetApproval, String> {
    let (lock_name, files, dependencies, pinned, architecture) = match target {
        Target::LinuxArm64 => (LOCK, FILES, ARM64_DEPENDENCIES, None, "ARM64"),
        Target::LinuxAmd64 => (
            AMD64_LOCK,
            AMD64_FILES,
            AMD64_DEPENDENCIES,
            Some(AMD64_DIGESTS),
            "AMD64",
        ),
        Target::DarwinArm64 | Target::DarwinAmd64 => {
            return Err("expected a Linux SQLite target".into());
        }
    };
    let metadata = root
        .symlink_metadata()
        .map_err(|error| format!("{}: {error}", root.display()))?;
    if !metadata.is_dir() {
        return Err("expected a regular SQLite bundle directory".into());
    }
    let lock = read_local(root, lock_name, 2048)?;
    let text = std::str::from_utf8(&lock).map_err(|_| "invalid SQLite native lock encoding")?;
    let mut lines = text.lines();
    let format = match profile {
        Profile::Version => "truss-linux-sqlite-probe-lock-v1",
        Profile::Lifecycle => "truss-linux-sqlite-lifecycle-lock-v1",
        Profile::Query => "truss-linux-sqlite-query-lock-v1",
        Profile::Shared => "truss-linux-sqlite-shared-lock-v1",
        Profile::Tool => "truss-linux-sqlite-tool-lock-v1",
    };
    if lines.next() != Some(format)
        || lines.next() != Some(&format!("target {}", target.name()))
        || lines.next() != Some(&format!("package-lock {package}"))
    {
        return Err("SQLite native lock does not bind the checked Linux package lock".into());
    }
    let mut sqlite = sha256(&[]);
    for (index, name) in files.into_iter().enumerate() {
        let bytes = read_local(root, name, 8 * 1024 * 1024)?;
        let digest = sha256(&bytes);
        if lines.next() != Some(&format!("artifact {name} {digest}")) {
            return Err(format!("SQLite native lock digest mismatch for {name}"));
        }
        if pinned.is_some_and(|expected| digest.to_string() != expected[index]) {
            return Err(format!(
                "unapproved AMD64 SQLite bundle identity for {name}"
            ));
        }
        check_image(target, &bytes, name.as_bytes(), dependencies[index]).ok_or_else(|| {
            format!("unexpected {architecture} ELF identity or dependency set in {name}")
        })?;
        if index == 0 {
            sqlite = digest;
        }
    }
    if lines.next().is_some() {
        return Err("unexpected SQLite native lock record".into());
    }
    Ok(TargetApproval {
        target,
        evidence: Approval {
            profile,
            lock: sha256(&lock),
            package,
            sqlite,
        },
    })
}

pub(crate) fn read_local(root: &Path, name: &str, maximum: usize) -> Result<Vec<u8>, String> {
    let path = root.join(name);
    let fail = |error| format!("{}: {error}", path.display());
    let before = path.symlink_metadata().map_err(fail)?;
    if !before.is_file() || before.len() > maximum as u64 {
        return Err(format!("expected a bounded regular bundle file {name}"));
    }
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(target_os = "macos")]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(0x4 | 0x100); // O_NONBLOCK | O_NOFOLLOW.
    }
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(0x800 | 0x20000); // O_NONBLOCK | O_NOFOLLOW.
    }
    let file = options.open(&path).map_err(fail)?;
    let opened = file.metadata().map_err(fail)?;
    if !opened.is_file() || opened.len() > maximum as u64 {
        return Err(format!("expected a bounded regular bundle file {name}"));
    }
    let mut bytes = Vec::new();
    file.take(maximum as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(fail)?;
    let after = path.symlink_metadata().map_err(fail)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let key = |metadata: &fs::Metadata| {
            (
                metadata.dev(),
                metadata.ino(),
                metadata.len(),
                metadata.mtime(),
                metadata.mtime_nsec(),
            )
        };
        if key(&before) != key(&opened) || key(&opened) != key(&after) {
            return Err(format!(
                "SQLite bundle file changed during approval: {name}"
            ));
        }
    }
    if !after.is_file() || bytes.len() > maximum || bytes.len() as u64 != opened.len() {
        return Err(format!("expected a bounded regular bundle file {name}"));
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn amd64_bundle_rejects_wrong_target_and_locally_repinned_backend() {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root =
            std::env::temp_dir().join(format!("truss-sqlite-abi-{}-{nonce}", std::process::id()));
        fs::create_dir(&root).unwrap();
        let lock = root.join(AMD64_LOCK);
        let package = sha256(b"amd64 package lock");
        let failure = || {
            approve_for_target(&root, package, Profile::Version, Target::LinuxAmd64)
                .err()
                .unwrap()
        };
        fs::write(
            &lock,
            format!(
                "truss-linux-sqlite-probe-lock-v1\ntarget {}\npackage-lock {package}\n",
                Target::LinuxArm64.name()
            ),
        )
        .unwrap();
        assert_eq!(
            failure(),
            "SQLite native lock does not bind the checked Linux package lock"
        );

        let other_package = sha256(b"a different AMD64 package lock");
        fs::write(
            &lock,
            format!(
                "truss-linux-sqlite-probe-lock-v1\ntarget {}\npackage-lock {other_package}\n",
                Target::LinuxAmd64.name()
            ),
        )
        .unwrap();
        assert_eq!(
            failure(),
            "SQLite native lock does not bind the checked Linux package lock"
        );

        let repinned = b"an altered local SQLite backend";
        fs::write(root.join(AMD64_FILES[0]), repinned).unwrap();
        fs::write(&lock, format!("truss-linux-sqlite-probe-lock-v1\ntarget {}\npackage-lock {package}\nartifact {} {}\n", Target::LinuxAmd64.name(), AMD64_FILES[0], sha256(repinned))).unwrap();
        assert_eq!(
            failure(),
            "unapproved AMD64 SQLite bundle identity for libsqlite3.so.0"
        );
        fs::remove_dir_all(root).unwrap();
    }
}
