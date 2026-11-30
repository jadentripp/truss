// Copyright Bret Taylor

use std::{fs, io, path::Path};

use truss::digest::{Digest, sha256};

use super::{ACQUISITION_LOCK, LOCK, MANIFEST, Target, atomic_write};

const JOURNAL: &str = ".truss-package-transaction";
const HEADER: &[u8] = b"truss-package-transaction-v1\0";
const FILES: [&str; 9] = [
    ACQUISITION_LOCK,
    LOCK,
    MANIFEST,
    Target::LinuxArm64.sources_lock_name(),
    Target::LinuxArm64.lock_name(false),
    Target::LinuxAmd64.sources_lock_name(),
    Target::LinuxAmd64.lock_name(false),
    Target::DarwinAmd64.sources_lock_name(),
    Target::DarwinAmd64.lock_name(false),
];

struct Change {
    file: usize,
    before: Option<Vec<u8>>,
    after: Digest,
}

// The caller holds the package directory lock. The journal is installed before
// the first edit and removed only after every edit has been installed.
pub(super) fn publish(
    root: &Path,
    target: Target,
    changes: [Option<&str>; 3],
) -> Result<(), String> {
    recover(root)?;
    let mut pending = Vec::new();
    let files = match target {
        Target::DarwinArm64 => [0, 1, 2],
        Target::LinuxArm64 => [3, 4, 2],
        Target::LinuxAmd64 => [5, 6, 2],
        Target::DarwinAmd64 => [7, 8, 2],
    };
    for (file, content) in files.into_iter().zip(changes) {
        let Some(content) = content else { continue };
        let before = read(&root.join(FILES[file]))?;
        if before.as_deref() != Some(content.as_bytes()) {
            pending.push((
                Change {
                    file,
                    before,
                    after: sha256(content.as_bytes()),
                },
                content,
            ));
        }
    }
    if pending.is_empty() {
        return Ok(());
    }
    pending.sort_by_key(|(change, _)| change.file);
    let journal = root.join(JOURNAL);
    atomic_write(&journal, &encode(pending.iter().map(|(change, _)| change)))?;
    for (change, content) in &pending {
        let path = root.join(FILES[change.file]);
        if let Err(error) = atomic_write(&path, content.as_bytes()) {
            recover(root).map_err(|restore| format!("{error}; transaction recovery: {restore}"))?;
            return Err(error);
        }
    }
    fs::remove_file(&journal).map_err(|error| format!("{}: {error}", journal.display()))
}

pub(super) fn require_complete(root: &Path) -> Result<(), String> {
    let path = root.join(JOURNAL);
    if read(&path)?.is_some() {
        return Err("interrupted package transaction. Run truss lock to recover.".into());
    }
    Ok(())
}

pub(super) fn recover(root: &Path) -> Result<(), String> {
    let path = root.join(JOURNAL);
    let Some(journal) = read(&path)? else {
        return Ok(());
    };
    let changes = decode(&journal)?;
    let mut applied = Vec::new();
    for change in &changes {
        let destination = root.join(FILES[change.file]);
        let current = read(&destination)?;
        if current == change.before {
            continue;
        }
        if current
            .as_deref()
            .is_some_and(|bytes| sha256(bytes) == change.after)
        {
            applied.push(change);
        } else {
            return Err(format!(
                "{} changed during an interrupted package transaction. Restore the matching approved manifest and lockfiles before removing {}.",
                destination.display(),
                path.display()
            ));
        }
    }
    // A fully applied candidate is already verified and can be committed. A
    // partial candidate can be rolled back without following any release tags.
    if applied.len() != changes.len() {
        for change in applied.into_iter().rev() {
            let destination = root.join(FILES[change.file]);
            if let Some(bytes) = &change.before {
                atomic_write(&destination, bytes)?;
            } else {
                fs::remove_file(&destination)
                    .map_err(|error| format!("{}: {error}", destination.display()))?;
            }
        }
    }
    fs::remove_file(&path).map_err(|error| format!("{}: {error}", path.display()))
}

fn read(path: &Path) -> Result<Option<Vec<u8>>, String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_file() => fs::read(path)
            .map(Some)
            .map_err(|error| format!("{}: {error}", path.display())),
        Ok(_) => Err(format!("{}: expected a regular file", path.display())),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(format!("{}: {error}", path.display())),
    }
}

fn encode<'a>(changes: impl IntoIterator<Item = &'a Change>) -> Vec<u8> {
    let mut output = HEADER.to_vec();
    for change in changes {
        output.push(change.file as u8);
        output.extend(change.after.as_bytes());
        let length = change
            .before
            .as_ref()
            .map_or(u64::MAX, |bytes| bytes.len() as u64);
        output.extend(length.to_le_bytes());
        if let Some(bytes) = &change.before {
            output.extend(bytes);
        }
    }
    output
}

fn decode(bytes: &[u8]) -> Result<Vec<Change>, String> {
    let invalid = "invalid package transaction record. Restore the matching approved manifest and lockfiles before removing it.";
    let mut input = bytes.strip_prefix(HEADER).ok_or(invalid)?;
    let mut changes: Vec<Change> = Vec::new();
    while let Some((first, rest)) = input.split_first() {
        let file = usize::from(*first);
        if file >= FILES.len() || changes.last().is_some_and(|previous| file <= previous.file) {
            return Err(invalid.into());
        }
        let (after, rest) = rest.split_first_chunk::<32>().ok_or(invalid)?;
        let (length, rest) = rest.split_first_chunk::<8>().ok_or(invalid)?;
        let length = u64::from_le_bytes(*length);
        let before = if length == u64::MAX {
            input = rest;
            None
        } else {
            let size = usize::try_from(length).map_err(|_| invalid)?;
            let (previous, remaining) = rest.split_at_checked(size).ok_or(invalid)?;
            input = remaining;
            Some(previous.to_vec())
        };
        changes.push(Change {
            file,
            before,
            after: Digest::from_bytes(*after),
        });
    }
    if changes.is_empty() {
        return Err(invalid.into());
    }
    Ok(changes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{native::Stage, package::Inputs, package_acquisition::Acquisition};

    #[test]
    fn offline_lock_recovers_an_interrupted_pair_without_reapproving_release_bytes() {
        let scratch =
            Stage::near(&std::env::temp_dir().join("truss-package-transaction-test")).unwrap();
        let root = scratch.path();
        let manifest = root.join(MANIFEST);
        let semantic = root.join(LOCK);
        let sources = root.join(ACQUISITION_LOCK);
        let old_manifest = "package \"consumer\" {\n    requires Item from \"example/contract\" version \"1.0.0\"\n    source \"example/contract\" git \"https://example.net/contracts.git\" subdir \".\"\n}\n";
        fs::write(&manifest, old_manifest).unwrap();
        let package = root.join("packages/example/contract/1.0.0");
        fs::create_dir_all(&package).unwrap();
        fs::write(package.join(MANIFEST), "package \"example/contract\" {}\n").unwrap();
        let dependency = package.join("contract.truss");
        fs::write(&dependency, "contract Item {}\n").unwrap();
        fs::write(package.join("package.proof"), "truss-proof-v1\n").unwrap();
        let target = Target::DarwinArm64;
        let old_semantic = Inputs::resolve_published(root, target).unwrap().lock;
        let old_sources = format!(
            "truss-package-sources-lock-v1\nlock {}\nexample/contract\t1.0.0\thttps://example.net/contracts.git\t.\t{}\n",
            sha256(old_semantic.as_bytes()),
            "a".repeat(40)
        );
        fs::write(&semantic, &old_semantic).unwrap();
        fs::write(&sources, &old_sources).unwrap();
        let acquisition = Acquisition::open(root).unwrap();
        let prior = acquisition.locked_pins().unwrap();

        fs::write(&manifest, format!("{old_manifest}// Workspace comment.\n")).unwrap();
        let draft = acquisition
            .rebind_offline(
                Inputs::resolve_published(root, target).unwrap().lock,
                target,
            )
            .unwrap();
        let pending = [
            Change {
                file: 0,
                before: Some(old_sources.into_bytes()),
                after: sha256(draft.acquisition_lock.as_bytes()),
            },
            Change {
                file: 1,
                before: Some(old_semantic.into_bytes()),
                after: sha256(draft.lock.as_bytes()),
            },
        ];
        fs::write(root.join(JOURNAL), encode(&pending)).unwrap();
        fs::write(&sources, &draft.acquisition_lock).unwrap();
        assert!(require_complete(root).is_err());

        super::super::lock(root, true, &[], Target::DarwinArm64).unwrap();
        assert_eq!(fs::read_to_string(&semantic).unwrap(), draft.lock);
        assert_eq!(
            fs::read_to_string(&sources).unwrap(),
            draft.acquisition_lock
        );
        assert_eq!(acquisition.locked_pins().unwrap(), prior);
        assert!(require_complete(root).is_ok());

        fs::write(
            dependency,
            "contract Item {}\n// A change to the released source.\n",
        )
        .unwrap();
        let error = super::super::lock(root, true, &[], Target::DarwinArm64).unwrap_err();
        assert!(
            error.contains("example/contract@1.0.0: source pin mismatch"),
            "{error}"
        );
        assert_eq!(acquisition.locked_pins().unwrap(), prior);
    }
}
