// Copyright Bret Taylor

use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::{Path, PathBuf},
};

use crate::{
    package::{Coordinate, checked_variant_directory, source_snapshot, workspace_source_map},
    package_proof::read_evidence,
    target::Target,
};

use super::{checked_directory, io_error, is_directory, read_manifest, read_optional};

pub(super) struct Bundle {
    library: PathBuf,
    releases: BTreeMap<Coordinate, PathBuf>,
}

impl Bundle {
    pub(super) fn discover() -> Result<Option<Self>, String> {
        if let Some(root) = env::var_os("TRUSS_LIBRARY_ROOT") {
            return Self::open(&PathBuf::from(root)).map(Some);
        }
        let Some(prefix) = env::current_exe()
            .ok()
            .and_then(|path| path.parent()?.parent().map(Path::to_owned))
        else {
            return Ok(None);
        };
        let root = prefix.join("share/truss");
        if root.join("truss.workspace").exists() {
            Self::open(&root).map(Some)
        } else {
            Ok(None)
        }
    }

    pub(super) fn open(root: &Path) -> Result<Self, String> {
        let root = fs::canonicalize(root).map_err(|error| io_error(root, error))?;
        let catalog = root.join("truss.workspace");
        if read_optional(&catalog)?.is_none() {
            return Err(format!(
                "{}: missing bundled package catalog",
                catalog.display()
            ));
        }
        let library = root.join("library");
        if !is_directory(&library)? {
            return Err(format!("{}: missing bundled library", library.display()));
        }
        let releases = workspace_source_map(&root)?
            .into_iter()
            .filter_map(|(coordinate, path)| {
                if !coordinate.0.starts_with("truss/") {
                    return None;
                }
                let relative = path.strip_prefix(&library).ok()?;
                (!relative.as_os_str().is_empty()).then(|| (coordinate, relative.to_owned()))
            })
            .collect();
        Ok(Self { library, releases })
    }

    pub(super) fn contains(&self, coordinate: &Coordinate) -> bool {
        self.releases.contains_key(coordinate)
    }

    pub(super) fn source(&self, coordinate: &Coordinate) -> Result<Option<PathBuf>, String> {
        let Some(relative) = self.releases.get(coordinate) else {
            return Ok(None);
        };
        let path = checked_directory(&self.library, relative)?;
        if !is_directory(&path)? {
            return Err(format!(
                "{}: missing bundled package directory",
                path.display()
            ));
        }
        Ok(Some(path))
    }
}

pub(super) fn copy_snapshot(source: &Path, destination: &Path) -> Result<(), String> {
    let manifest_path = source.join("package.truss");
    let manifest = read_manifest(&manifest_path)?;
    if manifest.variants.is_empty() {
        return copy_implementation(source, destination);
    }
    fs::create_dir(destination).map_err(|error| io_error(destination, error))?;
    write(
        &destination.join("package.truss"),
        super::read(&manifest_path)?,
    )?;
    copy_locks(source, destination)?;
    for path in manifest
        .variants
        .iter()
        .map(|variant| &variant.path)
        .collect::<BTreeSet<_>>()
    {
        let directory = checked_variant_directory(source, path)?;
        copy_implementation(&directory, &destination.join(path))?;
    }
    Ok(())
}

fn copy_implementation(source: &Path, destination: &Path) -> Result<(), String> {
    let snapshot = source_snapshot(source)?;
    fs::create_dir(destination).map_err(|error| io_error(destination, error))?;
    write(&destination.join("package.truss"), snapshot.manifest)?;
    for (relative, text) in snapshot.sources {
        let path = destination.join(relative);
        let parent = path.parent().expect("a bundled source has a parent");
        fs::create_dir_all(parent).map_err(|error| io_error(parent, error))?;
        write(&path, text)?;
    }
    copy_locks(source, destination)?;
    let proof = source.join("package.proof");
    if let Some(evidence) =
        read_evidence(&proof).map_err(|error| format!("{}: {error}", proof.display()))?
    {
        write(&destination.join("package.proof"), evidence)?;
    }
    Ok(())
}

fn copy_locks(source: &Path, destination: &Path) -> Result<(), String> {
    for target in Target::ALL {
        let name = target.lock_name(false);
        if let Some(lock) = read_optional(&source.join(name))? {
            write(&destination.join(name), lock)?;
        }
    }
    Ok(())
}

fn write(path: &Path, content: impl AsRef<[u8]>) -> Result<(), String> {
    fs::write(path, content).map_err(|error| io_error(path, error))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::Stage;
    use crate::package_acquisition::{Acquisition, ReleasePin, SnapshotPins, locks};
    use truss::digest::sha256;

    const CONSUMER: &str = r#"package "bundle-consumer" {
        requires Bytes from "truss/test/bytes" version "1.0.0"
        bind Bytes to provider "truss/test/bytes/inline" version "1.0.0"
    }"#;
    const CATALOG: &str = "package truss/test/bytes 1.0.0\n\
        package truss/test/bytes/inline 1.0.0 library/provider\n\
        package truss/test/unused 1.0.0\n";

    fn fixture() -> (Stage, Acquisition, PathBuf, PathBuf) {
        let stage = Stage::near(&env::temp_dir().join("truss-bundled-library-test")).unwrap();
        let catalog = stage.path().join("catalog");
        let contract = catalog.join("library/test/bytes");
        let provider = catalog.join("library/provider");
        let consumer = stage.path().join("consumer");
        for directory in [&contract, &provider, &consumer] {
            fs::create_dir_all(directory).unwrap();
        }
        write(&catalog.join("truss.workspace"), CATALOG).unwrap();
        write(&consumer.join("package.truss"), CONSUMER).unwrap();
        write(
            &contract.join("package.truss"),
            r#"package "truss/test/bytes" {}"#,
        )
        .unwrap();
        write(&contract.join("contract.truss"), "// contract source\n").unwrap();
        write(
            &provider.join("package.truss"),
            r#"package "truss/test/bytes/inline" {
                requires Bytes from "truss/test/bytes" version "1.0.0"
            }"#,
        )
        .unwrap();
        write(&provider.join("provider.truss"), "// provider source\n").unwrap();
        write(&provider.join("package.proof"), b"published proof\0").unwrap();

        let mut acquisition = Acquisition::open(&consumer)
            .unwrap()
            .with_bundle(&catalog)
            .unwrap();
        acquisition.cache = stage.path().join("empty-cache");
        acquisition.explicit_standard_repository = false;
        (stage, acquisition, contract, provider)
    }

    fn pins(contract: &Path, provider: &Path) -> (SnapshotPins, SnapshotPins) {
        (
            SnapshotPins::read(contract, "truss/test/bytes", Target::DarwinArm64).unwrap(),
            SnapshotPins::read(provider, "truss/test/bytes/inline", Target::DarwinArm64).unwrap(),
        )
    }

    fn lock(target: Target, contract: SnapshotPins, provider: SnapshotPins) -> String {
        format!(
            "truss-bootstrap-lock-v2\ntarget {}\npackage bundle-consumer {}\n\
            contract Bytes truss/test/bytes 1.0.0 {} {}\n\
            provider Bytes truss/test/bytes/inline 1.0.0 {} {}\n\
            proof truss/test/bytes/inline 1.0.0 {}\n",
            target.name(),
            sha256(CONSUMER.as_bytes()),
            contract.manifest,
            contract.source,
            provider.manifest,
            provider.source,
            provider.proof.unwrap(),
        )
    }

    fn retain_git_pin(root: &Path, contract: SnapshotPins, provider: SnapshotPins) -> Coordinate {
        let ordinary = lock(Target::DarwinArm64, contract, provider);
        let coordinate = ("truss/test/bytes/inline".to_owned(), "1.0.0".to_owned());
        let pin = ReleasePin {
            repository: "https://example.invalid/truss.git".into(),
            subdir: "library/test/bytes/inline".into(),
            commit: "a".repeat(40),
            target: Target::DarwinArm64,
            inputs: provider,
        };
        write(&root.join("package.lock"), &ordinary).unwrap();
        write(
            &root.join("package.sources.lock"),
            locks::encode(&ordinary, &BTreeMap::from([(coordinate.clone(), pin)])),
        )
        .unwrap();
        coordinate
    }

    #[test]
    fn bundled_library_stages_selected_sources_and_rejects_a_changed_target_pin() {
        let (_stage, mut acquisition, contract, provider) = fixture();
        let tests = provider.join("tests/probe");
        fs::create_dir_all(&tests).unwrap();
        write(&tests.join("package.truss"), r#"package "probe" {}"#).unwrap();
        write(&tests.join("main.truss"), "// separate test package\n").unwrap();
        let (contract_pin, provider_pin) = pins(&contract, &provider);
        acquisition.stage_bundled(Target::DarwinArm64).unwrap();
        let local = acquisition.root.join("packages/truss/test");
        let installed = local.join("bytes/inline/1.0.0");
        assert_eq!(
            fs::read(installed.join("package.proof")).unwrap(),
            b"published proof\0"
        );
        assert!(!installed.join("tests").exists());
        assert!(!local.join("unused").exists());
        fs::remove_dir_all(acquisition.root.join("packages")).unwrap();

        let target = Target::LinuxAmd64;
        write(
            &acquisition.root.join(target.lock_name(false)),
            lock(target, contract_pin, provider_pin),
        )
        .unwrap();
        acquisition.fetch_locked_target(target, true).unwrap();
        assert_eq!(
            SnapshotPins::read(&installed, "truss/test/bytes/inline", target).unwrap(),
            provider_pin
        );
        fs::remove_dir_all(&installed).unwrap();
        write(&provider.join("provider.truss"), "// changed provider\n").unwrap();
        let error = acquisition.fetch_locked_target(target, true).unwrap_err();
        assert!(
            error.contains("truss/test/bytes/inline@1.0.0: source pin mismatch"),
            "{error}"
        );
        assert!(!installed.exists());
    }

    #[test]
    fn bundled_provider_keeps_private_variants_for_other_targets() {
        let (_stage, mut acquisition, contract, provider) = fixture();
        let darwin = provider.join("macos");
        let linux = provider.join("linux");
        fs::create_dir(&darwin).unwrap();
        for name in ["package.truss", "provider.truss", "package.proof"] {
            fs::rename(provider.join(name), darwin.join(name)).unwrap();
        }
        copy_implementation(&darwin, &linux).unwrap();
        write(&linux.join("provider.truss"), "// Linux source\n").unwrap();
        write(
            &provider.join("package.truss"),
            r#"package "truss/test/bytes/inline" {
                variant "aarch64-apple-darwin" path "macos"
                variant "aarch64-unknown-linux-gnu" path "linux"
                variant "x86_64-unknown-linux-gnu" path "linux"
            }"#,
        )
        .unwrap();

        let (contract_pin, darwin_pin) = pins(&contract, &provider);
        let target = Target::LinuxArm64;
        let linux_pin = SnapshotPins::read(&provider, "truss/test/bytes/inline", target).unwrap();
        assert_ne!(darwin_pin, linux_pin);
        write(
            &acquisition.root.join(target.lock_name(false)),
            lock(target, contract_pin, linux_pin),
        )
        .unwrap();
        acquisition.fetch_locked_target(target, true).unwrap();

        let installed = acquisition
            .store_path(&("truss/test/bytes/inline".into(), "1.0.0".into()))
            .unwrap();
        assert_eq!(
            SnapshotPins::read(&installed, "truss/test/bytes/inline", Target::DarwinArm64).unwrap(),
            darwin_pin
        );
        assert_eq!(
            SnapshotPins::read(&installed, "truss/test/bytes/inline", Target::LinuxAmd64).unwrap(),
            linux_pin
        );
    }

    #[test]
    fn bundled_library_preserves_git_pin_precedence_on_linux() {
        let (_stage, mut acquisition, contract, provider) = fixture();
        let (contract_pin, provider_pin) = pins(&contract, &provider);
        let coordinate = retain_git_pin(&acquisition.root, contract_pin, provider_pin);
        let target = Target::LinuxArm64;
        write(
            &acquisition.root.join(target.lock_name(false)),
            lock(target, contract_pin, provider_pin),
        )
        .unwrap();
        acquisition.stage_bundled_locked(target).unwrap();
        assert!(!acquisition.store_path(&coordinate).unwrap().exists());
        let error = acquisition.fetch_locked_target(target, true).unwrap_err();
        assert!(
            error.contains("approved Git package is not in the local cache"),
            "{error}"
        );
    }

    #[test]
    fn linux_target_locks_must_preserve_retained_git_pins() {
        use crate::package_commands;

        let (_stage, mut acquisition, contract, provider) = fixture();
        acquisition.stage_bundled(Target::DarwinArm64).unwrap();
        let (contract_pin, provider_pin) = pins(&contract, &provider);
        let root = acquisition.root.clone();
        let coordinate = retain_git_pin(&root, contract_pin, provider_pin);
        let target = Target::LinuxAmd64;
        let target_lock = root.join(target.lock_name(false));
        package_commands::lock(&root, true, &[], target).unwrap();
        package_commands::prepare_package(&root, target, false).unwrap();
        let prior = fs::read(&target_lock).unwrap();

        let installed = acquisition.store_path(&coordinate).unwrap();
        write(&installed.join("provider.truss"), "// changed source\n").unwrap();
        let error = package_commands::lock(&root, true, &[], target).unwrap_err();
        assert!(
            error.contains("truss/test/bytes/inline@1.0.0: source pin mismatch"),
            "{error}"
        );
        assert_eq!(fs::read(&target_lock).unwrap(), prior);

        let changed_pin = SnapshotPins::read(&installed, &coordinate.0, target).unwrap();
        write(&target_lock, lock(target, contract_pin, changed_pin)).unwrap();
        let error = package_commands::prepare_package(&root, target, false).unwrap_err();
        assert!(
            error.contains("truss/test/bytes/inline@1.0.0: source pin mismatch"),
            "{error}"
        );
        let error = acquisition.fetch_locked_target(target, true).unwrap_err();
        assert!(
            error.contains("truss/test/bytes/inline@1.0.0: source pin mismatch"),
            "{error}"
        );

        package_commands::lock(&root, true, &[(coordinate, installed)], target).unwrap();
        assert!(root.join(target.lock_name(true)).is_file());
    }
}
