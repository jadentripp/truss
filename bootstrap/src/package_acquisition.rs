// Copyright Bret Taylor

use std::{
    collections::{BTreeMap, BTreeSet, btree_map::Entry},
    env, fs, io,
    path::{Path, PathBuf},
};

use truss::digest::{Digest, sha256};

use crate::{
    native::Stage,
    package::{
        Coordinate, Inputs, package_snapshot_digests, read_selected_manifest, valid_component,
        workspace_source_map,
    },
    parser::parse_package,
    syntax::{Package, PackageSource},
    target::Target,
};

mod bundle;
mod git;
mod locks;

pub(crate) const ACQUISITION_LOCK: &str = Target::DarwinArm64.sources_lock_name();
const STANDARD_REPOSITORY: &str = "https://github.com/finiteloop/truss.git";

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ReleasePin {
    pub(crate) repository: String,
    pub(crate) subdir: String,
    pub(crate) commit: String,
    target: Target,
    inputs: SnapshotPins,
}

pub(crate) struct ResolvedAcquisition {
    pub(crate) lock: String,
    pub(crate) acquisition_lock: String,
    pub(crate) pins: BTreeMap<Coordinate, ReleasePin>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct SnapshotPins {
    manifest: Digest,
    source: Digest,
    proof: Option<Digest>,
}

impl SnapshotPins {
    fn read(path: &Path, id: &str, target: Target) -> Result<Self, String> {
        let (manifest, source, proof) = package_snapshot_digests(path, id, target)?;
        Ok(Self {
            manifest,
            source,
            proof,
        })
    }

    fn check(self, actual: Self, coordinate: &Coordinate) -> Result<(), String> {
        if self == actual {
            return Ok(());
        }
        let mismatch = if self.manifest != actual.manifest {
            "manifest"
        } else if self.source != actual.source {
            "source"
        } else {
            "published proof"
        };
        let (id, version) = coordinate;
        Err(format!("{id}@{version}: {mismatch} pin mismatch"))
    }
}

type ReleasePins = BTreeMap<Coordinate, ReleasePin>;

pub(crate) struct Acquisition {
    root: PathBuf,
    source_root: PathBuf,
    cache: PathBuf,
    standard_repository: String,
    explicit_standard_repository: bool,
    bundle: Option<bundle::Bundle>,
    tags: BTreeMap<String, git::Tags>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Origin {
    repository: String,
    subdir: String,
}

struct ManifestRequest {
    package: Package,
    label: String,
    allow_local_origin: bool,
}

struct Selected {
    label: String,
    pin: Option<ReleasePin>,
    inputs: SnapshotPins,
}

struct ResolveState<'a> {
    target: Target,
    retained: &'a ReleasePins,
    root_sources: BTreeMap<String, Origin>,
    selected: BTreeMap<Coordinate, Selected>,
    expectations: BTreeMap<Coordinate, (SnapshotPins, String)>,
}

impl Acquisition {
    pub(crate) fn open(root: &Path) -> Result<Self, String> {
        let root = fs::canonicalize(root).map_err(|error| io_error(root, error))?;
        let cache = env::var_os("TRUSS_PACKAGE_CACHE")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                env::var_os("XDG_CACHE_HOME")
                    .map(PathBuf::from)
                    .or_else(|| env::var_os("HOME").map(|home| PathBuf::from(home).join(".cache")))
                    .unwrap_or_else(env::temp_dir)
                    .join("truss")
            });
        let configured_repository = env::var("TRUSS_STANDARD_LIBRARY_REPOSITORY").ok();
        let explicit_standard_repository = configured_repository.is_some();
        let standard_repository =
            configured_repository.unwrap_or_else(|| STANDARD_REPOSITORY.into());
        check_repository(&standard_repository)?;
        Ok(Self {
            source_root: root.clone(),
            root,
            cache,
            standard_repository,
            explicit_standard_repository,
            bundle: bundle::Bundle::discover()?,
            tags: BTreeMap::new(),
        })
    }

    pub(crate) fn with_source_root(mut self, original: &Path) -> Result<Self, String> {
        self.source_root = fs::canonicalize(original).map_err(|error| io_error(original, error))?;
        Ok(self)
    }

    #[cfg(test)]
    pub(crate) fn with_bundle(mut self, root: &Path) -> Result<Self, String> {
        self.bundle = Some(bundle::Bundle::open(root)?);
        Ok(self)
    }

    pub(crate) fn locked_pins(&self) -> Result<ReleasePins, String> {
        Ok(self.exact_pins(Target::installed())?.unwrap_or_default())
    }

    fn exact_pins(&self, target: Target) -> Result<Option<ReleasePins>, String> {
        let Some(acquisition) = read_optional(&self.root.join(target.sources_lock_name()))? else {
            return Ok(None);
        };
        let semantic = read(&self.root.join(target.lock_name(false)))?;
        let compiler = locks::compiler_lock_for_target(&semantic, target)?;
        locks::decode(&acquisition, &semantic, &compiler).map(Some)
    }

    pub(crate) fn retained_pins_for(&self, target: Target) -> Result<ReleasePins, String> {
        let mut retained = self.exact_pins(target)?.unwrap_or_default();
        for other in Target::ALL.into_iter().filter(|other| *other != target) {
            for (coordinate, pin) in self.exact_pins(other)?.unwrap_or_default() {
                retained.entry(coordinate).or_insert(pin);
            }
        }
        Ok(retained)
    }

    fn selected_git_pins(
        &self,
        target: Target,
        semantic: &str,
        compiler: &locks::CompilerLock,
    ) -> Result<ReleasePins, String> {
        match read_optional(&self.root.join(target.sources_lock_name()))? {
            Some(acquisition) => locks::decode(&acquisition, semantic, compiler),
            None => self.retained_pins_for(target),
        }
    }

    pub(crate) fn check_target_git_pins(
        &self,
        target: Target,
        semantic: &str,
    ) -> Result<(), String> {
        let compiler = locks::compiler_lock_for_target(semantic, target)?;
        let pins = self.selected_git_pins(target, semantic, &compiler)?;
        self.check_selected_git_pins(&compiler, &pins, &BTreeMap::new(), true)
    }

    fn check_selected_git_pins(
        &self,
        compiler: &locks::CompilerLock,
        pins: &ReleasePins,
        workspace: &BTreeMap<Coordinate, PathBuf>,
        offline: bool,
    ) -> Result<(), String> {
        for (coordinate, pin) in pins {
            if workspace.contains_key(coordinate) {
                continue;
            }
            let Some(expected) = compiler.dependencies.get(coordinate) else {
                continue;
            };
            if *expected == pin.inputs {
                continue;
            }
            if compiler.target == pin.target {
                expected.check(pin.inputs, coordinate)?;
                continue;
            }
            // The source lock approves a Git commit. Read the other target's
            // variant from that commit, which also guards mutable local caches.
            let local = self.store_path(coordinate)?;
            let available = if is_directory(&local)? {
                local
            } else {
                self.cache_path(coordinate, pin)?
            };
            if is_directory(&available)?
                && read_manifest(&available.join("package.truss"))?
                    .variants
                    .is_empty()
            {
                expected.check(pin.inputs, coordinate)?;
                continue;
            }
            let repository = if offline {
                self.local_git_commit(&pin.repository, &pin.commit)?
                    .ok_or_else(|| {
                        format!(
                            "{}@{}: approved Git commit is unavailable to verify the {} variant",
                            coordinate.0,
                            coordinate.1,
                            compiler.target.name()
                        )
                    })?
            } else {
                self.commit(&pin.repository, &pin.commit, None)?
            };
            let stage = Stage::near(&env::temp_dir().join("truss-git-variant"))?;
            let raw = stage.path().join("snapshot");
            git::extract(&repository, &pin.commit, &pin.subdir, &raw)?;
            let actual = SnapshotPins::read(&raw, &coordinate.0, compiler.target)?;
            expected.check(actual, coordinate)?;
        }
        Ok(())
    }

    pub(crate) fn stage_bundled(&self, target: Target) -> Result<(), String> {
        let Some(bundle) = &self.bundle else {
            return Ok(());
        };
        if self.explicit_standard_repository {
            return Ok(());
        }
        let root = read_selected_manifest(&self.root, target)?.package;
        let retained = self.retained_pins_for(target)?;
        let workspace = workspace_source_map(&self.root)?;
        let explicit_sources = root
            .sources
            .iter()
            .map(|source| source.package.clone())
            .collect::<BTreeSet<_>>();
        let mut visited = BTreeSet::new();
        let mut pending = vec![root];
        while let Some(package) = pending.pop() {
            for dependency in package.requirements.iter().chain(&package.bindings) {
                if dependency.path.is_some() {
                    continue;
                }
                let coordinate = (dependency.package.clone(), dependency.version.clone());
                check_coordinate(&coordinate.0, &coordinate.1)?;
                if !visited.insert(coordinate.clone()) || workspace.contains_key(&coordinate) {
                    continue;
                }
                let destination = self.store_path(&coordinate)?;
                if !is_directory(&destination)? {
                    if retained.contains_key(&coordinate)
                        || explicit_sources.contains(&coordinate.0)
                        || package
                            .sources
                            .iter()
                            .any(|source| source.package == coordinate.0)
                    {
                        continue;
                    }
                    let Some(source) = bundle.source(&coordinate)? else {
                        continue;
                    };
                    let pins = SnapshotPins::read(&source, &coordinate.0, target)?;
                    self.install_bundled(&source, &destination, &coordinate, pins, target)?;
                }
                pending.push(read_selected_manifest(&destination, target)?.package);
            }
        }
        Ok(())
    }

    pub(crate) fn stage_bundled_locked(&self, target: Target) -> Result<(), String> {
        if self.bundle.is_none()
            && Target::ALL.into_iter().all(|target| {
                self.root
                    .join(target.sources_lock_name())
                    .symlink_metadata()
                    .is_err_and(|error| error.kind() == io::ErrorKind::NotFound)
            })
        {
            return Ok(());
        }
        let path = self.root.join(target.lock_name(false));
        let Some(semantic) = read_optional(&path)? else {
            return Ok(());
        };
        let compiler = locks::compiler_lock_for_target(&semantic, target)?;
        let workspace = workspace_source_map(&self.root)?;
        let retained = self.selected_git_pins(target, &semantic, &compiler)?;
        self.check_selected_git_pins(&compiler, &retained, &workspace, true)?;
        let Some(bundle) = &self.bundle else {
            return Ok(());
        };
        let manifest = read_selected_manifest(&self.root, target)?.package;
        for (coordinate, expected) in &compiler.dependencies {
            if workspace.contains_key(coordinate)
                || retained.contains_key(coordinate)
                || manifest
                    .sources
                    .iter()
                    .any(|source| source.package == coordinate.0)
            {
                continue;
            }
            let destination = self.store_path(coordinate)?;
            if !is_directory(&destination)?
                && let Some(source) = bundle.source(coordinate)?
            {
                self.install_bundled(&source, &destination, coordinate, *expected, target)?;
            }
        }
        Ok(())
    }

    pub(crate) fn rebind_offline(
        &self,
        lock: String,
        target: Target,
    ) -> Result<ResolvedAcquisition, String> {
        let prior = locks::compiler_lock_for_target(
            &read(&self.root.join(target.lock_name(false)))?,
            target,
        )?;
        let selected = locks::compiler_lock_for_target(&lock, target)?;
        let manifest = read_selected_manifest(&self.root, target)?.package;
        let sources = self.sources(&manifest.sources, true)?;
        let retained = self.exact_pins(target)?.unwrap_or_default();
        let mut pins = ReleasePins::new();
        for (coordinate, approved) in &selected.dependencies {
            let (id, version) = coordinate;
            if let Some(pin) = retained.get(coordinate) {
                pin.inputs.check(*approved, coordinate)?;
                if sources
                    .get(id)
                    .is_some_and(|source| !source_matches(pin, source))
                {
                    return Err(format!(
                        "{id}@{version}: source differs from the approved Git origin. Run truss lock to resolve it."
                    ));
                }
                pins.insert(coordinate.clone(), pin.clone());
            } else if !prior.dependencies.contains_key(coordinate) {
                if !sources.contains_key(id)
                    && !self.explicit_standard_repository
                    && let Some(source) = self.bundle_source(coordinate)?
                {
                    approved.check(SnapshotPins::read(&source, id, target)?, coordinate)?;
                } else if sources.contains_key(id) || id.starts_with("truss/") {
                    return Err(format!(
                        "{id}@{version}: no previously approved Git pin. Run truss lock to resolve it."
                    ));
                }
            }
        }
        let acquisition_lock = locks::encode(&lock, &pins);
        Ok(ResolvedAcquisition {
            lock,
            acquisition_lock,
            pins,
        })
    }

    pub(crate) fn fetch_locked_target(
        &mut self,
        target: Target,
        offline: bool,
    ) -> Result<(), String> {
        let semantic = read(&self.root.join(target.lock_name(false)))?;
        let compiler = locks::compiler_lock_for_target(&semantic, target)?;
        if read_selected_manifest(&self.root, target)?.digest() != compiler.manifest
            && !crate::package::in_workspace(&self.root)
        {
            return Err(format!(
                "package.truss and {} disagree. Run truss lock to recover.",
                target.lock_name(false)
            ));
        }
        let workspace = workspace_source_map(&self.root)?;
        let pins = self.selected_git_pins(target, &semantic, &compiler)?;
        self.fetch_approved(&compiler, &pins, &workspace, offline)
    }

    pub(crate) fn fetch_pair(&mut self, semantic: &str, acquisition: &str) -> Result<(), String> {
        let compiler = locks::compiler_lock(semantic)?;
        let pins = locks::decode(acquisition, semantic, &compiler)?;
        self.fetch_approved(&compiler, &pins, &BTreeMap::new(), false)
    }

    fn fetch_approved(
        &self,
        compiler: &locks::CompilerLock,
        pins: &ReleasePins,
        workspace: &BTreeMap<Coordinate, PathBuf>,
        offline: bool,
    ) -> Result<(), String> {
        self.check_selected_git_pins(compiler, pins, workspace, offline)?;
        let target = compiler.target;
        for (coordinate, expected) in &compiler.dependencies {
            if workspace.contains_key(coordinate) {
                continue;
            }
            let pin = pins.get(coordinate);
            let path = self.store_path(coordinate)?;
            if is_directory(&path)? {
                expected.check(
                    SnapshotPins::read(&path, &coordinate.0, target)?,
                    coordinate,
                )?;
            } else if let Some(pin) = pin {
                self.materialize(coordinate, pin, offline)?;
                expected.check(
                    SnapshotPins::read(&path, &coordinate.0, target)?,
                    coordinate,
                )?;
            } else if let Some(source) = self.bundle_source(coordinate)? {
                self.install_bundled(&source, &path, coordinate, *expected, target)?;
            } else {
                return Err(format!(
                    "missing pinned package {}@{} and no approved Git source in {}",
                    coordinate.0,
                    coordinate.1,
                    target.sources_lock_name(),
                ));
            }
            if pin.is_some() {
                let package = read_selected_manifest(&path, target)?.package;
                let label = format!("{}@{}", coordinate.0, coordinate.1);
                let author = publisher_lock(&path, &package, *expected, &label, target)?;
                for (dependency, pinned) in author.dependencies {
                    let current = compiler.dependencies.get(&dependency).ok_or_else(|| {
                        format!(
                            "{label}: publisher lock contains unselected dependency {}@{}",
                            dependency.0, dependency.1
                        )
                    })?;
                    pinned
                        .check(*current, &dependency)
                        .map_err(|error| format!("{label}: {error}"))?;
                }
            }
        }
        self.check_provider_declarations(compiler, pins, workspace)
    }

    pub(crate) fn available_versions(
        &mut self,
        id: &str,
        repository: &str,
    ) -> Result<Vec<String>, String> {
        check_id(id)?;
        let prefix = format!("{id}@");
        Ok(self
            .tags(repository)?
            .keys()
            .filter_map(|tag| {
                tag.strip_prefix(&prefix)
                    .filter(|value| valid_component(value, true))
                    .map(str::to_owned)
            })
            .collect())
    }

    pub(crate) fn resolve(
        &mut self,
        retained: &ReleasePins,
        target: Target,
    ) -> Result<ResolvedAcquisition, String> {
        let package = read_selected_manifest(&self.root, target)?.package;
        let root_sources = self.sources(&package.sources, true)?;
        let mut state = ResolveState {
            target,
            retained,
            root_sources,
            selected: BTreeMap::new(),
            expectations: BTreeMap::new(),
        };
        let mut pending = vec![ManifestRequest {
            label: package.name.clone(),
            package,
            allow_local_origin: true,
        }];
        while let Some(request) = pending.pop() {
            let sources = self.sources(&request.package.sources, request.allow_local_origin)?;
            for dependency in request
                .package
                .requirements
                .iter()
                .chain(&request.package.bindings)
            {
                if dependency.path.is_some() {
                    return Err(format!(
                        "{}: publishable package acquisition requires an exact release for {}",
                        request.label, dependency.contract
                    ));
                }
                let coordinate = (dependency.package.clone(), dependency.version.clone());
                check_coordinate(&coordinate.0, &coordinate.1)?;
                let origin = self.choose_origin(&coordinate, &sources, &state.root_sources)?;
                let label = format!("{} -> {}@{}", request.label, coordinate.0, coordinate.1);
                if let Some(selected) = state.selected.get(&coordinate) {
                    if let Some(origin) = origin.as_ref()
                        && !selected
                            .pin
                            .as_ref()
                            .is_some_and(|pin| source_matches(pin, origin))
                    {
                        return Err(format!(
                            "conflicting package origins for {label} and {}",
                            selected.label
                        ));
                    }
                    continue;
                }
                let selected = self.select(&coordinate, origin.as_ref(), &label, &state)?;
                let directory = self.store_path(&coordinate)?;
                let child = read_selected_manifest(&directory, target)?.package;
                if selected.pin.is_some() {
                    accept_author_lock(&directory, &child, &selected, &mut state)?;
                }
                let allow_local_origin = selected
                    .pin
                    .as_ref()
                    .is_none_or(|pin| is_local(&pin.repository));
                state.selected.insert(coordinate, selected);
                pending.push(ManifestRequest {
                    package: child,
                    label,
                    allow_local_origin,
                });
            }
        }

        let lock = Inputs::resolve_published(&self.root, target)?.lock;
        let compiler = locks::compiler_lock_for_target(&lock, target)?;
        for (coordinate, (expected, label)) in &state.expectations {
            let actual = compiler.dependencies.get(coordinate).ok_or_else(|| {
                format!(
                    "{label}: publisher lock contains unselected dependency {}@{}",
                    coordinate.0, coordinate.1
                )
            })?;
            expected
                .check(*actual, coordinate)
                .map_err(|error| format!("{label}: {error}"))?;
        }
        let pins = state
            .selected
            .into_iter()
            .filter_map(|(coordinate, selected)| selected.pin.map(|pin| (coordinate, pin)))
            .collect::<ReleasePins>();
        self.check_provider_declarations(&compiler, &pins, &BTreeMap::new())?;
        let acquisition_lock = locks::encode(&lock, &pins);
        Ok(ResolvedAcquisition {
            lock,
            acquisition_lock,
            pins,
        })
    }

    fn check_provider_declarations(
        &self,
        compiler: &locks::CompilerLock,
        pins: &ReleasePins,
        workspace: &BTreeMap<Coordinate, PathBuf>,
    ) -> Result<(), String> {
        for binding in &compiler.providers {
            if !pins.contains_key(&binding.provider) || workspace.contains_key(&binding.provider) {
                continue;
            }
            if binding.requirement == binding.provider {
                return Err(format!(
                    "{}@{}: Git publication requires separate contract and provider packages for {}",
                    binding.provider.0, binding.provider.1, binding.contract
                ));
            }
            let provider =
                read_selected_manifest(&self.store_path(&binding.provider)?, compiler.target)?
                    .package;
            let (id, version) = &binding.requirement;
            if !provider.requirements.iter().any(|dependency| {
                dependency.contract == binding.contract
                    && dependency.path.is_none()
                    && dependency.package == *id
                    && dependency.version == *version
            }) || provider
                .bindings
                .iter()
                .any(|dependency| dependency.contract == binding.contract)
            {
                return Err(format!(
                    "{}@{}: Git provider must implement {} from {id}@{version} in its manifest",
                    binding.provider.0, binding.provider.1, binding.contract
                ));
            }
        }
        Ok(())
    }

    fn select(
        &mut self,
        coordinate: &Coordinate,
        origin: Option<&Origin>,
        label: &str,
        state: &ResolveState<'_>,
    ) -> Result<Selected, String> {
        let target = state.target;
        let path = self.store_path(coordinate)?;
        let retained = state
            .retained
            .get(coordinate)
            .map(|pin| self.retarget_pin(coordinate, pin, target))
            .transpose()?;
        let mut pin = retained
            .as_ref()
            .filter(|pin| origin.is_none_or(|origin| source_matches(pin, origin)))
            .cloned();
        let expected = state.expectations.get(coordinate);
        if let Some(retained) = &pin {
            if let Some((expected, declaring)) = expected {
                expected
                    .check(retained.inputs, coordinate)
                    .map_err(|error| format!("{declaring}: {error}"))?;
            }
            self.materialize(coordinate, retained, false)?;
        } else if let Some(origin) = origin {
            // A prior approval of this coordinate fixes its content even if the user changes its source.
            let expected = expected
                .map(|(inputs, _)| *inputs)
                .or_else(|| retained.as_ref().map(|pin| pin.inputs));
            pin = Some(self.acquire(coordinate, origin, expected, target)?);
        } else if !is_directory(&path)? {
            if let Some(source) = self.bundle_source(coordinate)? {
                let pins = match expected {
                    Some((inputs, _)) => *inputs,
                    None => SnapshotPins::read(&source, &coordinate.0, target)?,
                };
                self.install_bundled(&source, &path, coordinate, pins, target)?;
            } else if self.root == self.source_root {
                return Err(format!(
                    "{label}: missing local package or source declaration"
                ));
            } else {
                // An update checks an isolated graph. Reuse locally staged inputs only
                // when they match the existing compiler lock in the real consumer.
                let original = checked_directory(
                    &self.source_root,
                    &Path::new("packages")
                        .join(&coordinate.0)
                        .join(&coordinate.1),
                )?;
                let semantic = read(&self.source_root.join(target.lock_name(false)))?;
                let compiler = locks::compiler_lock_for_target(&semantic, target)?;
                let approved = compiler.dependencies.get(coordinate).ok_or_else(|| {
                    format!("{label}: no approved local package in the original lock")
                })?;
                self.install_snapshot(&original, &path, coordinate, *approved, target)?;
            }
        }
        let inputs = SnapshotPins::read(&path, &coordinate.0, target)?;
        if let Some((expected, declaring)) = expected {
            expected
                .check(inputs, coordinate)
                .map_err(|error| format!("{declaring}: {error}"))?;
        }
        Ok(Selected {
            label: label.to_owned(),
            pin,
            inputs,
        })
    }

    fn acquire(
        &mut self,
        coordinate: &Coordinate,
        origin: &Origin,
        expected: Option<SnapshotPins>,
        target: Target,
    ) -> Result<ReleasePin, String> {
        let tag = format!("{}@{}", coordinate.0, coordinate.1);
        let commit = self
            .tags(&origin.repository)?
            .get(&tag)
            .cloned()
            .ok_or_else(|| format!("missing Git release tag {tag}"))?;
        let repository = self.commit(&origin.repository, &commit, Some(&tag))?;
        let subdir = origin.subdir.clone();
        let stage = Stage::near(&self.cache.join("package"))?;
        let raw = stage.path().join("snapshot");
        git::extract(&repository, &commit, &subdir, &raw)?;
        let inputs = SnapshotPins::read(&raw, &coordinate.0, target)?;
        let manifest = read_selected_manifest(&raw, target)?.package;
        publisher_lock(&raw, &manifest, inputs, &tag, target)?;
        if let Some(expected) = expected {
            expected.check(inputs, coordinate)?;
        }
        let pin = ReleasePin {
            repository: origin.repository.clone(),
            subdir,
            commit,
            target,
            inputs,
        };
        self.install_snapshot(
            &raw,
            &self.cache_path(coordinate, &pin)?,
            coordinate,
            inputs,
            target,
        )?;
        self.materialize(coordinate, &pin, false)?;
        Ok(pin)
    }

    fn retarget_pin(
        &self,
        coordinate: &Coordinate,
        pin: &ReleasePin,
        target: Target,
    ) -> Result<ReleasePin, String> {
        if pin.target == target {
            return Ok(pin.clone());
        }
        let repository = self.commit(&pin.repository, &pin.commit, None)?;
        let stage = Stage::near(&self.cache.join("package"))?;
        let raw = stage.path().join("snapshot");
        git::extract(&repository, &pin.commit, &pin.subdir, &raw)?;
        let inputs = SnapshotPins::read(&raw, &coordinate.0, target)?;
        let selected = ReleasePin {
            target,
            inputs,
            ..pin.clone()
        };
        self.install_snapshot(
            &raw,
            &self.cache_path(coordinate, &selected)?,
            coordinate,
            inputs,
            target,
        )?;
        Ok(selected)
    }

    fn materialize(
        &self,
        coordinate: &Coordinate,
        pin: &ReleasePin,
        offline: bool,
    ) -> Result<(), String> {
        let target = pin.target;
        let destination = self.store_path(coordinate)?;
        if is_directory(&destination)? {
            return pin.inputs.check(
                SnapshotPins::read(&destination, &coordinate.0, target)?,
                coordinate,
            );
        }
        let cached = self.cache_path(coordinate, pin)?;
        if !is_directory(&cached)? {
            if offline {
                return Err(format!(
                    "{}@{}: approved Git package is not in the local cache",
                    coordinate.0, coordinate.1
                ));
            }
            let repository = self.commit(&pin.repository, &pin.commit, None)?;
            let stage = Stage::near(&cached)?;
            let snapshot = stage.path().join("snapshot");
            git::extract(&repository, &pin.commit, &pin.subdir, &snapshot)?;
            let manifest = read_selected_manifest(&snapshot, target)?.package;
            publisher_lock(
                &snapshot,
                &manifest,
                pin.inputs,
                &format!("{}@{}", coordinate.0, coordinate.1),
                target,
            )?;
            self.install_snapshot(&snapshot, &cached, coordinate, pin.inputs, target)?;
        }
        self.install_snapshot(&cached, &destination, coordinate, pin.inputs, target)
    }

    fn install_snapshot(
        &self,
        source: &Path,
        destination: &Path,
        coordinate: &Coordinate,
        expected: SnapshotPins,
        target: Target,
    ) -> Result<(), String> {
        self.install_snapshot_with(
            source,
            destination,
            coordinate,
            expected,
            target,
            copy_snapshot,
        )
    }

    fn install_bundled(
        &self,
        source: &Path,
        destination: &Path,
        coordinate: &Coordinate,
        expected: SnapshotPins,
        target: Target,
    ) -> Result<(), String> {
        self.install_snapshot_with(
            source,
            destination,
            coordinate,
            expected,
            target,
            bundle::copy_snapshot,
        )
    }

    fn install_snapshot_with(
        &self,
        source: &Path,
        destination: &Path,
        coordinate: &Coordinate,
        expected: SnapshotPins,
        target: Target,
        copy: fn(&Path, &Path) -> Result<(), String>,
    ) -> Result<(), String> {
        expected.check(
            SnapshotPins::read(source, &coordinate.0, target)?,
            coordinate,
        )?;
        if is_directory(destination)? {
            return expected.check(
                SnapshotPins::read(destination, &coordinate.0, target)?,
                coordinate,
            );
        }
        let stage = Stage::near(destination)?;
        let snapshot = stage.path().join("snapshot");
        copy(source, &snapshot)?;
        expected.check(
            SnapshotPins::read(&snapshot, &coordinate.0, target)?,
            coordinate,
        )?;
        match fs::rename(&snapshot, destination) {
            Ok(()) => Ok(()),
            Err(_) if is_directory(destination)? => expected.check(
                SnapshotPins::read(destination, &coordinate.0, target)?,
                coordinate,
            ),
            Err(error) => Err(io_error(destination, error)),
        }
    }

    fn local_git_commit(&self, origin: &str, commit: &str) -> Result<Option<PathBuf>, String> {
        check_object(commit)?;
        if let Some(path) = local_repository(origin)
            && path.is_dir()
            && git::checkout_commit(path, commit)?
        {
            return Ok(Some(path.to_owned()));
        }
        if git::checkout_commit(&self.source_root, commit)? {
            return Ok(Some(self.source_root.clone()));
        }
        let repository = self
            .cache
            .join("git")
            .join(format!("{}.git", sha256(origin.as_bytes())));
        if is_directory(&repository)? && git::checkout_commit(&repository, commit)? {
            return Ok(Some(repository));
        }
        Ok(None)
    }

    fn commit(&self, origin: &str, commit: &str, tag: Option<&str>) -> Result<PathBuf, String> {
        if let Some(path) = self.local_git_commit(origin, commit)? {
            return Ok(path);
        }
        let remote_cache = self.cache.join("git");
        fs::create_dir_all(&remote_cache).map_err(|error| io_error(&remote_cache, error))?;
        let repository = remote_cache.join(format!("{}.git", sha256(origin.as_bytes())));
        if !is_directory(&repository)? {
            let stage = Stage::near(&repository)?;
            let bare = stage.path().join("repo");
            git::init(&bare, commit.len() == 64)?;
            if let Err(error) = fs::rename(&bare, &repository)
                && !is_directory(&repository)?
            {
                return Err(io_error(&repository, error));
            }
        }
        if !git::checkout_commit(&repository, commit)? {
            git::fetch(&repository, origin, commit, tag)
                .map_err(|error| format!("could not fetch pinned Git commit {commit}: {error}"))?;
        }
        Ok(repository)
    }

    fn tags(&mut self, repository: &str) -> Result<&git::Tags, String> {
        check_repository(repository)?;
        let tags = match self.tags.entry(repository.to_owned()) {
            Entry::Occupied(existing) => existing.into_mut(),
            Entry::Vacant(entry) => entry.insert(git::tags(repository)?),
        };
        Ok(tags)
    }

    fn store_path(&self, (id, version): &Coordinate) -> Result<PathBuf, String> {
        checked_directory(
            &self.root,
            Path::new("packages").join(id).join(version).as_path(),
        )
    }

    fn bundle_source(&self, coordinate: &Coordinate) -> Result<Option<PathBuf>, String> {
        match &self.bundle {
            Some(bundle) => bundle.source(coordinate),
            None => Ok(None),
        }
    }

    fn cache_path(&self, (id, version): &Coordinate, pin: &ReleasePin) -> Result<PathBuf, String> {
        let key = format!(
            "{id}\0{version}\0{}\0{}\0{}\0{}\0{:?}",
            pin.commit, pin.subdir, pin.inputs.manifest, pin.inputs.source, pin.inputs.proof
        );
        checked_directory(
            &self.cache,
            Path::new("snapshots")
                .join(sha256(key.as_bytes()).to_string())
                .as_path(),
        )
    }

    fn sources(
        &self,
        declarations: &[PackageSource],
        allow_local: bool,
    ) -> Result<BTreeMap<String, Origin>, String> {
        declarations
            .iter()
            .map(|declaration| {
                check_id(&declaration.package)?;
                check_repository(&declaration.git)?;
                check_subdir(&declaration.subdir, true)?;
                let mut repository = declaration.git.clone();
                if is_local(&repository) {
                    if !allow_local {
                        return Err(format!(
                            "{}: a remote package cannot select a local Git repository",
                            declaration.package
                        ));
                    }
                    if let Some(path) = local_repository(&repository)
                        && path.is_relative()
                    {
                        repository = self
                            .source_root
                            .join(path)
                            .into_os_string()
                            .into_string()
                            .map_err(|_| "local Git repository path is not UTF-8")?;
                    }
                }
                Ok((
                    declaration.package.clone(),
                    Origin {
                        repository,
                        subdir: declaration.subdir.clone(),
                    },
                ))
            })
            .collect()
    }

    fn choose_origin(
        &self,
        coordinate: &Coordinate,
        sources: &BTreeMap<String, Origin>,
        root: &BTreeMap<String, Origin>,
    ) -> Result<Option<Origin>, String> {
        let id = &coordinate.0;
        let declared = sources.get(id);
        let approved = root.get(id);
        if let (Some(local), Some(approved)) = (declared, approved)
            && local != approved
        {
            return Err(format!(
                "{id}: declared source conflicts with the project-approved origin"
            ));
        }
        if let Some(subdir) = standard_subdir(id) {
            if [declared, approved].into_iter().flatten().any(|source| {
                source.repository != self.standard_repository || source.subdir != subdir
            }) {
                return Err(format!(
                    "{id}: first-party namespace requires its official Git origin and {subdir}"
                ));
            }
            if declared.is_none()
                && approved.is_none()
                && !self.explicit_standard_repository
                && self
                    .bundle
                    .as_ref()
                    .is_some_and(|bundle| bundle.contains(coordinate))
            {
                return Ok(None);
            }
            return Ok(Some(Origin {
                repository: self.standard_repository.clone(),
                subdir,
            }));
        }
        if let Some(origin) = declared
            && approved.is_none()
            && !is_local(&origin.repository)
            && !authorizes(&origin.repository, id)
        {
            return Err(format!(
                "{id}: Git origin is outside the package namespace; approve it in the root manifest"
            ));
        }
        Ok(declared.or(approved).cloned())
    }
}

fn accept_author_lock(
    directory: &Path,
    child: &Package,
    selected: &Selected,
    state: &mut ResolveState<'_>,
) -> Result<(), String> {
    let author = publisher_lock(
        directory,
        child,
        selected.inputs,
        &selected.label,
        state.target,
    )?;
    for (coordinate, inputs) in author.dependencies {
        if let Some(already_selected) = state.selected.get(&coordinate) {
            inputs
                .check(already_selected.inputs, &coordinate)
                .map_err(|error| {
                    format!(
                        "{} conflicts with {}: {error}",
                        selected.label, already_selected.label
                    )
                })?;
        }
        match state.expectations.entry(coordinate) {
            Entry::Occupied(entry) => {
                let (previous, path) = entry.get();
                previous.check(inputs, entry.key()).map_err(|error| {
                    format!("{} conflicts with {path}: {error}", selected.label)
                })?;
            }
            Entry::Vacant(entry) => {
                entry.insert((inputs, selected.label.clone()));
            }
        }
    }
    Ok(())
}

fn publisher_lock(
    directory: &Path,
    package: &Package,
    inputs: SnapshotPins,
    label: &str,
    target: Target,
) -> Result<locks::CompilerLock, String> {
    if inputs.proof.is_none() {
        return Err(format!("{label}: Git release is missing package.proof"));
    }
    let (lock, lock_target) = match read_optional(&directory.join(target.lock_name(false)))? {
        Some(lock) => (lock, target),
        None => {
            // A portable publisher lock is sufficient when the selected
            // manifest and all of its pinned dependencies agree below.
            let lock = read_optional(&directory.join("package.lock"))?
                .ok_or_else(|| format!("{label}: Git release is missing publisher package.lock"))?;
            (lock, Target::DarwinArm64)
        }
    };
    let author = locks::compiler_lock_for_target(&lock, lock_target)
        .map_err(|error| format!("{label}: {error}"))?;
    if author.root != package.name || author.manifest != inputs.manifest {
        return Err(format!(
            "{label}: publisher lock does not identify its current manifest"
        ));
    }
    for dependency in package.requirements.iter().chain(&package.bindings) {
        if dependency.path.is_some() {
            return Err(format!(
                "{label}: published dependency {} uses a workspace path",
                dependency.contract
            ));
        }
        let coordinate = (dependency.package.clone(), dependency.version.clone());
        if !author.dependencies.contains_key(&coordinate) {
            return Err(format!(
                "{label}: publisher lock omits {}@{}",
                coordinate.0, coordinate.1
            ));
        }
    }
    Ok(author)
}

fn source_matches(pin: &ReleasePin, origin: &Origin) -> bool {
    pin.repository == origin.repository && pin.subdir == origin.subdir
}

fn standard_subdir(id: &str) -> Option<String> {
    id.strip_prefix("truss/")
        .map(|path| format!("library/{path}"))
}

fn read_manifest(path: &Path) -> Result<Package, String> {
    parse_package(&read(path)?).map_err(|error| format!("{}: {error}", path.display()))
}

fn read(path: &Path) -> Result<String, String> {
    read_optional(path)?.ok_or_else(|| format!("{}: file not found", path.display()))
}

fn read_optional(path: &Path) -> Result<Option<String>, String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_file() => fs::read_to_string(path)
            .map(Some)
            .map_err(|error| io_error(path, error)),
        Ok(_) => Err(format!("{}: expected a regular file", path.display())),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(io_error(path, error)),
    }
}

fn io_error(path: &Path, error: io::Error) -> String {
    format!("{}: {error}", path.display())
}

fn is_directory(path: &Path) -> Result<bool, String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_dir() => Ok(true),
        Ok(_) => Err(format!("{}: expected a regular directory", path.display())),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(io_error(path, error)),
    }
}

fn checked_directory(base: &Path, suffix: &Path) -> Result<PathBuf, String> {
    let mut path = base.to_owned();
    for part in suffix.components() {
        let std::path::Component::Normal(component) = part else {
            return Err("invalid package store or cache path".into());
        };
        path.push(component);
        is_directory(&path)?;
    }
    Ok(path)
}

fn copy_snapshot(source: &Path, destination: &Path) -> Result<(), String> {
    let mut pending = vec![(source.to_owned(), destination.to_owned())];
    while let Some((source, destination)) = pending.pop() {
        fs::create_dir(&destination).map_err(|error| io_error(&destination, error))?;
        for entry in fs::read_dir(&source).map_err(|error| io_error(&source, error))? {
            let entry = entry.map_err(|error| io_error(&source, error))?;
            let path = entry.path();
            let target = destination.join(entry.file_name());
            let kind = entry.file_type().map_err(|error| io_error(&path, error))?;
            if kind.is_dir() {
                pending.push((path, target));
            } else if kind.is_file() {
                fs::copy(&path, target).map_err(|error| io_error(&path, error))?;
            } else {
                return Err(format!(
                    "{}: expected a regular package file",
                    path.display()
                ));
            }
        }
    }
    Ok(())
}

fn check_id(id: &str) -> Result<(), String> {
    if id.split('/').all(|part| valid_component(part, false)) {
        Ok(())
    } else {
        Err(format!("invalid package ID {id:?}"))
    }
}

fn check_coordinate(id: &str, version: &str) -> Result<(), String> {
    check_id(id)?;
    if valid_component(version, true) {
        Ok(())
    } else {
        Err(format!("invalid release version {version:?} for {id}"))
    }
}

fn check_object(object: &str) -> Result<(), String> {
    if matches!(object.len(), 40 | 64)
        && object
            .bytes()
            .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
    {
        Ok(())
    } else {
        Err("expected a full lowercase Git object ID".into())
    }
}

fn check_subdir(path: &str, allow_root: bool) -> Result<(), String> {
    if allow_root && path == "." {
        return Ok(());
    }
    if path
        .split('/')
        .all(|name| !matches!(name, "" | "." | "..") && !name.eq_ignore_ascii_case(".git"))
        && !path.contains(char::is_control)
    {
        Ok(())
    } else {
        Err(format!("invalid package source path {path:?}"))
    }
}

fn check_repository(repository: &str) -> Result<(), String> {
    if repository.is_empty()
        || repository.starts_with('-')
        || repository.contains(char::is_control)
        || repository.contains("::")
    {
        return Err("invalid Git repository locator".into());
    }
    if let Some((scheme, location)) = repository.split_once("://") {
        if !matches!(scheme, "https" | "http" | "ssh" | "git" | "file") || location.is_empty() {
            return Err("unsupported Git repository locator".into());
        }
        if scheme == "file" && !Path::new(location).is_absolute() {
            return Err("Git file locators require an absolute local path".into());
        }
    }
    Ok(())
}

fn is_local(repository: &str) -> bool {
    local_repository(repository).is_some()
}

fn local_repository(repository: &str) -> Option<&Path> {
    if let Some(path) = repository.strip_prefix("file://") {
        let path = Path::new(path);
        return path.is_absolute().then_some(path);
    }
    if repository.contains("://") || repository.split('/').next()?.contains(':') {
        return None;
    }
    Some(Path::new(repository))
}

fn authorizes(repository: &str, id: &str) -> bool {
    let Some((host, project)) = repository
        .split_once("://")
        .and_then(|(_, rest)| rest.split_once('/'))
        .or_else(|| repository.split_once(':'))
    else {
        return false;
    };
    let host = host
        .rsplit('@')
        .next()
        .expect("host separator")
        .split(':')
        .next()
        .expect("port separator");
    let project = project.trim_matches('/');
    let project = project.strip_suffix(".git").unwrap_or(project);
    let namespace = format!("{host}/{project}");
    id == namespace
        || id
            .strip_prefix(&namespace)
            .is_some_and(|rest| rest.starts_with('/'))
}
