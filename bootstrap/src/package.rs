// Copyright Bret Taylor

use std::{
    collections::{BTreeMap, BTreeSet, btree_map::Entry},
    fmt::Write as _,
    fs,
    path::{Path, PathBuf},
    sync::Arc,
};

use truss::digest::{Digest, sha256};

use crate::{
    elaborate, ir,
    parser::{function_positions, parse_package, parse_source_file},
    syntax::{Constant, Contract, Dependency, Implementation, Package, Record, Source, TaggedEnum},
    target::Target,
    verify,
};

mod package_work;
mod workspace;
use package_work::PackageIdentity;
pub(crate) use package_work::PackageWork;
use workspace::Workspace;

pub const TARGET: &str = Target::DarwinArm64.name();
const NATIVE_LOCK: &str = "truss-bootstrap-native-lock-v1";

pub type Coordinate = (String, String);

#[derive(Clone, Eq, PartialEq)]
pub struct Snapshot {
    pub manifest: String,
    pub sources: BTreeMap<String, String>,
}

pub struct Inputs {
    pub root: PathBuf,
    pub(crate) source_root: PathBuf,
    pub name: String,
    pub lock: String,
    pub(crate) target: Target,
    manifest_id: Digest,
    bindings: Vec<Binding>,
    implemented_contracts: BTreeMap<String, Coordinate>,
    packages: BTreeMap<Coordinate, LocalPackage>,
    dependency_order: BTreeMap<Coordinate, usize>,
    source_ids: BTreeMap<Coordinate, Digest>,
    local_coordinates: BTreeSet<Coordinate>,
}

pub struct Loaded {
    pub client: Arc<Source>,
    root_name: String,
    pub bindings: Vec<LoadedBinding>,
    pub(crate) published_contracts: Vec<PublishedContract>,
    pub source_id: Digest,
    pub lock_id: Digest,
}

pub(crate) struct PublishedContract {
    pub coordinate: Coordinate,
    pub source: Arc<Source>,
    pub manifest_id: Digest,
    pub source_id: Digest,
    pub proof: Arc<[u8]>,
    pub has_dependencies: bool,
}

pub(crate) struct CheckedSources {
    sources: Sources,
    pub source_id: Digest,
    pub lock_id: Digest,
}

impl CheckedSources {
    fn new(sources: Sources, lock_id: Digest) -> Self {
        Self {
            source_id: sources.digest(),
            sources,
            lock_id,
        }
    }
}

pub struct LoadedBinding {
    /// None denotes the build's root package.
    pub declaring: Option<Coordinate>,
    pub contract_scope: Coordinate,
    pub provider_scope: Coordinate,
    pub provider_definition_id: Digest,
    pub contract: Contract,
    pub contract_records: Vec<Record>,
    pub contract_enums: Vec<TaggedEnum>,
    pub contract_constants: Vec<Constant>,
    pub provider: Implementation,
    declares_conformance: bool,
}

impl LoadedBinding {
    pub(crate) fn is_owned(&self) -> bool {
        // The editable root owns its definitions directly. Imported
        // coordinates always have a resolved release version.
        self.provider_scope.1.is_empty()
    }

    pub(crate) fn legacy_frame_threshold(&self) -> Option<u64> {
        // Older providers without a declared conformance dependency use
        // the frame verifier and its historical result representation.
        // Explicit providers need the same typed proof clauses as C2.
        (!self.declares_conformance)
            .then(|| verify::frame_threshold(&self.contract))
            .flatten()
    }
}

struct Binding {
    contract: String,
    requirement: Coordinate,
    provider: Coordinate,
}

struct LocalPackage {
    manifest: String,
    variant: Option<VariantSelection>,
    manifest_id: Digest,
    sources: Sources,
    bindings: Vec<Binding>,
    implemented_contracts: BTreeMap<String, Coordinate>,
    proof: Option<Arc<[u8]>>,
}

pub(crate) struct SelectedManifest {
    pub(crate) package: Package,
    pub(crate) directory: PathBuf,
    manifest: String,
    variant: Option<VariantSelection>,
}

struct VariantSelection {
    selector: String,
    path: String,
}

impl SelectedManifest {
    pub(crate) fn digest(&self) -> Digest {
        manifest_digest(&self.manifest, self.variant.as_ref())
    }
}

struct Sources {
    files: Vec<SourceFile>,
}

struct SourceFile {
    path: PathBuf,
    relative: String,
    text: Arc<str>,
}

#[derive(Clone)]
pub(crate) struct SourceLocation {
    pub path: String,
    pub line: usize,
    pub column: usize,
    pub name_byte: usize,
    pub source: Arc<str>,
}

type SourceLocations = BTreeMap<Option<(String, String)>, BTreeMap<String, SourceLocation>>;

impl Inputs {
    /// The inputs of a portable check. It reads the lock of the installed
    /// target when the package has one, and the ordinary lock otherwise.
    pub fn resolve(root: &Path) -> Result<Self, String> {
        let installed = Target::installed();
        let target = if root.join(installed.lock_name(false)).is_file() {
            installed
        } else {
            Target::DarwinArm64
        };
        Self::resolve_with_overrides(root, &[], target)
    }

    pub(crate) fn resolve_published(root: &Path, target: Target) -> Result<Self, String> {
        Self::resolve_with(root, Workspace::default(), target, |root, coordinate, _| {
            LocalPackage::load(root, coordinate, target)
        })
    }

    pub fn resolve_with_overrides(
        root: &Path,
        overrides: &[(Coordinate, PathBuf)],
        target: Target,
    ) -> Result<Self, String> {
        let root =
            fs::canonicalize(root).map_err(|error| format!("{}: {error}", root.display()))?;
        let workspace = Workspace::open(&root, overrides)?;
        Self::resolve_with(&root, workspace, target, |root, coordinate, workspace| {
            if let Some(path) = workspace.source(coordinate)? {
                LocalPackage::load_directory(&path, coordinate, target, Some(workspace))
            } else {
                LocalPackage::load(root, coordinate, target)
            }
        })
    }

    pub fn is_development(&self) -> bool {
        !self.local_coordinates.is_empty()
    }

    pub fn workspace_lock_path(&self) -> PathBuf {
        self.root.join(self.target.lock_name(self.is_development()))
    }

    pub fn check_saved_workspace_lock(&self) -> Result<(), String> {
        let path = self.workspace_lock_path();
        if read(&path)? == self.lock {
            Ok(())
        } else {
            Err(format!(
                "{}: dependency or manifest pin mismatch; run truss lock to update pins",
                path.display()
            ))
        }
    }

    pub fn resolve_release(
        root: &Path,
        snapshots: BTreeMap<Coordinate, Snapshot>,
        target: Target,
    ) -> Result<Self, String> {
        Ok(Self::resolve_link(root, snapshots, false, target)?.0)
    }

    pub(crate) fn resolve_link(
        root: &Path,
        mut snapshots: BTreeMap<Coordinate, Snapshot>,
        allow_local: bool,
        target: Target,
    ) -> Result<(Self, bool), String> {
        let mut used_local = false;
        let inputs = Self::resolve_with(
            root,
            Workspace::default(),
            target,
            |root, coordinate, _| {
                if let Some(snapshot) = snapshots.remove(coordinate) {
                    LocalPackage::from_snapshot(coordinate, snapshot, target)
                } else if allow_local {
                    used_local = true;
                    LocalPackage::load(root, coordinate, target)
                } else {
                    let (name, version) = coordinate;
                    Err(format!("release is missing package {name}@{version}"))
                }
            },
        )?;
        if !snapshots.is_empty() {
            return Err("release contains unselected packages".into());
        }
        Ok((inputs, used_local))
    }

    fn resolve_with(
        root: &Path,
        workspace: Workspace,
        target: Target,
        load: impl FnMut(&Path, &Coordinate, &mut Workspace) -> Result<LocalPackage, String>,
    ) -> Result<Self, String> {
        let root =
            fs::canonicalize(root).map_err(|error| format!("{}: {error}", root.display()))?;
        let selected = read_selected_manifest(&root, target)?;
        Self::resolve_manifest(root, selected, workspace, target, load)
    }

    pub(crate) fn root_snapshot(&self) -> Result<Snapshot, String> {
        selected_source_snapshot(&self.root, self.target)
    }

    pub(crate) fn load_release_probe(
        probe: &Snapshot,
        packages: &BTreeMap<Coordinate, Snapshot>,
        target: Target,
    ) -> Result<Loaded, String> {
        let label = PathBuf::from("<released heap probe>");
        let (selected, sources) = read_snapshot(&label, probe.clone(), target)?;
        let inputs = Self::resolve_manifest(
            label.clone(),
            selected,
            Workspace::default(),
            target,
            |_, key, _| {
                let snapshot = packages
                    .get(key)
                    .ok_or_else(|| format!("heap probe lacks package {}@{}", key.0, key.1))?;
                LocalPackage::from_snapshot(key, snapshot.clone(), target)
            },
        )?;
        if inputs.packages.len() != packages.len() {
            return Err("heap probe release contains unselected packages".into());
        }
        inputs.load_sources(
            CheckedSources::new(sources, sha256(inputs.lock.as_bytes())),
            None,
        )
    }

    fn resolve_manifest(
        root: PathBuf,
        selected: SelectedManifest,
        mut workspace: Workspace,
        target: Target,
        mut load: impl FnMut(&Path, &Coordinate, &mut Workspace) -> Result<LocalPackage, String>,
    ) -> Result<Self, String> {
        let manifest_id = selected.digest();
        let SelectedManifest {
            package,
            directory: source_root,
            ..
        } = selected;
        if !package
            .name
            .split('/')
            .all(|part| valid_component(part, false))
        {
            return Err("invalid root package name".into());
        }

        let ManifestImports {
            bindings,
            implemented_contracts,
        } = manifest_imports(package.requirements, package.bindings, |path| {
            workspace.direct(&source_root, path)
        })?;
        let ResolvedPackages {
            packages,
            dependency_order,
        } = resolve_packages(
            &root,
            &bindings,
            &implemented_contracts,
            &mut |root, key| load(root, key, &mut workspace),
        )?;
        let local_coordinates = workspace.finish()?;
        let source_ids: BTreeMap<_, _> = packages
            .iter()
            .map(|(coordinate, package)| (coordinate.clone(), package.sources.digest()))
            .collect();
        let name = package.name;
        let mut lock = format!(
            "truss-bootstrap-lock-v2\ntarget {}\npackage {name} {manifest_id}\n",
            target.name()
        );
        let mut pin = |owner: Option<&Coordinate>, binding: &Binding| {
            for (role, coordinate) in [
                ("contract", &binding.requirement),
                ("provider", &binding.provider),
            ] {
                let (id, version) = coordinate;
                let package = &packages[coordinate];
                let source_id = source_ids[coordinate];
                if let Some((owner, owner_version)) = owner {
                    write!(lock, "dependency {owner} {owner_version} ")
                        .expect("writing into a string cannot fail");
                }
                writeln!(
                    lock,
                    "{role} {} {id} {version} {} {source_id}",
                    binding.contract, package.manifest_id
                )
                .expect("writing into a string cannot fail");
            }
        };
        for binding in &bindings {
            pin(None, binding);
        }
        for (coordinate, package) in &packages {
            for binding in &package.bindings {
                pin(Some(coordinate), binding);
            }
        }
        for (owner, contracts) in std::iter::once((None, &implemented_contracts)).chain(
            packages
                .iter()
                .map(|(coordinate, package)| (Some(coordinate), &package.implemented_contracts)),
        ) {
            for (contract, coordinate) in contracts {
                if let Some((id, version)) = owner {
                    write!(lock, "dependency {id} {version} ")
                        .expect("writing into a string cannot fail");
                }
                let (id, version) = coordinate;
                let package = &packages[coordinate];
                let source_id = source_ids[coordinate];
                writeln!(
                    lock,
                    "implemented-contract {contract} {id} {version} {} {source_id}",
                    package.manifest_id
                )
                .expect("writing into a string cannot fail");
            }
        }
        for ((id, version), package) in &packages {
            if let Some(proof) = &package.proof {
                writeln!(lock, "proof {id} {version} {}", sha256(proof))
                    .expect("writing into a string cannot fail");
            }
        }
        Ok(Self {
            root,
            source_root,
            name,
            lock,
            target,
            manifest_id,
            bindings,
            implemented_contracts,
            packages,
            dependency_order,
            source_ids,
            local_coordinates,
        })
    }

    pub(crate) fn provider_dependency_rank(&self, coordinate: &Coordinate) -> usize {
        self.dependency_order[coordinate]
    }

    pub fn snapshots(&self) -> impl Iterator<Item = (&Coordinate, Snapshot)> {
        self.packages.iter().map(|(coordinate, package)| {
            (
                coordinate,
                snapshot(
                    &package.manifest,
                    package.variant.as_ref(),
                    &package.sources,
                ),
            )
        })
    }

    /// Imported premises depend on the required contract snapshots independently
    /// of the provider selection in the caller manifest.
    pub fn caller_contract_id(&self) -> Digest {
        let mut bytes = b"truss-caller-contract-imports-v1\0".to_vec();
        for binding in &self.bindings {
            let (name, version) = &binding.requirement;
            let package = &self.packages[&binding.requirement];
            for field in [&binding.contract, name, version] {
                bytes.extend_from_slice(&(field.len() as u64).to_le_bytes());
                bytes.extend_from_slice(field.as_bytes());
            }
            bytes.extend_from_slice(package.manifest_id.as_bytes());
            bytes.extend_from_slice(package.sources.digest().as_bytes());
        }
        sha256(&bytes)
    }

    pub fn load_checked_lock(&self) -> Result<Loaded, String> {
        self.load_lock(&self.lock, false, None)
    }

    pub(crate) fn load_checked_lock_with_package_work(
        &self,
        package_work: &mut PackageWork,
    ) -> Result<Loaded, String> {
        self.load_lock(&self.lock, false, Some(package_work))
    }

    pub(crate) fn checked_test_sources(
        &self,
        overlay: Option<&Path>,
    ) -> Result<CheckedSources, String> {
        let checked = self.read_lock_inputs(&self.lock, false, overlay.is_some())?;
        let Some(overlay) = overlay else {
            return Ok(checked);
        };
        let mut files: BTreeMap<_, _> = checked
            .sources
            .files
            .into_iter()
            .map(|file| (file.relative.clone(), file))
            .collect();
        for mut file in Sources::collect_files(overlay, false)? {
            if let Entry::Vacant(entry) = files.entry(file.relative.clone()) {
                file.text = read(&file.path)?.into();
                entry.insert(file);
            }
        }
        if files.is_empty() {
            return Err(format!(
                "{}: test package has no .truss source files",
                self.root.display()
            ));
        }
        Ok(CheckedSources::new(
            Sources {
                files: files.into_values().collect(),
            },
            checked.lock_id,
        ))
    }

    pub(crate) fn proof_work_scopes(&self, loaded: &Loaded) -> Vec<Digest> {
        let append_snapshot = |input: &mut Vec<u8>, scope: &Coordinate| {
            key_field(input, &scope.0);
            key_field(input, &scope.1);
            input.extend_from_slice(self.packages[scope].manifest_id.as_bytes());
            input.extend_from_slice(self.source_ids[scope].as_bytes());
        };
        let public_scopes: BTreeSet<_> = loaded
            .bindings
            .iter()
            .map(|binding| &binding.contract_scope)
            .collect();
        let mut public = b"truss-c0-proof-work-scope-v2\0".to_vec();
        key_field(&mut public, env!("TRUSS_BOOTSTRAP_FINGERPRINT"));
        key_field(&mut public, self.target.name());
        public.extend_from_slice(&(public_scopes.len() as u64).to_le_bytes());
        for scope in public_scopes {
            append_snapshot(&mut public, scope);
        }
        let public = sha256(&public);
        let mut caller = public.as_bytes().to_vec();
        caller.push(0);
        key_field(&mut caller, &self.name);
        // The rebuilt caller looks up each affine obligation separately and
        // replays it against current premises. Editing one body therefore
        // need not discard certificates for the other bodies.
        for binding in &self.bindings {
            key_field(&mut caller, &binding.contract);
            key_field(&mut caller, &binding.requirement.0);
            key_field(&mut caller, &binding.requirement.1);
        }

        let mut scopes = vec![sha256(&caller)];
        for binding in &loaded.bindings {
            let mut input = public.as_bytes().to_vec();
            input.push(1);
            key_field(&mut input, &binding.contract.name);
            key_field(&mut input, &binding.contract_scope.0);
            key_field(&mut input, &binding.contract_scope.1);
            if binding.is_owned() {
                input.extend_from_slice(binding.provider_definition_id.as_bytes());
            } else {
                append_snapshot(&mut input, &binding.provider_scope);
            }
            scopes.push(sha256(&input));
        }
        scopes
    }

    /// Source identity for one provider binding, excluding the consuming root.
    /// Publisher and consumer resolve the same contract and implementation
    /// closure before comparing this subject.
    pub(crate) fn provider_subject(&self, binding: &LoadedBinding) -> Digest {
        let mut pending = vec![&binding.contract_scope, &binding.provider_scope];
        let mut dependencies = BTreeSet::new();
        while let Some(coordinate) = pending.pop() {
            if dependencies.insert(coordinate) {
                pending.extend(
                    self.packages[coordinate]
                        .bindings
                        .iter()
                        .flat_map(|binding| [&binding.requirement, &binding.provider]),
                );
            }
        }

        let mut subject = b"truss-source-provider-subject-v1\0".to_vec();
        for field in [
            self.target.name(),
            &binding.contract.name,
            &binding.contract_scope.0,
            &binding.contract_scope.1,
            &binding.provider_scope.0,
            &binding.provider_scope.1,
        ] {
            key_field(&mut subject, field);
        }
        subject.extend_from_slice(&(dependencies.len() as u64).to_le_bytes());
        for coordinate in dependencies {
            key_field(&mut subject, &coordinate.0);
            key_field(&mut subject, &coordinate.1);
            subject.extend_from_slice(self.packages[coordinate].manifest_id.as_bytes());
            subject.extend_from_slice(self.packages[coordinate].sources.digest().as_bytes());
        }
        sha256(&subject)
    }

    pub(crate) fn function_locations(
        &self,
        loaded: &Loaded,
        program: &ir::Program,
        ids: impl IntoIterator<Item = usize>,
    ) -> Result<BTreeMap<usize, SourceLocation>, String> {
        let root_sources = Sources::load(&self.source_root)?;
        if root_sources.digest() != loaded.source_id {
            return Err("package sources changed during symbolization".into());
        }
        let root = root_sources.function_locations("")?;
        let mut providers = BTreeMap::new();
        let mut locations = BTreeMap::new();
        for id in ids {
            let function = &program.functions[id];
            let (scope, declarations) = if let Some(index) = function.representation_scope {
                let binding = &loaded.bindings[index];
                let (package, version) = &binding.provider_scope;
                let declarations = match providers.entry(&binding.provider_scope) {
                    Entry::Occupied(existing) => existing.into_mut(),
                    Entry::Vacant(new) => new.insert(
                        self.packages[&binding.provider_scope]
                            .sources
                            .function_locations(&format!("packages/{package}/{version}/"))?,
                    ),
                };
                (
                    Some((
                        binding.provider.name.clone(),
                        binding.provider.contract.clone(),
                    )),
                    &*declarations,
                )
            } else {
                (None, &root)
            };
            let template = function.name.split('<').next().unwrap();
            let location = declarations
                .get(&scope)
                .and_then(|functions| functions.get(template))
                .ok_or_else(|| format!("missing approved declaration for {}", function.name))?;
            locations.insert(id, location.clone());
        }
        Ok(locations)
    }

    pub fn native_lock(&self, realizations: &BTreeSet<String>) -> String {
        let mut lock = format!("{NATIVE_LOCK}\n");
        for realization in realizations {
            writeln!(lock, "realization {realization}").expect("write to string");
        }
        lock.push_str(&self.lock);
        lock
    }

    pub fn load_checked_native_lock(
        &self,
        realizations: &BTreeSet<String>,
    ) -> Result<Loaded, String> {
        self.load_lock(&self.native_lock(realizations), true, None)
    }

    pub fn approved_realizations(root: &Path, target: Target) -> Result<BTreeSet<String>, String> {
        let name = target.lock_name(false);
        let lock = read(&root.join(name))?;
        let mut lines = lock.lines();
        if lines.next() != Some(NATIVE_LOCK) {
            return Err(format!(
                "{name} has no approved native realizations; run truss lock-providers"
            ));
        }
        let mut pins = BTreeSet::new();
        for pin in lines.map_while(|line| line.strip_prefix("realization ")) {
            if !pins.insert(pin.to_owned()) {
                return Err(format!("{name} repeats a native realization"));
            }
        }
        if pins.is_empty() {
            return Err(format!("{name} has no approved native realizations"));
        }
        Ok(pins)
    }

    /// Materialize the approved source graph in a private compiler workspace.
    /// The C1 caller object uses the ordinary source lock for this workspace.
    pub fn stage_caller(&self, destination: &Path) -> Result<(), String> {
        self.root_snapshot()?.write_to(destination)?;
        write_file(&destination.join(self.target.lock_name(false)), &self.lock)?;
        self.stage_dependencies(destination)
    }

    pub(crate) fn stage_dependencies(&self, destination: &Path) -> Result<(), String> {
        for ((name, version), package) in &self.packages {
            let root = destination.join("packages").join(name).join(version);
            let directory = if let Some(variant) = &package.variant {
                write_file(&root.join("package.truss"), &variant.selector)?;
                root.join(&variant.path)
            } else {
                root
            };
            write_file(&directory.join("package.truss"), &package.manifest)?;
            package.sources.write_to(&directory)?;
            if let Some(proof) = &package.proof {
                crate::native::atomic_write(&directory.join("package.proof"), proof)?;
            }
        }
        Ok(())
    }

    pub(crate) fn published_provider_proof(
        &self,
        binding: &LoadedBinding,
    ) -> Option<Option<&[u8]>> {
        let package = self.packages.get(&binding.provider_scope)?;
        package
            .implemented_contracts
            .contains_key(&binding.contract.name)
            .then_some(package.proof.as_deref())
    }

    fn load_lock(
        &self,
        expected: &str,
        native: bool,
        package_work: Option<&mut PackageWork>,
    ) -> Result<Loaded, String> {
        self.load_sources(
            self.read_lock_inputs(expected, native, false)?,
            package_work,
        )
    }

    fn read_lock_inputs(
        &self,
        expected: &str,
        native: bool,
        allow_empty: bool,
    ) -> Result<CheckedSources, String> {
        if self.is_development() && !native {
            self.check_workspace_release_pins()?;
            let sources = if allow_empty {
                Sources {
                    files: Sources::load_files(&self.source_root)?,
                }
            } else {
                Sources::load(&self.source_root)?
            };
            return Ok(CheckedSources::new(sources, sha256(self.lock.as_bytes())));
        }
        let lock_path = self.root.join(self.target.lock_name(false));
        let command = if native { "lock-providers" } else { "lock" };
        let command = match self.target {
            Target::DarwinArm64 => command.to_owned(),
            Target::LinuxArm64 | Target::LinuxAmd64 | Target::DarwinAmd64 => {
                format!("{command} --target {}", self.target.name())
            }
        };
        let actual_lock =
            read(&lock_path).map_err(|error| format!("{error}; run truss {command}"))?;
        if actual_lock != expected {
            for line in actual_lock
                .lines()
                .filter_map(|line| line.strip_prefix("proof "))
            {
                let mut fields = line.split_ascii_whitespace();
                let (Some(id), Some(version), Some(digest), None) =
                    (fields.next(), fields.next(), fields.next(), fields.next())
                else {
                    continue;
                };
                if let Some(package) = self.packages.get(&(id.to_owned(), version.to_owned())) {
                    let proof = package.proof.as_deref().ok_or_else(|| {
                        format!("{id}@{version}/package.proof: missing locked evidence")
                    })?;
                    if sha256(proof).to_string() != digest {
                        return Err(format!(
                            "{id}@{version}/package.proof: evidence pin mismatch"
                        ));
                    }
                }
            }
            let subjects = if native {
                "dependency, manifest, or realization"
            } else {
                "dependency or manifest"
            };
            return Err(format!(
                "{}: {subjects} pin mismatch; run truss {command} to update pins",
                lock_path.display()
            ));
        }
        let sources = if allow_empty {
            Sources {
                files: Sources::load_files(&self.source_root)?,
            }
        } else {
            Sources::load(&self.source_root)?
        };
        Ok(CheckedSources::new(sources, sha256(actual_lock.as_bytes())))
    }

    fn check_workspace_release_pins(&self) -> Result<(), String> {
        let approvals = [
            fs::read_to_string(self.root.join(self.target.lock_name(false))).unwrap_or_default(),
            fs::read_to_string(self.workspace_lock_path()).unwrap_or_default(),
        ];
        for (coordinate, package) in self
            .packages
            .iter()
            .filter(|(coordinate, _)| !self.local_coordinates.contains(*coordinate))
        {
            let (id, version) = coordinate;
            let manifest_digest = package.manifest_id.to_string();
            let source_digest = self.source_ids[coordinate].to_string();
            let proof_digest = package
                .proof
                .as_deref()
                .map(|proof| sha256(proof).to_string());
            if !approvals.iter().any(|lock| {
                let mut has_source = false;
                let mut locked_proof = None;
                for line in lock.lines() {
                    let words: Vec<_> = line.split_ascii_whitespace().collect();
                    if let ["proof", package, release, digest] = words.as_slice()
                        && *package == id
                        && *release == version
                    {
                        locked_proof = Some(*digest);
                    }
                    if let [.., kind, _, package, release, manifest, source] = words.as_slice()
                        && matches!(*kind, "contract" | "provider" | "implemented-contract")
                        && *package == id
                        && *release == version
                        && *manifest == manifest_digest
                        && *source == source_digest
                    {
                        has_source = true;
                    }
                }
                has_source && locked_proof == proof_digest.as_deref()
            }) {
                return Err(format!(
                    "workspace dependency {id}@{version} pin mismatch; run truss lock to update pins"
                ));
            }
        }
        Ok(())
    }

    fn bindings_in_graph(&self) -> impl Iterator<Item = (Option<&Coordinate>, &Binding)> {
        let direct = self.bindings.iter().map(|binding| (None, binding));
        let transitive = self.packages.iter().flat_map(|(coordinate, package)| {
            package
                .bindings
                .iter()
                .map(move |binding| (Some(coordinate), binding))
        });
        direct.chain(transitive)
    }

    pub(crate) fn load_sources(
        &self,
        checked_sources: CheckedSources,
        package_work: Option<&mut PackageWork>,
    ) -> Result<Loaded, String> {
        let CheckedSources {
            sources,
            source_id,
            lock_id,
        } = checked_sources;
        let mut work = package_work.map(|package_work| (package_work, PackageWork::scope(self)));
        let mut parse = |source: &Sources, prefix: &str, manifest, sources| {
            if let Some((package_work, public_scope)) = &mut work {
                package_work.parse(
                    PackageIdentity {
                        manifest,
                        sources,
                        public_scope: *public_scope,
                    },
                    source,
                    prefix,
                )
            } else {
                source.parse(prefix).map(Arc::new)
            }
        };
        let dependency_sources = self
            .packages
            .iter()
            .map(|(coordinate, package)| {
                let (name, version) = coordinate;
                let prefix = format!("packages/{name}/{version}/");
                let source = parse(
                    &package.sources,
                    &prefix,
                    package.manifest_id,
                    self.source_ids[coordinate],
                )?;
                Ok((coordinate, source))
            })
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        let mut contract_coordinates = BTreeSet::new();
        let mut bindings: Vec<_> = self
            .bindings_in_graph()
            .map(|(declaring, binding)| {
                let conformance = self.packages[&binding.provider]
                    .implemented_contracts
                    .get(&binding.contract);
                if let Some(required) = conformance
                    && required != &binding.requirement
                {
                    return Err(format!(
                        "{}@{} implements {} from {}@{}, but the binding selects {}@{}",
                        binding.provider.0,
                        binding.provider.1,
                        binding.contract,
                        required.0,
                        required.1,
                        binding.requirement.0,
                        binding.requirement.1
                    ));
                }
                let (contract, provider) =
                    binding.select(&dependency_sources).map_err(|error| {
                        if let Some((id, version)) = declaring {
                            format!("{id}@{version}: {error}")
                        } else {
                            error
                        }
                    })?;
                let contract_source = &dependency_sources[&binding.requirement];
                contract_coordinates.insert(&binding.requirement);
                let mut provider_bytes = [0; 128];
                provider_bytes[..32]
                    .copy_from_slice(self.packages[&binding.requirement].manifest_id.as_bytes());
                provider_bytes[32..64]
                    .copy_from_slice(self.source_ids[&binding.requirement].as_bytes());
                provider_bytes[64..96]
                    .copy_from_slice(self.packages[&binding.provider].manifest_id.as_bytes());
                provider_bytes[96..].copy_from_slice(self.source_ids[&binding.provider].as_bytes());
                Ok(LoadedBinding {
                    provider_definition_id: sha256(&provider_bytes),
                    declaring: declaring.cloned(),
                    contract_scope: binding.requirement.clone(),
                    provider_scope: binding.provider.clone(),
                    contract: contract.clone(),
                    contract_records: contract_source.records.clone(),
                    contract_enums: contract_source.tagged_enums.clone(),
                    contract_constants: contract_source.constants.clone(),
                    provider: provider.clone(),
                    declares_conformance: conformance.is_some(),
                })
            })
            .collect::<Result<Vec<_>, String>>()?;

        for (coordinate, package) in &self.packages {
            let source = &dependency_sources[coordinate];
            for (name, contract_scope) in &package.implemented_contracts {
                select_contract(&dependency_sources[contract_scope], contract_scope, name)?;
                select_implementation(source, coordinate, name)?;
                contract_coordinates.insert(contract_scope);
            }
        }

        let client = parse(&sources, "", self.manifest_id, source_id)?;
        let owner = (self.name.clone(), String::new());
        for (name, contract_scope) in &self.implemented_contracts {
            let contract_source = &dependency_sources[contract_scope];
            let contract = select_contract(contract_source, contract_scope, name)?;
            let provider = select_implementation(&client, &owner, name)?;
            contract_coordinates.insert(contract_scope);
            let mut definition = [0; 128];
            definition[..32].copy_from_slice(self.packages[contract_scope].manifest_id.as_bytes());
            definition[32..64]
                .copy_from_slice(self.packages[contract_scope].sources.digest().as_bytes());
            definition[64..96].copy_from_slice(self.manifest_id.as_bytes());
            definition[96..].copy_from_slice(source_id.as_bytes());
            bindings.push(LoadedBinding {
                declaring: None,
                contract_scope: contract_scope.clone(),
                provider_scope: owner.clone(),
                provider_definition_id: sha256(&definition),
                contract: contract.clone(),
                contract_records: contract_source.records.clone(),
                contract_enums: contract_source.tagged_enums.clone(),
                contract_constants: contract_source.constants.clone(),
                provider: provider.clone(),
                declares_conformance: true,
            });
        }
        if client
            .implementations
            .iter()
            .any(|provider| !self.implemented_contracts.contains_key(&provider.contract))
        {
            return Err("root provider must require the contract it implements".into());
        }

        let published_contracts = contract_coordinates
            .into_iter()
            .filter_map(|coordinate| {
                let package = &self.packages[coordinate];
                Some(PublishedContract {
                    coordinate: coordinate.clone(),
                    source: Arc::clone(&dependency_sources[coordinate]),
                    manifest_id: package.manifest_id,
                    source_id: self.source_ids[coordinate],
                    proof: Arc::clone(package.proof.as_ref()?),
                    has_dependencies: !package.bindings.is_empty()
                        || !package.implemented_contracts.is_empty(),
                })
            })
            .collect();
        Ok(Loaded {
            client,
            root_name: self.name.clone(),
            bindings,
            published_contracts,
            source_id,
            lock_id,
        })
    }
}

fn key_field(bytes: &mut Vec<u8>, value: &str) {
    bytes.extend_from_slice(&(value.len() as u64).to_le_bytes());
    bytes.extend_from_slice(value.as_bytes());
}

impl Loaded {
    pub fn elaborate(&self) -> Result<ir::Program, String> {
        self.elaborate_with_steps(None, true).map_err(Into::into)
    }

    pub(crate) fn elaborate_for_proof(&self) -> Result<ir::Program, String> {
        self.elaborate_with_steps(None, false).map_err(Into::into)
    }

    pub fn elaborate_diagnostic(
        &self,
        executable: bool,
    ) -> Result<ir::Program, crate::diagnostic::Diagnostic> {
        self.elaborate_with_steps(None, executable)
            .map_err(elaborate::Error::diagnostic)
    }

    pub(crate) fn elaborate_caller(&self) -> Result<(ir::Program, Vec<u8>), String> {
        let steps = crate::caller_derivation::Trace::new(&self.bindings);
        let program = self.elaborate_with_steps(Some(&steps), true)?;
        Ok((program, steps.encode()))
    }

    fn elaborate_with_steps(
        &self,
        caller_steps: Option<&crate::caller_derivation::Trace<'_>>,
        executable: bool,
    ) -> Result<ir::Program, elaborate::Error> {
        self.elaborate_client(&self.client, caller_steps, executable)
    }

    pub(crate) fn elaborate_declaration_dependencies(
        &self,
    ) -> Result<ir::Program, elaborate::Error> {
        self.elaborate_client(&Source::default(), None, false)
    }

    fn elaborate_client(
        &self,
        client: &Source,
        caller_steps: Option<&crate::caller_derivation::Trace<'_>>,
        executable: bool,
    ) -> Result<ir::Program, elaborate::Error> {
        let mut bindings = Vec::new();
        for binding in &self.bindings {
            let frame_threshold = binding.legacy_frame_threshold();
            if frame_threshold.is_some() {
                verify::verify_provider(&binding.contract, &binding.provider)
                    .map_err(|error| format!("source verification failed: {error}"))?;
            }
            bindings.push(elaborate::Binding {
                contract: &binding.contract,
                contract_records: &binding.contract_records,
                contract_enums: &binding.contract_enums,
                contract_constants: &binding.contract_constants,
                provider: &binding.provider,
                frame_threshold,
                declaring: binding.declaring.as_ref(),
                contract_scope: &binding.contract_scope,
                provider_scope: &binding.provider_scope,
                provider_definition_id: binding.provider_definition_id,
            });
        }
        let client_source_verified = if let [binding] = bindings.as_slice() {
            binding.frame_threshold.is_some()
                && verify::verify_clients(binding.contract, &client.functions).is_ok()
        } else {
            false
        };
        elaborate::elaborate_package(
            client,
            &bindings,
            client_source_verified,
            Some((&self.root_name, self.source_id)),
            caller_steps,
            executable,
        )
    }
}

impl Binding {
    fn select<'a>(
        &self,
        dependency_sources: &'a BTreeMap<&Coordinate, Arc<Source>>,
    ) -> Result<(&'a Contract, &'a Implementation), String> {
        let contract_source = &dependency_sources[&self.requirement];
        let provider_source = &dependency_sources[&self.provider];
        Ok((
            select_contract(contract_source, &self.requirement, &self.contract)?,
            select_implementation(provider_source, &self.provider, &self.contract)?,
        ))
    }
}

fn select_contract<'a>(
    source: &'a Source,
    coordinate: &Coordinate,
    name: &str,
) -> Result<&'a Contract, String> {
    unique(
        source
            .contracts
            .iter()
            .filter(|contract| contract.name == name),
        coordinate,
        name,
        "contract",
    )
}

fn select_implementation<'a>(
    source: &'a Source,
    coordinate: &Coordinate,
    name: &str,
) -> Result<&'a Implementation, String> {
    unique(
        source
            .implementations
            .iter()
            .filter(|provider| provider.contract == name),
        coordinate,
        name,
        "implementation",
    )
}

struct ResolvedPackages {
    packages: BTreeMap<Coordinate, LocalPackage>,
    dependency_order: BTreeMap<Coordinate, usize>,
}

fn resolve_packages(
    root: &Path,
    bindings: &[Binding],
    implemented_contracts: &BTreeMap<String, Coordinate>,
    load: &mut impl FnMut(&Path, &Coordinate) -> Result<LocalPackage, String>,
) -> Result<ResolvedPackages, String> {
    enum Visit {
        Enter(Coordinate),
        Exit,
    }

    let edges =
        |bindings: &[Binding], implementations: &BTreeMap<String, Coordinate>| -> Vec<Visit> {
            bindings
                .iter()
                .rev()
                .flat_map(|binding| [&binding.provider, &binding.requirement])
                .chain(implementations.values().rev())
                .map(|coordinate| Visit::Enter(coordinate.clone()))
                .collect()
        };

    let mut pending = edges(bindings, implemented_contracts);
    let mut packages = BTreeMap::new();
    let mut dependency_order = BTreeMap::new();
    let mut ancestors = Vec::<Coordinate>::new();
    let mut active = BTreeSet::new();
    while let Some(visit) = pending.pop() {
        let coordinate = match visit {
            Visit::Enter(coordinate) => coordinate,
            Visit::Exit => {
                let coordinate = ancestors.pop().expect("matching package visit");
                active.remove(&coordinate);
                dependency_order.insert(coordinate, dependency_order.len());
                continue;
            }
        };
        if active.contains(&coordinate) {
            let cycle = ancestors
                .iter()
                .skip_while(|ancestor| **ancestor != coordinate)
                .chain(std::iter::once(&coordinate))
                .map(|(id, version)| format!("{id}@{version}"))
                .collect::<Vec<_>>()
                .join(" -> ");
            return Err(format!("package dependency cycle: {cycle}"));
        }
        if let Entry::Vacant(entry) = packages.entry(coordinate.clone()) {
            let package = load(root, &coordinate)?;
            active.insert(coordinate.clone());
            ancestors.push(coordinate);
            pending.push(Visit::Exit);
            pending.extend(edges(&package.bindings, &package.implemented_contracts));
            entry.insert(package);
        }
    }
    Ok(ResolvedPackages {
        packages,
        dependency_order,
    })
}

struct ManifestImports {
    bindings: Vec<Binding>,
    implemented_contracts: BTreeMap<String, Coordinate>,
}

fn manifest_imports(
    requirements: Vec<Dependency>,
    bindings: Vec<Dependency>,
    mut local: impl FnMut(&str) -> Result<Coordinate, String>,
) -> Result<ManifestImports, String> {
    let requirements = coordinates(requirements, "requirement", &mut local)?;
    let mut providers = coordinates(bindings, "provider binding", &mut local)?;
    let mut result = Vec::new();
    let mut implemented_contracts = BTreeMap::new();
    for (contract, requirement) in requirements {
        if let Some(provider) = providers.remove(&contract) {
            result.push(Binding {
                contract,
                requirement,
                provider,
            });
        } else {
            implemented_contracts.insert(contract, requirement);
        }
    }
    if let Some((contract, _)) = providers.first_key_value() {
        return Err(format!(
            "provider binding for {contract} has no corresponding requirement"
        ));
    }
    Ok(ManifestImports {
        bindings: result,
        implemented_contracts,
    })
}

fn coordinates(
    dependencies: Vec<Dependency>,
    role: &str,
    local: &mut impl FnMut(&str) -> Result<Coordinate, String>,
) -> Result<BTreeMap<String, Coordinate>, String> {
    let mut result = BTreeMap::new();
    for dependency in dependencies {
        let coordinate = if let Some(path) = dependency.path {
            local(&path)?
        } else {
            if !dependency
                .package
                .split('/')
                .all(|part| valid_component(part, false))
                || !valid_component(&dependency.version, true)
            {
                return Err(format!(
                    "invalid local package or version: {}/{}",
                    dependency.package, dependency.version
                ));
            }
            (dependency.package, dependency.version)
        };
        if result
            .insert(dependency.contract.clone(), coordinate)
            .is_some()
        {
            return Err(format!("duplicate {role} for {}", dependency.contract));
        }
    }
    Ok(result)
}

fn unique<'a, T>(
    mut declarations: impl Iterator<Item = &'a T>,
    coordinate: &Coordinate,
    contract: &str,
    kind: &str,
) -> Result<&'a T, String> {
    let (package, version) = coordinate;
    let first = declarations
        .next()
        .ok_or_else(|| format!("{package}@{version}: missing {kind} for {contract}"))?;
    if declarations.next().is_some() {
        return Err(format!(
            "{package}@{version}: ambiguous {kind} for {contract}"
        ));
    }
    Ok(first)
}

impl LocalPackage {
    fn load(root: &Path, coordinate: &Coordinate, target: Target) -> Result<Self, String> {
        let (id, version) = coordinate;
        let mut directory = root.to_path_buf();
        for part in std::iter::once("packages")
            .chain(id.split('/'))
            .chain(std::iter::once(version.as_str()))
        {
            directory.push(part);
            let metadata = fs::symlink_metadata(&directory)
                .map_err(|error| format!("{}: {error}", directory.display()))?;
            if !metadata.is_dir() {
                return Err(format!(
                    "{}: expected a package directory",
                    directory.display()
                ));
            }
        }
        Self::load_directory(&directory, coordinate, target, None)
    }

    fn load_directory(
        directory: &Path,
        (id, _): &Coordinate,
        target: Target,
        mut workspace: Option<&mut Workspace>,
    ) -> Result<Self, String> {
        let manifest = read_selected_manifest(directory, target)?;
        let directory = manifest.directory.clone();
        let sources = Sources::load(&directory)?;
        let mut package =
            Self::from_manifest(id, manifest, sources, |path| match &mut workspace {
                Some(workspace) => workspace.direct(&directory, path),
                None => Err("published packages cannot use workspace paths".into()),
            })?;
        let proof = directory.join("package.proof");
        package.proof = crate::package_proof::read_evidence(&proof)
            .map_err(|error| format!("{}: {error}", proof.display()))?
            .map(Arc::from);
        Ok(package)
    }

    fn from_snapshot(
        (id, version): &Coordinate,
        snapshot: Snapshot,
        target: Target,
    ) -> Result<Self, String> {
        let label = PathBuf::from(format!("release:{id}@{version}"));
        let (manifest, sources) = read_snapshot(&label, snapshot, target)?;
        Self::from_manifest(id, manifest, sources, |_| {
            Err("published packages cannot use workspace paths".into())
        })
    }

    fn from_manifest(
        id: &str,
        selected: SelectedManifest,
        sources: Sources,
        local: impl FnMut(&str) -> Result<Coordinate, String>,
    ) -> Result<Self, String> {
        let manifest_id = selected.digest();
        let SelectedManifest {
            package,
            directory,
            manifest,
            variant,
        } = selected;
        if package.name != *id {
            return Err(format!(
                "{}: expected a package named {id}",
                directory.display()
            ));
        }
        let ManifestImports {
            bindings,
            implemented_contracts,
        } = manifest_imports(package.requirements, package.bindings, local)
            .map_err(|error| format!("{}: {error}", directory.display()))?;
        Ok(Self {
            manifest_id,
            manifest,
            variant,
            sources,
            bindings,
            implemented_contracts,
            proof: None,
        })
    }
}

impl Sources {
    fn write_to(&self, destination: &Path) -> Result<(), String> {
        for file in &self.files {
            write_file(&destination.join(&file.relative), &file.text)?;
        }
        Ok(())
    }

    fn from_snapshot(label: &Path, snapshot: BTreeMap<String, String>) -> Result<Self, String> {
        if snapshot.is_empty() {
            return Err(format!(
                "{}: package has no .truss source files",
                label.display()
            ));
        }
        let mut files = Vec::with_capacity(snapshot.len());
        for (relative, text) in snapshot {
            if !relative.ends_with(".truss")
                || relative
                    .split('/')
                    .any(|part| part.is_empty() || part.starts_with('.'))
                || relative.rsplit('/').next() == Some("package.truss")
                || relative.starts_with("build/")
                || relative.starts_with("packages/")
            {
                return Err(format!("invalid release source path {relative:?}"));
            }
            files.push(SourceFile {
                path: label.join(&relative),
                relative,
                text: text.into(),
            });
        }
        Ok(Self { files })
    }

    fn load(root: &Path) -> Result<Self, String> {
        let files = Self::load_files(root)?;
        if files.is_empty() {
            return Err(format!(
                "{}: package has no .truss source files",
                root.display()
            ));
        }
        Ok(Self { files })
    }

    fn load_files(root: &Path) -> Result<Vec<SourceFile>, String> {
        let mut files = Self::collect_files(root, true)?;
        for file in &mut files {
            file.text = read(&file.path)?.into();
        }
        Ok(files)
    }

    fn collect_files(root: &Path, complete: bool) -> Result<Vec<SourceFile>, String> {
        let mut directories = vec![root.to_path_buf()];
        let mut files = Vec::new();
        while let Some(directory) = directories.pop() {
            for entry in fs::read_dir(&directory)
                .map_err(|error| format!("{}: {error}", directory.display()))?
            {
                let entry = entry.map_err(|error| format!("{}: {error}", directory.display()))?;
                let name = entry.file_name();
                if name == "package.truss"
                    || (!complete && name == "main.truss")
                    || name.to_str().is_some_and(|name| name.starts_with('.'))
                    || (directory == root && (name == "build" || name == "packages"))
                {
                    continue;
                }
                let path = entry.path();
                let kind = entry
                    .file_type()
                    .map_err(|error| format!("{}: {error}", path.display()))?;
                if kind.is_dir() {
                    if !complete {
                        continue;
                    }
                    let nested_manifest = path.join("package.truss");
                    match fs::symlink_metadata(&nested_manifest) {
                        Ok(_) => {}
                        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                            directories.push(path)
                        }
                        Err(error) => {
                            return Err(format!("{}: {error}", nested_manifest.display()));
                        }
                    }
                } else if path
                    .extension()
                    .is_some_and(|extension| extension == "truss")
                {
                    if !kind.is_file() {
                        return Err(format!("{}: expected a regular file", path.display()));
                    }
                    let relative = path
                        .strip_prefix(root)
                        .expect("descendant path")
                        .iter()
                        .map(|component| component.to_str())
                        .collect::<Option<Vec<_>>>()
                        .ok_or_else(|| format!("{}: source path is not UTF-8", path.display()))?
                        .join("/");
                    files.push(SourceFile {
                        path,
                        relative,
                        text: Arc::from(""),
                    });
                }
            }
        }
        files.sort_unstable_by(|first, second| first.relative.cmp(&second.relative));
        Ok(files)
    }

    fn parse(&self, prefix: &str) -> Result<Source, String> {
        let mut merged = Source::default();
        for file in &self.files {
            let source = parse_source_file(format!("{prefix}{}", file.relative), file.text.clone())
                .map_err(|error| format!("{}: {error}", file.path.display()))?;
            merged.contracts.extend(source.contracts);
            merged.implementations.extend(source.implementations);
            merged.functions.extend(source.functions);
            merged.externals.extend(source.externals);
            merged.constants.extend(source.constants);
            merged.records.extend(source.records);
            merged.tagged_enums.extend(source.tagged_enums);
        }
        Ok(merged)
    }

    fn function_locations(&self, prefix: &str) -> Result<SourceLocations, String> {
        let mut locations = SourceLocations::new();
        for file in &self.files {
            let positions = function_positions(&file.text)
                .map_err(|error| format!("{}: {error}", file.path.display()))?;
            for position in positions {
                let path = format!("{prefix}{}", file.relative);
                let functions = locations.entry(position.implementation).or_default();
                let entry = functions.entry(position.name);
                match entry {
                    Entry::Vacant(entry) => {
                        entry.insert(SourceLocation {
                            path,
                            line: position.line,
                            column: position.column,
                            name_byte: position.name_byte,
                            source: Arc::clone(&file.text),
                        });
                    }
                    Entry::Occupied(entry) => {
                        return Err(format!("{path}: ambiguous declaration for {}", entry.key()));
                    }
                }
            }
        }
        Ok(locations)
    }

    fn digest(&self) -> Digest {
        let mut input = b"truss-source-snapshot-v1\0".to_vec();
        for file in &self.files {
            for part in [file.relative.as_bytes(), file.text.as_bytes()] {
                input.extend_from_slice(&(part.len() as u64).to_le_bytes());
                input.extend_from_slice(part);
            }
        }
        sha256(&input)
    }
}

pub(crate) fn valid_component(value: &str, version: bool) -> bool {
    value
        .as_bytes()
        .first()
        .is_some_and(u8::is_ascii_alphanumeric)
        && value.bytes().all(|byte| {
            byte.is_ascii_alphanumeric()
                || matches!(byte, b'.' | b'-' | b'_')
                || (version && byte == b'+')
        })
}

fn read_manifest(path: &Path) -> Result<(Package, String), String> {
    let text = read(path)?;
    let manifest = parse_package(&text).map_err(|error| format!("{}: {error}", path.display()))?;
    Ok((manifest, text))
}

pub(crate) fn read_selected_manifest(
    root: &Path,
    target: Target,
) -> Result<SelectedManifest, String> {
    let (selector, text) = read_manifest(&root.join("package.truss"))?;
    let Some(path) = selected_variant(&selector, target)? else {
        return Ok(SelectedManifest {
            package: selector,
            directory: root.to_owned(),
            manifest: text,
            variant: None,
        });
    };
    let path = path.to_owned();
    let directory = checked_variant_directory(root, &path)?;
    let (package, manifest) = read_manifest(&directory.join("package.truss"))?;
    validate_variant_manifest(&selector, &package, &directory)?;
    Ok(SelectedManifest {
        package,
        directory,
        manifest,
        variant: Some(VariantSelection {
            selector: text,
            path,
        }),
    })
}

fn selected_variant(package: &Package, target: Target) -> Result<Option<&str>, String> {
    if package.variants.is_empty() {
        return Ok(None);
    }
    package
        .variants
        .iter()
        .find(|variant| variant.target == target.name())
        .map(|variant| Some(variant.path.as_str()))
        .ok_or_else(|| {
            format!(
                "{} has no package variant for {}",
                package.name,
                target.name()
            )
        })
}

pub(crate) fn checked_variant_directory(root: &Path, path: &str) -> Result<PathBuf, String> {
    let mut directory = root.to_owned();
    for component in Path::new(path).components() {
        directory.push(component);
        let metadata = fs::symlink_metadata(&directory)
            .map_err(|error| format!("{}: {error}", directory.display()))?;
        if !metadata.is_dir() {
            return Err(format!(
                "{}: expected a private variant directory",
                directory.display()
            ));
        }
    }
    Ok(directory)
}

fn validate_variant_manifest(
    selector: &Package,
    package: &Package,
    directory: &Path,
) -> Result<(), String> {
    if package.name != selector.name || !package.variants.is_empty() {
        return Err(format!(
            "{}: private variant must implement package {} directly",
            directory.display(),
            selector.name,
        ));
    }
    Ok(())
}

fn manifest_digest(manifest: &str, variant: Option<&VariantSelection>) -> Digest {
    let leaf = sha256(manifest.as_bytes());
    let Some(variant) = variant else { return leaf };
    let mut bytes = [0; 64];
    bytes[..32].copy_from_slice(sha256(variant.selector.as_bytes()).as_bytes());
    bytes[32..].copy_from_slice(leaf.as_bytes());
    sha256(&bytes)
}

pub(crate) fn in_workspace(root: &Path) -> bool {
    fs::canonicalize(root).is_ok_and(|root| {
        root.ancestors()
            .any(|directory| fs::symlink_metadata(directory.join(workspace::SOURCE_MAP)).is_ok())
    })
}

pub(crate) fn workspace_source_map(root: &Path) -> Result<BTreeMap<Coordinate, PathBuf>, String> {
    let absolute =
        fs::canonicalize(root).map_err(|error| format!("{}: {error}", root.display()))?;
    Workspace::open(&absolute, &[]).map(Workspace::source_map)
}

pub(crate) fn package_snapshot_digests(
    root: &Path,
    expected_id: &str,
    target: Target,
) -> Result<(Digest, Digest, Option<Digest>), String> {
    let selection = read_selected_manifest(root, target)?;
    if selection.package.name != expected_id {
        return Err(format!(
            "{}: expected a package named {expected_id}",
            root.display()
        ));
    }
    let sources = Sources::load(&selection.directory)?;
    let proof = crate::package_proof::read_evidence(&selection.directory.join("package.proof"))?;
    Ok((
        selection.digest(),
        sources.digest(),
        proof.as_deref().map(sha256),
    ))
}

pub(crate) fn source_snapshot(root: &Path) -> Result<Snapshot, String> {
    Ok(Snapshot {
        manifest: read(&root.join("package.truss"))?,
        sources: Sources::load(root)?
            .files
            .into_iter()
            .map(|file| (file.relative, file.text.to_string()))
            .collect(),
    })
}

fn selected_source_snapshot(root: &Path, target: Target) -> Result<Snapshot, String> {
    let selected = read_selected_manifest(root, target)?;
    Ok(snapshot(
        &selected.manifest,
        selected.variant.as_ref(),
        &Sources::load(&selected.directory)?,
    ))
}

fn snapshot(manifest: &str, variant: Option<&VariantSelection>, sources: &Sources) -> Snapshot {
    let mut files = BTreeMap::new();
    let manifest = match variant {
        Some(variant) => {
            files.insert(
                format!("{}/package.truss", variant.path),
                manifest.to_owned(),
            );
            for file in &sources.files {
                files.insert(
                    format!("{}/{}", variant.path, file.relative),
                    file.text.to_string(),
                );
            }
            variant.selector.clone()
        }
        None => {
            for file in &sources.files {
                files.insert(file.relative.clone(), file.text.to_string());
            }
            manifest.to_owned()
        }
    };
    Snapshot {
        manifest,
        sources: files,
    }
}

fn read_snapshot(
    label: &Path,
    mut snapshot: Snapshot,
    target: Target,
) -> Result<(SelectedManifest, Sources), String> {
    let selector = parse_package(&snapshot.manifest)
        .map_err(|error| format!("{}: {error}", label.display()))?;
    let manifest = match selected_variant(&selector, target)? {
        Some(path) => {
            let directory = label.join(path);
            let prefix = format!("{path}/");
            let manifest = snapshot
                .sources
                .remove(&format!("{prefix}package.truss"))
                .ok_or_else(|| {
                    format!(
                        "{}: release is missing its private variant manifest",
                        label.display()
                    )
                })?;
            let package = parse_package(&manifest)
                .map_err(|error| format!("{}: {error}", directory.display()))?;
            validate_variant_manifest(&selector, &package, &directory)?;
            snapshot.sources = snapshot
                .sources
                .into_iter()
                .map(|(path, text)| {
                    path.strip_prefix(&prefix)
                        .map(|relative| (relative.to_owned(), text))
                        .ok_or_else(|| format!("unselected release variant source {path:?}"))
                })
                .collect::<Result<_, _>>()?;
            SelectedManifest {
                package,
                directory,
                manifest,
                variant: Some(VariantSelection {
                    selector: snapshot.manifest,
                    path: path.to_owned(),
                }),
            }
        }
        None => SelectedManifest {
            package: selector,
            directory: label.to_owned(),
            manifest: snapshot.manifest,
            variant: None,
        },
    };
    let sources = Sources::from_snapshot(&manifest.directory, snapshot.sources)?;
    Ok((manifest, sources))
}

impl Snapshot {
    fn write_to(&self, destination: &Path) -> Result<(), String> {
        write_file(&destination.join("package.truss"), &self.manifest)?;
        for (file, source) in &self.sources {
            write_file(&destination.join(file), source)?;
        }
        Ok(())
    }
}

fn read(path: &Path) -> Result<String, String> {
    let metadata =
        fs::symlink_metadata(path).map_err(|error| format!("{}: {error}", path.display()))?;
    if !metadata.is_file() {
        return Err(format!("{}: expected a regular file", path.display()));
    }
    fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))
}

fn write_file(path: &Path, text: &str) -> Result<(), String> {
    let parent = path.parent().ok_or("expected a package file path")?;
    fs::create_dir_all(parent)
        .and_then(|()| fs::write(path, text))
        .map_err(|error| format!("{}: {error}", path.display()))
}

#[cfg(test)]
mod tests {
    use std::{
        process,
        sync::atomic::{AtomicUsize, Ordering},
    };

    use super::*;

    struct Project(PathBuf);

    impl Project {
        fn new() -> Self {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            loop {
                let serial = NEXT.fetch_add(1, Ordering::Relaxed);
                let path =
                    std::env::temp_dir().join(format!("truss-packages-{}-{serial}", process::id()));
                match fs::create_dir(&path) {
                    Ok(()) => return Self(path),
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                    Err(error) => panic!("cannot create project fixture: {error}"),
                }
            }
        }

        fn write(&self, path: &str, text: &str) {
            let path = self.0.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }

        fn resolve(&self) -> Inputs {
            Inputs::resolve(&self.0).unwrap()
        }

        fn lock(&self) -> Inputs {
            let inputs = self.resolve();
            self.write("package.lock", &inputs.lock);
            inputs
        }
    }

    impl Drop for Project {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn frame_lock_remains_byte_compatible() {
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../programs/frame-check");
        let inputs = Inputs::resolve(&fixture).unwrap();
        assert_eq!(inputs.lock, read(&fixture.join("package.lock")).unwrap());
        assert_eq!(inputs.load_checked_lock().unwrap().bindings.len(), 1);
    }

    #[test]
    fn standalone_package_merges_sources_in_relative_path_order() {
        let project = Project::new();
        project.write("package.truss", r#"package "standalone" {}"#);
        project.write("src/z.truss", "function main() -> UInt8 { 0 }");
        project.write("src/a.truss", "function helper() -> UInt8 { 3 }");
        project.write("build/output.truss", "ignored output");
        project.write("child/package.truss", r#"package "child" {}"#);
        project.write("child/source.truss", "ignored child");

        let inputs = project.lock();
        let loaded = inputs.load_checked_lock().unwrap();
        assert!(loaded.bindings.is_empty());
        let names: Vec<_> = loaded
            .client
            .functions
            .iter()
            .map(|f| f.name.as_str())
            .collect();
        assert_eq!(names, ["helper", "main"]);

        project.write("src/z.truss", "function main() -> UInt8 { 1 }");
        let updated = project.resolve();
        assert_eq!(inputs.lock, updated.lock);
        assert_ne!(
            loaded.source_id,
            updated.load_checked_lock().unwrap().source_id
        );
    }

    #[test]
    fn multifile_dependencies_select_declarations_and_pin_snapshot_paths() {
        let project = Project::new();
        project.write(
            "package.truss",
            r#"package "client" {
                requires Second from "pkg/interfaces" version "1.0.0"
                requires First from "pkg/interfaces" version "1.0.0"
                bind First to provider "pkg/providers" version "1.0.0"
                bind Second to provider "pkg/providers" version "1.0.0"
            }"#,
        );
        project.write(
            "main.truss",
            "record ClientOnly { value: Bool }\nfunction main() -> UInt8 { 0 }",
        );
        project.write(
            "packages/pkg/interfaces/1.0.0/package.truss",
            r#"package "pkg/interfaces" {}"#,
        );
        project.write(
            "packages/pkg/interfaces/1.0.0/first.truss",
            "record Shared { value: UInt8 }\ncontract First {}",
        );
        project.write(
            "packages/pkg/interfaces/1.0.0/second.truss",
            "enum Fault { Invalid }\nconst LIMIT: UInt8 = 10\ncontract Second {}",
        );
        project.write(
            "packages/pkg/providers/1.0.0/package.truss",
            r#"package "pkg/providers" {}"#,
        );
        project.write(
            "packages/pkg/providers/1.0.0/providers.truss",
            "implementation SecondProvider of Second {}\nimplementation FirstProvider of First {}",
        );

        let loaded = project.lock().load_checked_lock().unwrap();
        let bindings: Vec<_> = loaded
            .bindings
            .iter()
            .map(|b| (b.contract.name.as_str(), b.provider.name.as_str()))
            .collect();
        assert_eq!(
            bindings,
            [("First", "FirstProvider"), ("Second", "SecondProvider")]
        );
        for binding in &loaded.bindings {
            assert_eq!(binding.contract_records[0].name, "Shared");
            assert_eq!(binding.contract_enums[0].name, "Fault");
            assert_eq!(binding.contract_constants[0].name, "LIMIT");
        }

        let package = project.0.join("packages/pkg/interfaces/1.0.0");
        fs::rename(package.join("first.truss"), package.join("renamed.truss")).unwrap();
        assert!(
            project
                .resolve()
                .load_checked_lock()
                .err()
                .unwrap()
                .contains("pin mismatch")
        );

        project.write(
            "packages/pkg/interfaces/1.0.0/duplicate.truss",
            "contract First {}",
        );
        assert!(
            project
                .lock()
                .load_checked_lock()
                .err()
                .unwrap()
                .contains("ambiguous contract for First")
        );
    }
    #[test]
    fn transitive_locks_pin_nested_roles_and_reject_cycles() {
        let project = Project::new();
        project.write(
            "package.truss",
            r#"package "client" {
                requires Outer from "pkg/interfaces" version "1.0.0"
                bind Outer to provider "pkg/outer" version "1.0.0"
            }"#,
        );
        project.write("main.truss", "function main() -> UInt8 { 0 }");
        project.write(
            "packages/pkg/interfaces/1.0.0/package.truss",
            r#"package "pkg/interfaces" {}"#,
        );
        project.write(
            "packages/pkg/interfaces/1.0.0/module.truss",
            "contract Outer {}
contract Inner {}",
        );
        project.write(
            "packages/pkg/outer/1.0.0/package.truss",
            r#"package "pkg/outer" {
                requires Inner from "pkg/interfaces" version "1.0.0"
                bind Inner to provider "pkg/inner" version "2.0.0"
            }"#,
        );
        project.write(
            "packages/pkg/outer/1.0.0/module.truss",
            "implementation OuterProvider of Outer {}",
        );
        project.write(
            "packages/pkg/inner/2.0.0/package.truss",
            r#"package "pkg/inner" {}"#,
        );
        let provider = "packages/pkg/inner/2.0.0/module.truss";
        project.write(provider, "implementation InnerProvider of Inner {}");

        let inputs = project.lock();
        assert!(
            inputs
                .lock
                .contains("dependency pkg/outer 1.0.0 provider Inner pkg/inner 2.0.0")
        );
        let loaded = inputs.load_checked_lock().unwrap();
        assert_eq!(loaded.bindings.len(), 2);
        assert_eq!(loaded.bindings[0].declaring, None);
        assert_eq!(
            loaded.bindings[1].declaring,
            Some(("pkg/outer".into(), "1.0.0".into()))
        );
        assert_eq!(
            loaded.bindings[1].provider_scope,
            ("pkg/inner".into(), "2.0.0".into())
        );

        project.write(provider, "implementation WrongProvider of Wrong {}");
        assert!(
            project
                .resolve()
                .load_checked_lock()
                .err()
                .unwrap()
                .contains("pin mismatch")
        );
        assert!(
            project
                .lock()
                .load_checked_lock()
                .err()
                .unwrap()
                .contains("pkg/inner@2.0.0: missing implementation for Inner")
        );

        project.write(provider, "implementation InnerProvider of Inner {}");
        project.write(
            "packages/pkg/inner/2.0.0/package.truss",
            r#"package "pkg/inner" {
                requires Outer from "pkg/interfaces" version "1.0.0"
                bind Outer to provider "pkg/outer" version "1.0.0"
            }"#,
        );
        let error = Inputs::resolve(&project.0).err().unwrap();
        assert_eq!(
            error,
            "package dependency cycle: pkg/outer@1.0.0 -> pkg/inner@2.0.0 -> pkg/outer@1.0.0"
        );
    }
}
