// Copyright Bret Taylor

//! Publish provider proof evidence and replay it independently of the publisher.

use std::{
    collections::{BTreeMap, BTreeSet, btree_map::Entry},
    ffi::OsString,
    fmt::Write,
    fs::File,
    io::ErrorKind,
    ops::Range,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

use truss::digest::{Digest, sha256};

use crate::{
    absolute_path, artifact, core_validate,
    elaborate::portable_legacy_type_identity,
    host::Import,
    ir::{CALL_PARAMETER_LIMIT, CALL_WORD_LIMIT, Function, MAX_AGGREGATE_WORDS, Program, Ty},
    linked_probe, native,
    native_validate::LinkedCall,
    package::{Coordinate, Inputs, Loaded, Snapshot},
    proof,
    proof_cache::Cache,
    target::Target,
    verify_image::{self, BodyTarget},
};

const EXACT_MAGIC: &[u8; 8] = b"TRUSPR\x01\0";
const LEGACY_PROVIDER_MAGIC: &[u8; 8] = b"TRUSPR\x02\0";
const PROVIDER_MAGIC: &[u8; 8] = b"TRUSPR\x03\0";
const HEAP_PROVIDER_MAGIC: &[u8; 8] = b"TRUSPR\x04\0";
const SPECIALIZED_PROVIDER_MAGIC: &[u8; 8] = b"TRUSPR\x05\0";
const SPECIALIZED_HEAP_MAGIC: &[u8; 8] = b"TRUSPR\x06\0";
const LEGACY_CALLER_MAGIC: &[u8; 8] = b"TRUSCP\x01\0";
const CALLER_MAGIC: &[u8; 8] = b"TRUSCP\x02\0";
const LOGICAL_CALLER_MAGIC: &[u8; 8] = b"TRUSCP\x03\0";
// Counts and individual fields have a 32-bit wire representation. The input
// extent, rather than the compiler generation that published it, bounds the
// number of records a decoder may visit.
const WIRE_COUNT_MAX: usize = u32::MAX as usize;

#[path = "provider_link.rs"]
mod link;

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Operation {
    provider: Coordinate,
    requirement: Coordinate,
    contract: String,
    name: String,
    arguments: Vec<[u8; 32]>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OperationKeys {
    Legacy,
    Specialized,
}

#[derive(Debug, Eq, PartialEq)]
enum Destination {
    Trap,
    Function(Operation),
    Import(Import),
}

#[derive(Debug, Eq, PartialEq)]
struct Body {
    abi: Option<CallAbi>,
    instructions: Vec<u8>,
    relocations: BTreeMap<usize, Destination>,
}

#[derive(Debug, Eq, PartialEq)]
struct CallAbi {
    arguments: Vec<u8>,
    result: u8,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum AbiRevision {
    Registers = 1,
    StackAndIndirect = 2,
    // The private x86-64 convention: argument words in operand slots.
    OperandSlots = 3,
}

impl AbiRevision {
    fn decode(bytes: &mut Decoder<'_>) -> Result<Self, String> {
        match bytes.take(1)? {
            [1] => Ok(Self::Registers),
            [2] => Ok(Self::StackAndIndirect),
            [3] => Ok(Self::OperandSlots),
            _ => Err("unsupported provider call ABI revision".into()),
        }
    }
}

impl CallAbi {
    fn for_function(function: &Function) -> Result<Self, String> {
        let parameters = function
            .locals
            .get(..function.parameters)
            .ok_or("provider function lacks parameter types")?;
        Self::new(
            parameters.iter().copied().map(Ty::words),
            function.result.words(),
        )
    }

    fn new(arguments: impl Iterator<Item = usize>, result: usize) -> Result<Self, String> {
        let mut widths = Vec::new();
        for width in arguments {
            if width == 0
                || width > usize::from(MAX_AGGREGATE_WORDS)
                || widths.len() == CALL_PARAMETER_LIMIT
            {
                return Err("invalid provider ABI argument widths".into());
            }
            widths.push(width as u8);
        }
        if result > usize::from(MAX_AGGREGATE_WORDS) {
            return Err("invalid provider ABI result width".into());
        }
        Ok(Self {
            arguments: widths,
            result: result as u8,
        })
    }

    fn revision(&self) -> AbiRevision {
        if self
            .arguments
            .iter()
            .copied()
            .map(usize::from)
            .sum::<usize>()
            > CALL_WORD_LIMIT
            || usize::from(self.result) > CALL_WORD_LIMIT
        {
            AbiRevision::StackAndIndirect
        } else {
            AbiRevision::Registers
        }
    }

    fn encode(&self, bytes: &mut Encoder) -> Result<(), String> {
        bytes.field(&self.arguments)?;
        bytes.append(&[self.result])
    }

    fn decode(bytes: &mut Decoder<'_>, revision: AbiRevision) -> Result<Self, String> {
        let arguments = bytes.field(CALL_PARAMETER_LIMIT)?;
        let result = usize::from(bytes.take(1)?[0]);
        let abi = Self::new(arguments.iter().copied().map(usize::from), result)?;
        if revision == AbiRevision::Registers && abi.revision() != revision {
            return Err(
                "register ABI revision cannot describe stack arguments or indirect results".into(),
            );
        }
        Ok(abi)
    }
}

impl Body {
    fn normalize(
        text: &[u8],
        range: Range<usize>,
        function: &Function,
        calls: &[LinkedCall],
        imports: &BTreeMap<usize, Import>,
        operation: impl Fn(usize) -> Result<Operation, String>,
    ) -> Result<Self, String> {
        let (instructions, relocations) =
            verify_image::normalize_body(text, range, calls, imports)?;
        let relocations = relocations
            .into_iter()
            .map(|(offset, target)| {
                let destination = match target {
                    BodyTarget::Trap => Destination::Trap,
                    BodyTarget::Function(id) => Destination::Function(operation(id)?),
                    BodyTarget::Import(import) if heap_import(import) => {
                        Destination::Import(import)
                    }
                    BodyTarget::Import(_) => {
                        return Err("provider body has a non-heap import".into());
                    }
                };
                Ok((offset, destination))
            })
            .collect::<Result<_, String>>()?;
        Ok(Self {
            abi: Some(CallAbi::for_function(function)?),
            instructions,
            relocations,
        })
    }

    fn check_abi(&self, function: &Function) -> Result<(), String> {
        let actual = CallAbi::for_function(function)?;
        let matches = match &self.abi {
            Some(expected) => expected == &actual,
            None => actual.revision() == AbiRevision::Registers,
        };
        if !matches {
            return Err(format!(
                "released call ABI differs from approved signature for {}",
                function.name,
            ));
        }
        Ok(())
    }

    fn same_realization(&self, other: &Self) -> bool {
        self.instructions == other.instructions
            && self.relocations == other.relocations
            && match (&self.abi, &other.abi) {
                (Some(left), Some(right)) => left == right,
                (None, Some(abi)) | (Some(abi), None) => abi.revision() == AbiRevision::Registers,
                (None, None) => true,
            }
    }
}

fn heap_import(import: Import) -> bool {
    matches!(import, Import::Mmap | Import::MemoryUnmap)
}

struct HeapProbe<'a> {
    root: Snapshot,
    image: &'a [u8],
}

struct ReplayedHeap {
    bodies: BTreeMap<Operation, Body>,
    providers: BTreeSet<Coordinate>,
    report: String,
}

struct Release<'a> {
    packages: BTreeMap<Coordinate, Snapshot>,
    certificates: &'a [u8],
    native: NativeEvidence<'a>,
    heap_probe: Option<HeapProbe<'a>>,
}

struct Releases {
    packages: BTreeMap<Coordinate, Snapshot>,
    bodies: BTreeMap<Operation, Body>,
    certificates: Cache,
    heap_reports: Vec<(String, String)>,
    stubs: BTreeSet<Coordinate>,
    heap_checked: BTreeSet<Operation>,
}

enum NativeEvidence<'a> {
    Exact(BTreeMap<usize, &'a [u8]>),
    Relocatable {
        bodies: BTreeMap<Operation, Body>,
        keys: OperationKeys,
    },
}

pub fn execute(command: &str, args: Vec<OsString>) -> Result<ExitCode, String> {
    let mut options = Options::parse(args)?;
    let root = options.root.take().unwrap_or_else(|| PathBuf::from("."));
    let target = options.take_target()?;
    match command {
        "publish-provider" => {
            let image = options.take_path("--image")?;
            let output = options.take_path("--output")?;
            let heap = std::mem::take(&mut options.heap);
            options.finish()?;
            publish(&root, &image, &output, heap, target)?;
        }
        "prove-caller" => {
            let output = options.take_path("--output")?;
            options.finish()?;
            prove_caller(&root, &output, target)?;
        }
        "check-caller" => {
            let caller = options.take_pinned("--caller-evidence", "--caller-pin")?;
            options.finish()?;
            check_source_caller(&root, &caller, target)?;
        }
        "check-provider" => {
            let (paths, pins) = options.take_releases();
            let [path] = paths.as_slice() else {
                return Err("check-provider expects one artifact".into());
            };
            let [pin] = pins.as_slice() else {
                return Err("check-provider expects one artifact pin".into());
            };
            let release = read_pinned(path, pin)?;
            let caller = options.take_pinned("--caller-evidence", "--caller-pin")?;
            let image = options.take_path("--image")?;
            options.finish()?;
            check(&root, &release, &caller, &image, target)?;
        }
        "lock-providers" => {
            let (paths, pins) = options.take_releases();
            options.finish()?;
            let pins = distinct_pins(pins)?;
            let releases = Releases::read(paths, &pins, target)?;
            let (inputs, _) = Inputs::resolve_link(
                &root,
                releases.packages,
                !releases.heap_reports.is_empty(),
                target,
            )?;
            let lock = inputs.native_lock(&pins);
            native::atomic_write(
                &inputs.root.join(target.lock_name(false)),
                lock.as_bytes(),
            )?;
        }
        "link-providers" => {
            let paths = options.take_approved_releases(command)?;
            let caller = options.take_pinned("--caller-evidence", "--caller-pin")?;
            let compiler = absolute_path(options.take_path("--compiler")?)?;
            let output = absolute_path(options.take_path("--output")?)?;
            let probe = options.take_probe()?;
            let audits = options.take_audits()?;
            options.finish()?;
            link_providers(
                &root, paths, &caller, &compiler, &output, probe, &audits, target,
            )?;
        }
        "check-linked-providers" => {
            let paths = options.take_approved_releases(command)?;
            let caller = options.take_pinned("--caller-evidence", "--caller-pin")?;
            let image = options.take_path("--image")?;
            let probe = options.take_probe()?;
            let audits = options.take_audits()?;
            options.finish()?;
            let consumer = Consumer::load(&root, paths, &caller, target)?;
            let bytes = artifact::read_bytes(&image)?;
            println!("{}", consumer.report(&bytes, &caller, probe, &audits)?);
        }
        _ => unreachable!("registered provider artifact commands"),
    }
    Ok(ExitCode::SUCCESS)
}

fn publish(
    root: &Path,
    image: &Path,
    output: &Path,
    heap: bool,
    target: Target,
) -> Result<(), String> {
    let inputs = Inputs::resolve_with_overrides(root, &[], target)?;
    let (loaded, program) = checked_program(&inputs, None)?;
    let mut cache = Cache::default();
    proof::verify_providers(&program, &mut cache)
        .map_err(|error| format!("provider proof generation failed: {error}"))?;
    let certificates = cache.receipt()?;

    let image = read_input(image)?;
    let (bodies, probe) = if heap {
        let probe = HeapProbe {
            root: inputs.root_snapshot()?,
            image: &image,
        };
        let packages = inputs
            .snapshots()
            .map(|(coordinate, snapshot)| (coordinate.clone(), snapshot))
            .collect();
        let evidence = probe.check(&packages, &certificates, None, target)?;
        (evidence.bodies, Some((probe, evidence.report)))
    } else {
        replay_providers(&program, &certificates)?;
        proof::verify_caller(&program, &mut Cache::default())
            .map_err(|error| format!("caller verification failed: {error}"))?;
        let bodies = if target == Target::DarwinAmd64 {
            let checked = verify_image::amd64::check_program_bytes(
                &image,
                &program,
                loaded.lock_id,
                loaded.source_id,
            )?;
            normalized_amd64_bodies(
                &checked.image,
                &verify_image::amd64::Bound {
                    linked: checked.linked,
                    adapters: BTreeMap::new(),
                },
                &program,
                &loaded,
                OperationKeys::Specialized,
            )?
        } else {
            let checked =
                artifact::verify_program_bytes(&image, &program, loaded.lock_id, loaded.source_id)?;
            normalized_pure_bodies(&checked, &program, &loaded, OperationKeys::Specialized)?
        };
        (bodies, None)
    };
    let specialized = bodies
        .keys()
        .any(|operation| !operation.arguments.is_empty());
    let keys = if specialized {
        OperationKeys::Specialized
    } else {
        OperationKeys::Legacy
    };
    let mut bytes = Encoder::new(
        match (heap, specialized) {
            (false, false) => PROVIDER_MAGIC,
            (true, false) => HEAP_PROVIDER_MAGIC,
            (false, true) => SPECIALIZED_PROVIDER_MAGIC,
            (true, true) => SPECIALIZED_HEAP_MAGIC,
        },
        target,
    );
    let revision = if target == Target::DarwinAmd64 {
        AbiRevision::OperandSlots
    } else if bodies
        .values()
        .filter_map(|body| body.abi.as_ref())
        .any(|abi| abi.revision() == AbiRevision::StackAndIndirect)
    {
        AbiRevision::StackAndIndirect
    } else {
        AbiRevision::Registers
    };
    bytes.append(&[revision as u8])?;
    let snapshots: Vec<_> = inputs.snapshots().collect();
    bytes.count(snapshots.len(), WIRE_COUNT_MAX)?;
    for ((name, version), snapshot) in snapshots {
        for field in [name.as_str(), version.as_str()] {
            bytes.field(field.as_bytes())?;
        }
        bytes.snapshot(
            &snapshot.manifest,
            snapshot
                .sources
                .iter()
                .map(|(path, text)| (path.as_str(), text.as_str())),
        )?;
    }
    bytes.field(&certificates)?;
    bytes.count(bodies.len(), WIRE_COUNT_MAX)?;
    for (operation, body) in bodies {
        operation.encode(&mut bytes, keys)?;
        body.abi
            .as_ref()
            .ok_or("provider body lacks call ABI metadata")?
            .encode(&mut bytes)?;
        bytes.field(&body.instructions)?;
        bytes.count(body.relocations.len(), body.instructions.len() / 4)?;
        for (offset, destination) in body.relocations {
            bytes.count(offset, body.instructions.len() - 4)?;
            match destination {
                Destination::Trap => bytes.append(&[0])?,
                Destination::Function(operation) => {
                    bytes.append(&[1])?;
                    operation.encode(&mut bytes, keys)?;
                }
                Destination::Import(import) => {
                    bytes.append(&[2])?;
                    // An x86-64 body reaches the audited adapter of the
                    // operation, which the release names.
                    let name = if revision == AbiRevision::OperandSlots {
                        import.name()
                    } else {
                        import.symbol().ok_or("invalid provider import")?
                    };
                    bytes.field(name.as_bytes())?;
                }
            }
        }
    }
    if let Some((probe, _)) = &probe {
        bytes.snapshot(
            &probe.root.manifest,
            probe
                .root
                .sources
                .iter()
                .map(|(path, source)| (path.as_str(), source.as_str())),
        )?;
        bytes.field(probe.image)?;
    }
    write_evidence(output, &bytes.0, "provider-sha256")?;
    if let Some((_, report)) = probe {
        println!("{report}");
    }
    Ok(())
}

fn caller_magic(caller: &[u8]) -> &'static [u8; 8] {
    if caller.starts_with(LOGICAL_CALLER_MAGIC) {
        LOGICAL_CALLER_MAGIC
    } else if caller.starts_with(CALLER_MAGIC) {
        CALLER_MAGIC
    } else {
        LEGACY_CALLER_MAGIC
    }
}

fn prove_caller(root: &Path, output: &Path, target: Target) -> Result<(), String> {
    let inputs = Inputs::resolve_with_overrides(root, &[], target)?;
    let mut steps = Vec::new();
    let (loaded, program) = checked_program(&inputs, Some(&mut steps))?;
    proof::verify_providers(&program, &mut Cache::default())
        .map_err(|error| format!("provider verification failed: {error}"))?;
    let mut cache = Cache::default();
    cache.use_portable_symbols();
    proof::verify_portable_caller(&program, &mut cache, |binding| {
        loaded.bindings[binding].declaring.is_none()
    })
    .map_err(|error| format!("caller proof generation failed: {error}"))?;
    let certificates = cache.receipt()?;
    replay_caller(&program, &certificates, Some(&loaded))?;
    let magic = if crate::caller_derivation::has_logic(&steps) {
        LOGICAL_CALLER_MAGIC
    } else {
        CALLER_MAGIC
    };
    let mut bytes = Encoder::new(magic, target);
    bytes.digest(loaded.source_id)?;
    bytes.digest(inputs.caller_contract_id())?;
    bytes.field(&certificates)?;
    bytes.field(&steps)?;
    write_evidence(output, &bytes.0, "caller-sha256")
}

fn check_source_caller(root: &Path, caller: &[u8], target: Target) -> Result<(), String> {
    let inputs = Inputs::resolve_with_overrides(root, &[], target)?;
    let mut steps = Vec::new();
    let (loaded, program) = checked_program(
        &inputs,
        (caller_magic(caller) != LEGACY_CALLER_MAGIC).then_some(&mut steps),
    )?;
    // Replay requires the provider summaries in the approved source graph.
    // Recheck their implementations separately from the caller's receipt.
    proof::verify_providers(&program, &mut Cache::default())
        .map_err(|error| format!("provider verification failed: {error}"))?;
    check_caller(&inputs, &loaded, &program, &steps, caller)?;
    println!(
        "replayed caller evidence with checked source providers\n\
         caller-sha256 {}\nsource-sha256 {}\ncontract-sha256 {}\nlock-sha256 {}",
        sha256(caller),
        loaded.source_id,
        inputs.caller_contract_id(),
        loaded.lock_id,
    );
    Ok(())
}

fn check(
    root: &Path,
    release: &[u8],
    caller: &[u8],
    image: &Path,
    target: Target,
) -> Result<(), String> {
    let release_id = sha256(release);
    let release = Release::decode(release, target)?;
    let heap = release.verify_heap_probe(target)?;
    let inputs = Inputs::resolve_release(root, release.packages, target)?;
    let mut steps = Vec::new();
    let (loaded, program) = checked_program(
        &inputs,
        (caller_magic(caller) != LEGACY_CALLER_MAGIC).then_some(&mut steps),
    )?;
    replay_providers(&program, release.certificates)?;
    check_caller(&inputs, &loaded, &program, &steps, caller)?;
    let caller_id = sha256(caller);

    let image = read_input(image)?;
    let report = if target == Target::DarwinAmd64 {
        let (actual, report) = if heap.is_some() {
            let checked = verify_image::amd64::check_heap_bytes(
                &image,
                &program,
                loaded.lock_id,
                loaded.source_id,
            )?;
            let bodies = normalized_amd64_bodies(
                &checked.image,
                &checked.bound,
                &program,
                &loaded,
                OperationKeys::Specialized,
            )?;
            (bodies, checked.report)
        } else {
            let checked = verify_image::amd64::check_program_bytes(
                &image,
                &program,
                loaded.lock_id,
                loaded.source_id,
            )?;
            let bound = verify_image::amd64::Bound {
                linked: checked.linked,
                adapters: BTreeMap::new(),
            };
            let bodies = normalized_amd64_bodies(
                &checked.image,
                &bound,
                &program,
                &loaded,
                OperationKeys::Specialized,
            )?;
            (bodies, checked.report)
        };
        let expected = match (&heap, &release.native) {
            (Some(evidence), _) => &evidence.bodies,
            (None, NativeEvidence::Relocatable { bodies, .. }) => bodies,
            (None, NativeEvidence::Exact(_)) => {
                return Err("x86-64 releases carry relocatable provider bodies".into());
            }
        };
        check_body_subset(&actual, expected)?;
        report
    } else if let Some(evidence) = heap {
        let checked = verify_image::native_host::check_heap_bytes(
            &image,
            &program,
            loaded.lock_id,
            loaded.source_id,
        )?;
        let actual =
            normalized_heap_bodies(&checked, &program, &loaded, OperationKeys::Specialized)?;
        check_body_subset(&actual, &evidence.bodies)?;
        checked.report
    } else {
        let checked =
            artifact::verify_program_bytes(&image, &program, loaded.lock_id, loaded.source_id)?;
        release.native.check(&checked, &program, &loaded)?;
        checked.report
    };
    println!(
        "replayed provider and caller evidence\nprovider-sha256 {release_id}\ncaller-sha256 {caller_id}\n{}",
        report,
    );
    Ok(())
}

fn check_caller(
    inputs: &Inputs,
    loaded: &Loaded,
    program: &Program,
    expected_steps: &[u8],
    caller: &[u8],
) -> Result<(), String> {
    let magic = caller_magic(caller);
    let versioned = magic != LEGACY_CALLER_MAGIC;
    let mut caller = Decoder::new(caller, magic, inputs.target)?;
    let source = caller.digest()?;
    let contracts = caller.digest()?;
    let caller_certificates = caller.field(WIRE_COUNT_MAX)?;
    let steps = versioned
        .then(|| caller.field(WIRE_COUNT_MAX))
        .transpose()?;
    caller.finish()?;

    if source != loaded.source_id || contracts != inputs.caller_contract_id() {
        return Err("caller evidence names different approved sources or contract imports".into());
    }
    let logical = magic == LOGICAL_CALLER_MAGIC;
    if steps.is_some_and(|steps| {
        steps != expected_steps || logical != crate::caller_derivation::has_logic(steps)
    }) {
        return Err(
            "caller evidence proof steps differ from the approved caller and public contracts"
                .into(),
        );
    }
    replay_caller(program, caller_certificates, versioned.then_some(loaded))
}

struct Consumer {
    inputs: Inputs,
    loaded: Loaded,
    program: Program,
    pins: BTreeSet<String>,
    bodies: BTreeMap<Operation, Body>,
    heap_reports: Vec<(String, String)>,
    stubs: BTreeSet<Coordinate>,
    heap_checked: BTreeSet<Operation>,
    used_local: bool,
}

impl Consumer {
    fn load(
        root: &Path,
        paths: Vec<PathBuf>,
        caller: &[u8],
        target: Target,
    ) -> Result<Self, String> {
        let pins = Inputs::approved_realizations(root, target)?;
        let Releases {
            packages,
            bodies,
            mut certificates,
            heap_reports,
            stubs,
            heap_checked,
        } = Releases::read(paths, &pins, target)?;
        let released_packages: BTreeSet<_> = packages.keys().cloned().collect();
        let (inputs, used_local) =
            Inputs::resolve_link(root, packages, !heap_reports.is_empty(), target)?;
        let mut steps = Vec::new();
        let (loaded, program) = check_loaded(
            inputs.load_checked_native_lock(&pins)?,
            (caller_magic(caller) != LEGACY_CALLER_MAGIC).then_some(&mut steps),
        )?;
        certificates.require_replay();
        if used_local {
            let pinned = |function: &Function| {
                Operation::for_body(function, &loaded, OperationKeys::Specialized)
                    .is_ok_and(|operation| bodies.contains_key(&operation))
            };
            // A compiler-defined model has no released contract and is checked
            // alongside the local code. Package lemmas follow their contract.
            let released_contract = |binding: Option<usize>| {
                binding.is_some_and(|index| {
                    released_packages.contains(&loaded.bindings[index].contract_scope)
                })
            };
            proof::verify_provider_functions_and_lemmas(
                &program,
                &mut certificates,
                pinned,
                released_contract,
            )
            .map_err(|error| format!("provider evidence replay failed: {error}"))?;
            proof::verify_provider_functions_and_lemmas(
                &program,
                &mut Cache::default(),
                |function| !pinned(function),
                |binding| !released_contract(binding),
            )
            .map_err(|error| format!("local provider verification failed: {error}"))?;
        } else {
            proof::verify_providers(&program, &mut certificates)
                .map_err(|error| format!("provider evidence replay failed: {error}"))?;
        }
        check_caller(&inputs, &loaded, &program, &steps, caller)?;
        Ok(Self {
            inputs,
            loaded,
            program,
            pins,
            bodies,
            heap_reports,
            stubs,
            heap_checked,
            used_local,
        })
    }

    fn mode(&self) -> link::Mode<'_> {
        if self.used_local {
            link::Mode::HostedHeap {
                stubs: &self.stubs,
                heap_checked: &self.heap_checked,
            }
        } else if self.heap_reports.is_empty() {
            link::Mode::Legacy
        } else {
            link::Mode::ClosedHeap
        }
    }

    fn report(
        &self,
        image: &[u8],
        caller: &[u8],
        probe: Option<(String, linked_probe::Probe)>,
        audits: &link::Audits,
    ) -> Result<String, String> {
        let target = self.inputs.target;
        let report = link::check(
            image,
            &self.loaded,
            &self.program,
            &self.bodies,
            self.mode(),
            audits,
            target,
        )?;
        let mut display = String::new();
        for pin in &self.pins {
            writeln!(display, "linked-provider-sha256 {pin}").unwrap();
        }
        write!(display, "caller-sha256 {}\n{report}", sha256(caller)).unwrap();
        if let Some((name, probe)) = probe {
            let verify = if target == Target::DarwinAmd64 {
                verify_image::amd64::probe::verify_bytes
            } else {
                linked_probe::verify_bytes
            };
            let report = verify(
                image,
                &self.program,
                self.loaded.lock_id,
                self.loaded.source_id,
                &name,
                &probe,
            )?;
            write!(display, "\nlinked probe verification\n{report}").unwrap();
        }
        for (pin, report) in &self.heap_reports {
            write!(
                display,
                "\nreplayed publisher heap evidence\nrelease-sha256 {pin}\n{report}"
            )
            .unwrap();
        }
        Ok(display)
    }
}

fn link_providers(
    root: &Path,
    paths: Vec<PathBuf>,
    caller: &[u8],
    compiler: &Path,
    output: &Path,
    probe: Option<(String, linked_probe::Probe)>,
    audits: &link::Audits,
    target: Target,
) -> Result<(), String> {
    let consumer = Consumer::load(root, paths, caller, target)?;
    let stage = native::Stage::near(output)?;
    let staged_package = stage.path().join("caller");
    let staged_object = stage.path().join("caller.object");
    consumer.inputs.stage_caller(&staged_package)?;
    let mut command = Command::new(compiler);
    command
        .env_clear()
        .env("PATH", "/nonexistent")
        .arg("caller-object")
        .args((target != Target::DarwinArm64).then_some(["--target", target.name()]).into_iter().flatten())
        .arg(&staged_package)
        .arg("-o")
        .arg(&staged_object);
    let mode = consumer.mode();
    if let link::Mode::HostedHeap { stubs, .. } = mode {
        let selection = stage.path().join("provider-scopes");
        let mut names = String::new();
        for (package, version) in stubs {
            writeln!(names, "{package}\t{version}").unwrap();
        }
        native::atomic_write(&selection, names.as_bytes())?;
        command.arg("--stub-providers").arg(&selection);
    }
    let compiled = command
        .output()
        .map_err(|error| format!("{}: {error}", compiler.display()))?;
    if !compiled.status.success() {
        return Err(format!(
            "caller object compilation failed: {}",
            String::from_utf8_lossy(&compiled.stderr)
        ));
    }

    let caller_object = read_input(&staged_object)?;
    let source_lock = sha256(consumer.inputs.lock.as_bytes());
    let image = link::realize(
        &caller_object,
        source_lock,
        &consumer.loaded,
        &consumer.program,
        &consumer.bodies,
        mode,
        target,
    )?;
    let report = consumer.report(&image, caller, probe, audits)?;
    native::install_image(&image, output)?;
    println!("{report}");
    Ok(())
}

fn checked_program(
    inputs: &Inputs,
    steps: Option<&mut Vec<u8>>,
) -> Result<(Loaded, Program), String> {
    check_loaded(inputs.load_checked_lock()?, steps)
}

fn check_loaded(loaded: Loaded, steps: Option<&mut Vec<u8>>) -> Result<(Loaded, Program), String> {
    if loaded.bindings.is_empty() {
        return Err("provider evidence requires a package with a provider binding".into());
    }
    let program = if let Some(steps) = steps {
        let (program, expected_steps) = loaded.elaborate_caller()?;
        *steps = expected_steps;
        program
    } else {
        loaded.elaborate()?
    };
    core_validate::validate(&program).map_err(|error| format!("invalid typed core: {error}"))?;
    Ok((loaded, program))
}

impl<'a> Release<'a> {
    fn decode(bytes: &'a [u8], target: Target) -> Result<Self, String> {
        let exact = bytes.starts_with(EXACT_MAGIC);
        let heap =
            bytes.starts_with(HEAP_PROVIDER_MAGIC) || bytes.starts_with(SPECIALIZED_HEAP_MAGIC);
        let specialized = bytes.starts_with(SPECIALIZED_PROVIDER_MAGIC)
            || bytes.starts_with(SPECIALIZED_HEAP_MAGIC);
        let versioned = bytes.starts_with(PROVIDER_MAGIC) || heap || specialized;
        let keys = if specialized {
            OperationKeys::Specialized
        } else {
            OperationKeys::Legacy
        };
        let header = if exact {
            EXACT_MAGIC
        } else if heap && specialized {
            SPECIALIZED_HEAP_MAGIC
        } else if specialized {
            SPECIALIZED_PROVIDER_MAGIC
        } else if heap {
            HEAP_PROVIDER_MAGIC
        } else if versioned {
            PROVIDER_MAGIC
        } else {
            LEGACY_PROVIDER_MAGIC
        };
        let mut release = Decoder::new(bytes, header, target)?;
        let abi = versioned
            .then(|| AbiRevision::decode(&mut release))
            .transpose()?;
        // Each macOS target has its own body encoding and call convention.
        if (abi == Some(AbiRevision::OperandSlots)) != (target == Target::DarwinAmd64) {
            return Err("provider release call ABI differs from its target".into());
        }
        let packages = release.ordered(WIRE_COUNT_MAX, |release| {
            let coordinate = (release.string()?.to_owned(), release.string()?.to_owned());
            Ok((coordinate, release.snapshot()?))
        })?;
        let certificates = release.field(WIRE_COUNT_MAX)?;
        let native = NativeEvidence::decode(&mut release, exact, abi, heap, keys)?;
        let heap_probe = if heap {
            Some(HeapProbe {
                root: release.snapshot()?,
                image: release.field(WIRE_COUNT_MAX)?,
            })
        } else {
            None
        };
        release.finish()?;
        Ok(Self {
            packages,
            certificates,
            native,
            heap_probe,
        })
    }

    fn verify_heap_probe(&self, target: Target) -> Result<Option<ReplayedHeap>, String> {
        let Some(probe) = &self.heap_probe else {
            return Ok(None);
        };
        let NativeEvidence::Relocatable { bodies, keys } = &self.native else {
            return Err("heap release lacks relocatable provider bodies".into());
        };
        probe
            .check(
                &self.packages,
                self.certificates,
                Some((bodies, *keys)),
                target,
            )
            .map(Some)
    }
}

impl HeapProbe<'_> {
    fn check(
        &self,
        packages: &BTreeMap<Coordinate, Snapshot>,
        certificates: &[u8],
        expected: Option<(&BTreeMap<Operation, Body>, OperationKeys)>,
        target: Target,
    ) -> Result<ReplayedHeap, String> {
        let (loaded, program) = check_loaded(
            Inputs::load_release_probe(&self.root, packages, target)?,
            None,
        )?;
        replay_providers(&program, certificates)?;
        proof::verify_caller(&program, &mut Cache::default())
            .map_err(|error| format!("heap probe source verification failed: {error}"))?;
        // The bodies under a key spelling, the functions that the probe
        // bound and executed, and its report.
        type Bodies<'b> = Box<dyn Fn(OperationKeys) -> Result<BTreeMap<Operation, Body>, String> + 'b>;
        let (normalized, reached, executed, report): (Bodies<'_>, Vec<usize>, BTreeSet<usize>, String) =
            if target == Target::DarwinAmd64 {
                let checked = verify_image::amd64::check_heap_bytes(
                    self.image,
                    &program,
                    loaded.lock_id,
                    loaded.source_id,
                )?;
                let reached = checked.bound.linked.ranges.keys().copied().collect();
                let (executed, report) = (checked.executed.clone(), checked.report.clone());
                let (program, loaded) = (&program, &loaded);
                (
                    Box::new(move |keys| {
                        normalized_amd64_bodies(&checked.image, &checked.bound, program, loaded, keys)
                    }),
                    reached,
                    executed,
                    report,
                )
            } else {
                let checked = verify_image::native_host::check_heap_bytes(
                    self.image,
                    &program,
                    loaded.lock_id,
                    loaded.source_id,
                )?;
                let reached = checked.linked.ranges.keys().copied().collect();
                let (executed, report) = (checked.executed.clone(), checked.report.clone());
                let (program, loaded) = (&program, &loaded);
                (
                    Box::new(move |keys| normalized_heap_bodies(&checked, program, loaded, keys)),
                    reached,
                    executed,
                    report,
                )
            };
        for id in reached {
            let function = &program.functions[id];
            if function.representation_scope.is_some() && !executed.contains(&id) {
                return Err(format!(
                    "heap probe does not reach provider function {}",
                    function.name
                ));
            }
        }
        let bodies = normalized(OperationKeys::Specialized)?;
        if let Some((expected, keys)) = expected {
            // Version 4 includes the checked publisher. Check the published
            // legacy keys there before reusing the reconstructed typed keys.
            let matches = if keys == OperationKeys::Legacy {
                normalized(keys)? == *expected
            } else {
                bodies == *expected
            };
            if !matches {
                return Err("released provider bodies differ from the checked heap probe".into());
            }
        }
        let providers = loaded
            .bindings
            .iter()
            .filter(|binding| binding.declaring.is_none())
            .map(|binding| binding.provider_scope.clone())
            .collect();
        drop(normalized);
        Ok(ReplayedHeap {
            bodies,
            providers,
            report,
        })
    }
}

impl Releases {
    fn read(paths: Vec<PathBuf>, pins: &BTreeSet<String>, target: Target) -> Result<Self, String> {
        if paths.is_empty() || paths.len() != pins.len() {
            return Err("supply each approved provider release once".into());
        }
        let mut approved = BTreeMap::new();
        for path in paths {
            let bytes = read_input(&path)?;
            let pin = sha256(&bytes).to_string();
            if !pins.contains(&pin) {
                return Err(format!(
                    "{} differs from the approved provider realization pins",
                    path.display()
                ));
            }
            if approved.insert(pin, bytes).is_some() {
                return Err("provider release supplied more than once".into());
            }
        }

        let mut packages = BTreeMap::new();
        let mut bodies = BTreeMap::new();
        let mut certificates = Cache::default();
        let mut heap_reports = Vec::new();
        let mut stubs = BTreeSet::new();
        let mut heap_checked = BTreeSet::new();
        for (pin, bytes) in approved {
            let release = Release::decode(&bytes, target)?;
            let heap = release.verify_heap_probe(target)?;
            let NativeEvidence::Relocatable {
                bodies: encoded,
                keys,
            } = release.native
            else {
                return Err("provider linking requires relocatable releases".into());
            };
            let native = if let Some(evidence) = heap {
                stubs.extend(evidence.providers);
                heap_reports.push((pin, evidence.report));
                heap_checked.extend(evidence.bodies.keys().cloned());
                evidence.bodies
            } else {
                let native = if keys == OperationKeys::Legacy {
                    canonicalize_legacy_bodies(encoded)?
                } else {
                    encoded
                };
                stubs.extend(native.keys().map(|operation| operation.provider.clone()));
                native
            };
            for (coordinate, snapshot) in release.packages {
                merge_unique(&mut packages, coordinate, snapshot, "source snapshots")?;
            }
            for (operation, body) in native {
                match bodies.entry(operation) {
                    Entry::Vacant(entry) => {
                        entry.insert(body);
                    }
                    Entry::Occupied(mut entry) if entry.get().same_realization(&body) => {
                        if entry.get().abi.is_none() {
                            entry.get_mut().abi = body.abi;
                        }
                    }
                    Entry::Occupied(entry) => {
                        return Err(format!(
                            "conflicting released native bodies for {:?}",
                            entry.key()
                        ));
                    }
                }
            }
            certificates.merge(Cache::decode(release.certificates)?)?;
        }
        Ok(Self {
            packages,
            bodies,
            certificates,
            heap_reports,
            stubs,
            heap_checked,
        })
    }
}

fn merge_unique<K: Ord + std::fmt::Debug, V: PartialEq>(
    map: &mut BTreeMap<K, V>,
    key: K,
    value: V,
    description: &str,
) -> Result<(), String> {
    match map.entry(key) {
        Entry::Vacant(slot) => {
            slot.insert(value);
            Ok(())
        }
        Entry::Occupied(slot) if slot.get() == &value => Ok(()),
        Entry::Occupied(slot) => Err(format!(
            "conflicting released {description} for {:?}",
            slot.key()
        )),
    }
}

fn replay_providers(program: &Program, bytes: &[u8]) -> Result<(), String> {
    let mut cache =
        Cache::decode(bytes).map_err(|error| format!("invalid provider evidence: {error}"))?;
    cache.require_replay();
    proof::verify_providers(program, &mut cache)
        .map_err(|error| format!("provider evidence replay failed: {error}"))
}

fn replay_caller(program: &Program, bytes: &[u8], portable: Option<&Loaded>) -> Result<(), String> {
    let mut cache =
        Cache::decode(bytes).map_err(|error| format!("invalid caller evidence: {error}"))?;
    cache.require_replay();
    cache.use_portable_symbols();
    let checked = if let Some(loaded) = portable {
        proof::verify_portable_caller(program, &mut cache, |binding| {
            loaded.bindings[binding].declaring.is_none()
        })
    } else {
        proof::verify_caller(program, &mut cache)
    };
    checked.map_err(|error| format!("caller evidence replay failed: {error}"))
}

impl Operation {
    fn for_function(program: &Program, loaded: &Loaded, id: usize) -> Result<Self, String> {
        Self::for_body(&program.functions[id], loaded, OperationKeys::Specialized)
    }

    fn for_body(function: &Function, loaded: &Loaded, keys: OperationKeys) -> Result<Self, String> {
        let binding = function
            .representation_scope
            .and_then(|scope| loaded.bindings.get(scope))
            .ok_or("provider code relocates a call outside the released dependency graph")?;
        let (name, arguments) = match (&function.provider_specialization, keys) {
            (Some(specialization), OperationKeys::Specialized) => (
                specialization.operation.clone(),
                specialization.arguments.clone(),
            ),
            _ => (function.name.clone(), Vec::new()),
        };
        Ok(Self {
            provider: binding.provider_scope.clone(),
            requirement: binding.contract_scope.clone(),
            contract: binding.contract.name.clone(),
            name,
            arguments,
        })
    }

    fn encode(&self, bytes: &mut Encoder, keys: OperationKeys) -> Result<(), String> {
        for field in [
            &self.provider.0,
            &self.provider.1,
            &self.requirement.0,
            &self.requirement.1,
            &self.contract,
            &self.name,
        ] {
            bytes.field(field.as_bytes())?;
        }
        if keys == OperationKeys::Specialized {
            bytes.count(self.arguments.len(), WIRE_COUNT_MAX)?;
            for argument in &self.arguments {
                bytes.append(argument)?;
            }
        } else if !self.arguments.is_empty() {
            return Err("legacy provider key cannot encode a typed specialization".into());
        }
        Ok(())
    }

    fn decode(bytes: &mut Decoder<'_>, keys: OperationKeys) -> Result<Self, String> {
        Ok(Self {
            provider: (bytes.string()?.to_owned(), bytes.string()?.to_owned()),
            requirement: (bytes.string()?.to_owned(), bytes.string()?.to_owned()),
            contract: bytes.string()?.to_owned(),
            name: bytes.string()?.to_owned(),
            arguments: if keys == OperationKeys::Specialized {
                let count = bytes.count(WIRE_COUNT_MAX)?;
                let size = count
                    .checked_mul(32)
                    .ok_or("provider arguments exceed address space")?;
                let (input, _) = bytes.take(size)?.as_chunks::<32>();
                let mut arguments = Vec::new();
                arguments
                    .try_reserve_exact(count)
                    .map_err(|_| "could not allocate provider arguments")?;
                arguments.extend_from_slice(input);
                arguments
            } else {
                Vec::new()
            },
        })
    }

    fn canonicalize_legacy(&mut self) {
        if let Some((name, arguments)) = self.name.split_once('<')
            && let Some(arguments) = arguments.strip_suffix('>')
            && let Some(arguments) = arguments
                .split(", ")
                .map(portable_legacy_type_identity)
                .collect::<Option<Vec<_>>>()
        {
            self.name = name.to_owned();
            self.arguments = arguments;
        }
    }

    fn missing_body(&self, function: &Function, releases: &BTreeMap<Self, Body>) -> String {
        let mut message = format!("approved releases lack native body for {}", function.name);
        if !self.arguments.is_empty()
            && releases
                .keys()
                .any(|candidate| candidate.is_legacy_spelling_for(self))
        {
            message.push_str(
                ". Republish the generic operation with portable specialization identities.",
            );
        }
        message
    }

    fn is_legacy_spelling_for(&self, specialization: &Self) -> bool {
        self.arguments.is_empty()
            && !specialization.arguments.is_empty()
            && self.provider == specialization.provider
            && self.requirement == specialization.requirement
            && self.contract == specialization.contract
            && self
                .name
                .split_once('<')
                .is_some_and(|(name, _)| name == specialization.name)
    }
}

fn canonicalize_legacy_bodies(
    bodies: BTreeMap<Operation, Body>,
) -> Result<BTreeMap<Operation, Body>, String> {
    let mut canonical = BTreeMap::new();
    for (mut key, mut body) in bodies {
        key.canonicalize_legacy();
        for destination in body.relocations.values_mut() {
            if let Destination::Function(operation) = destination {
                operation.canonicalize_legacy();
            }
        }
        merge_unique(&mut canonical, key, body, "native bodies")?;
    }
    Ok(canonical)
}

impl NativeEvidence<'_> {
    fn decode<'a>(
        bytes: &mut Decoder<'a>,
        exact: bool,
        revision: Option<AbiRevision>,
        heap: bool,
        keys: OperationKeys,
    ) -> Result<NativeEvidence<'a>, String> {
        if exact {
            return bytes
                .ordered(WIRE_COUNT_MAX, |bytes| {
                    Ok((bytes.count(WIRE_COUNT_MAX)?, bytes.field(WIRE_COUNT_MAX)?))
                })
                .map(NativeEvidence::Exact);
        }
        let bodies = bytes.ordered(WIRE_COUNT_MAX, |bytes| {
            let operation = Operation::decode(bytes, keys)?;
            let abi = revision
                .map(|revision| CallAbi::decode(bytes, revision))
                .transpose()?;
            let input = bytes.field(WIRE_COUNT_MAX)?;
            let mut instructions = Vec::new();
            instructions
                .try_reserve_exact(input.len())
                .map_err(|_| "could not allocate provider instructions")?;
            instructions.extend_from_slice(input);
            if revision == Some(AbiRevision::OperandSlots) {
                // An x86-64 relocation is the displacement of a call rel32.
                const CALL: [u8; 5] = [0xe8, 0, 0, 0, 0];
                if instructions.len() < CALL.len() {
                    return Err("invalid provider instruction length".into());
                }
                let relocations = bytes.ordered(instructions.len() / CALL.len(), |bytes| {
                    let offset = bytes.count(instructions.len() - CALL.len())?;
                    let destination = match bytes.take(1)? {
                        [1] => Destination::Function(Operation::decode(bytes, keys)?),
                        [2] if heap => {
                            let name = bytes.string()?;
                            let import = [Import::MemoryMap, Import::MemoryUnmap]
                                .into_iter()
                                .find(|import| import.name() == name)
                                .ok_or("invalid released heap import")?;
                            Destination::Import(import)
                        }
                        _ => return Err("invalid provider relocation destination".into()),
                    };
                    if instructions[offset..offset + CALL.len()] != CALL {
                        return Err("provider relocation does not name its canonical opcode".into());
                    }
                    Ok((offset, destination))
                })?;
                let body = Body {
                    abi,
                    instructions,
                    relocations,
                };
                link::amd64::check_released_body(&body)?;
                return Ok((operation, body));
            }
            if instructions.is_empty() || !instructions.len().is_multiple_of(4) {
                return Err("invalid provider instruction length".into());
            }
            let relocations = bytes.ordered(instructions.len() / 4, |bytes| {
                let offset = bytes.count(instructions.len() - 4)?;
                if !offset.is_multiple_of(4) {
                    return Err("unaligned provider relocation".into());
                }
                let (destination, opcode) = match bytes.take(1)? {
                    [0] => (Destination::Trap, 0x1400_0000_u32),
                    [1] => (
                        Destination::Function(Operation::decode(bytes, keys)?),
                        0x9400_0000,
                    ),
                    [2] if heap => {
                        let import = Import::from_symbol(bytes.string()?)
                            .filter(|&import| heap_import(import))
                            .ok_or("invalid released heap import")?;
                        (Destination::Import(import), 0x9400_0000)
                    }
                    _ => return Err("invalid provider relocation destination".into()),
                };
                if instructions[offset..offset + 4] != opcode.to_le_bytes() {
                    return Err("provider relocation does not name its canonical opcode".into());
                }
                Ok((offset, destination))
            })?;
            Ok((
                operation,
                Body {
                    abi,
                    instructions,
                    relocations,
                },
            ))
        })?;
        Ok(NativeEvidence::Relocatable { bodies, keys })
    }

    fn check(
        self,
        checked: &artifact::VerifiedArtifact<'_>,
        program: &Program,
        loaded: &Loaded,
    ) -> Result<(), String> {
        let matches = match self {
            Self::Exact(expected) => {
                for &id in checked.ranges.keys() {
                    let function = &program.functions[id];
                    if function.representation_scope.is_some()
                        && CallAbi::for_function(function)?.revision() != AbiRevision::Registers
                    {
                        return Err("legacy exact release requires the register call ABI".into());
                    }
                }
                let actual: BTreeMap<_, _> = checked
                    .ranges
                    .iter()
                    .filter(|&(id, _)| program.functions[*id].representation_scope.is_some())
                    .map(|(&id, range)| (id, &checked.text[range.clone()]))
                    .collect();
                !actual.is_empty() && actual == expected
            }
            Self::Relocatable { bodies, keys } => {
                return check_body_subset(
                    &normalized_pure_bodies(checked, program, loaded, keys)?,
                    &bodies,
                );
            }
        };
        if !matches {
            return Err("linked provider bodies differ from the pinned native realization".into());
        }
        Ok(())
    }
}

fn check_body_subset(
    actual: &BTreeMap<Operation, Body>,
    expected: &BTreeMap<Operation, Body>,
) -> Result<(), String> {
    if actual.iter().all(|(operation, body)| {
        expected
            .get(operation)
            .is_some_and(|released| released.same_realization(body))
    }) {
        return Ok(());
    }
    Err("linked provider bodies differ from the pinned native realization".into())
}

fn normalized_pure_bodies(
    checked: &artifact::VerifiedArtifact<'_>,
    program: &Program,
    loaded: &Loaded,
    keys: OperationKeys,
) -> Result<BTreeMap<Operation, Body>, String> {
    normalized_bodies(
        checked.text,
        &checked.ranges,
        &checked.calls,
        &BTreeMap::new(),
        program,
        loaded,
        keys,
    )
}

fn normalized_heap_bodies(
    checked: &verify_image::native_host::CheckedHeap<'_>,
    program: &Program,
    loaded: &Loaded,
    keys: OperationKeys,
) -> Result<BTreeMap<Operation, Body>, String> {
    normalized_bodies(
        checked.image.image.text,
        &checked.linked.ranges,
        &checked.linked.calls,
        &checked.image.external_calls,
        program,
        loaded,
        keys,
    )
}

fn normalized_amd64_bodies(
    image: &crate::macho_amd64::SelfHosted<'_>,
    bound: &verify_image::amd64::Bound,
    program: &Program,
    loaded: &Loaded,
    keys: OperationKeys,
) -> Result<BTreeMap<Operation, Body>, String> {
    collect_bodies(bound.linked.ranges.keys().copied(), program, loaded, keys, |id| {
        link::amd64::normalize(image, bound, id, &program.functions[id], |callee| {
            Operation::for_body(&program.functions[callee], loaded, keys)
        })
    })
}

fn normalized_bodies(
    text: &[u8],
    ranges: &BTreeMap<usize, Range<usize>>,
    calls: &BTreeMap<usize, Vec<LinkedCall>>,
    imports: &BTreeMap<usize, Import>,
    program: &Program,
    loaded: &Loaded,
    keys: OperationKeys,
) -> Result<BTreeMap<Operation, Body>, String> {
    collect_bodies(ranges.keys().copied(), program, loaded, keys, |id| {
        Body::normalize(
            text,
            ranges[&id].clone(),
            &program.functions[id],
            &calls[&id],
            imports,
            |callee| Operation::for_body(&program.functions[callee], loaded, keys),
        )
    })
}

// The released form of each bound provider function, by its operation.
fn collect_bodies(
    functions: impl Iterator<Item = usize>,
    program: &Program,
    loaded: &Loaded,
    keys: OperationKeys,
    normalize: impl Fn(usize) -> Result<Body, String>,
) -> Result<BTreeMap<Operation, Body>, String> {
    let mut bodies = BTreeMap::new();
    for id in functions {
        if program.functions[id].representation_scope.is_none() {
            continue;
        }
        let operation = Operation::for_body(&program.functions[id], loaded, keys)?;
        let body = normalize(id)?;
        match bodies.entry(operation) {
            Entry::Vacant(entry) => {
                entry.insert(body);
            }
            Entry::Occupied(entry) if entry.get() == &body => {}
            Entry::Occupied(entry) => {
                return Err(format!(
                    "linked image has conflicting realizations of {}.{}",
                    entry.key().contract,
                    entry.key().name
                ));
            }
        }
    }
    if bodies.is_empty() {
        return Err("verified image reaches no selected provider body".into());
    }
    Ok(bodies)
}

fn write_evidence(output: &Path, bytes: &[u8], digest_label: &str) -> Result<(), String> {
    let digest = sha256(bytes);
    native::atomic_write(&absolute_path(output.to_path_buf())?, bytes)?;
    println!("{digest_label} {digest}");
    Ok(())
}

fn read_input(path: &Path) -> Result<Vec<u8>, String> {
    let file = File::open(path).map_err(|error| {
        if error.kind() == ErrorKind::NotFound {
            format!("missing pinned input {}", path.display())
        } else {
            format!("{}: {error}", path.display())
        }
    })?;
    artifact::read_file(path, file)
}

fn is_pin(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn distinct_pins(pins: Vec<String>) -> Result<BTreeSet<String>, String> {
    let mut distinct = BTreeSet::new();
    for pin in pins {
        if !is_pin(&pin) {
            return Err("--pin requires a lowercase SHA-256 digest".into());
        }
        if !distinct.insert(pin) {
            return Err("--pin repeats a provider release".into());
        }
    }
    Ok(distinct)
}

fn read_pinned(path: &Path, expected: &str) -> Result<Vec<u8>, String> {
    if !is_pin(expected) {
        return Err("expected a lowercase SHA-256 digest".into());
    }
    let bytes = read_input(path)?;
    if sha256(&bytes).to_string() != expected {
        return Err(format!(
            "{} differs from its approved SHA-256 pin",
            path.display()
        ));
    }
    Ok(bytes)
}

#[derive(Default)]
struct Options {
    root: Option<PathBuf>,
    fields: BTreeMap<&'static str, OsString>,
    artifacts: Vec<PathBuf>,
    pins: Vec<String>,
    heap: bool,
}

impl Options {
    // Provider evidence names the Darwin target of its native bodies.
    fn take_target(&mut self) -> Result<Target, String> {
        let Some(name) = self.fields.remove("--target") else {
            return Ok(Target::DarwinArm64);
        };
        match Target::parse(&name) {
            Some(target @ (Target::DarwinArm64 | Target::DarwinAmd64)) => Ok(target),
            _ => Err("provider evidence requires a macOS target".into()),
        }
    }

    fn parse(args: Vec<OsString>) -> Result<Self, String> {
        let mut args = args.into_iter();
        let mut options = Self::default();
        while let Some(arg) = args.next() {
            let flag = match arg.to_str() {
                Some("--heap") => {
                    if std::mem::replace(&mut options.heap, true) {
                        return Err("duplicate option --heap".into());
                    }
                    continue;
                }
                Some("-o" | "--output") => "--output",
                Some("--image") => "--image",
                Some("--artifact") => "--artifact",
                Some("--pin") => "--pin",
                Some("--caller-evidence") => "--caller-evidence",
                Some("--caller-pin") => "--caller-pin",
                Some("--compiler") => "--compiler",
                Some("--function") => "--function",
                Some("--stdout-control") => "--stdout-control",
                Some("--stdout-return-frames") => "--stdout-return-frames",
                Some("--probe-package") => "--probe-package",
                Some("--probe-image") => "--probe-image",
                Some("--target") => "--target",
                Some(flag) if flag.starts_with('-') => {
                    return Err(format!("unknown option {flag}"));
                }
                _ => {
                    if options.root.replace(PathBuf::from(arg)).is_some() {
                        return Err("expected only one package directory".into());
                    }
                    continue;
                }
            };
            let value = args
                .next()
                .ok_or_else(|| format!("missing value for {flag}"))?;
            match flag {
                "--artifact" => options.artifacts.push(value.into()),
                "--pin" => options
                    .pins
                    .push(value.into_string().map_err(|_| "invalid --pin digest")?),
                _ => {
                    if options.fields.insert(flag, value).is_some() {
                        return Err(format!("duplicate option {flag}"));
                    }
                }
            }
        }
        Ok(options)
    }

    fn take(&mut self, flag: &str) -> Result<OsString, String> {
        self.fields
            .remove(flag)
            .ok_or_else(|| format!("expected {flag}"))
    }

    fn take_path(&mut self, flag: &str) -> Result<PathBuf, String> {
        Ok(PathBuf::from(self.take(flag)?))
    }

    fn take_probe(&mut self) -> Result<Option<(String, linked_probe::Probe)>, String> {
        if !["--function", "--probe-package", "--probe-image"]
            .iter()
            .any(|flag| self.fields.contains_key(flag))
        {
            return Ok(None);
        }
        let name = self
            .take("--function")?
            .into_string()
            .map_err(|_| "--function requires a UTF-8 name")?;
        Ok(Some((
            name,
            linked_probe::Probe {
                package: self.take_path("--probe-package")?,
                image: self.take_path("--probe-image")?,
            },
        )))
    }

    fn take_audits(&mut self) -> Result<link::Audits, String> {
        Ok(link::Audits {
            stdout_control: self.take_stdout_control()?,
        })
    }

    fn take_stdout_control(
        &mut self,
    ) -> Result<Option<verify_image::native_stdout::Scope>, String> {
        let control = self.fields.remove("--stdout-control");
        let frames = self.fields.remove("--stdout-return-frames");
        if control.is_some() && frames.is_some() {
            return Err("choose one stdout control or return-frame scope".into());
        }
        let check_frames = frames.is_some();
        let Some(name) = control.or(frames) else {
            return Ok(None);
        };
        let name = name
            .into_string()
            .map_err(|_| "stdout scope requires a UTF-8 name")?;
        Ok(Some(verify_image::native_stdout::Scope {
            name,
            frames: check_frames,
        }))
    }

    fn take_pinned(&mut self, path_flag: &str, pin_flag: &str) -> Result<Vec<u8>, String> {
        let path = self.take_path(path_flag)?;
        let pin = self.take(pin_flag)?;
        let expected = pin
            .to_str()
            .filter(|pin| is_pin(pin))
            .ok_or_else(|| format!("{pin_flag} requires a lowercase SHA-256 digest"))?;
        read_pinned(&path, expected)
    }

    fn take_releases(&mut self) -> (Vec<PathBuf>, Vec<String>) {
        (
            std::mem::take(&mut self.artifacts),
            std::mem::take(&mut self.pins),
        )
    }

    fn take_approved_releases(&mut self, command: &str) -> Result<Vec<PathBuf>, String> {
        let (paths, pins) = self.take_releases();
        if !pins.is_empty() {
            return Err(format!("{command} reads approved pins from package.lock"));
        }
        Ok(paths)
    }

    fn finish(self) -> Result<(), String> {
        if self.heap {
            return Err("unexpected --heap for this command".into());
        }
        if !self.artifacts.is_empty() || !self.pins.is_empty() {
            return Err("unexpected --artifact or --pin for this command".into());
        }
        match self.fields.first_key_value() {
            Some((flag, _)) => Err(format!("unexpected option {flag} for this command")),
            None => Ok(()),
        }
    }
}

struct Encoder(Vec<u8>);

impl Encoder {
    fn new(magic: &[u8; 8], target: Target) -> Self {
        let mut bytes = Vec::from(*magic);
        bytes.extend_from_slice(target.name().as_bytes());
        Self(bytes)
    }

    fn append(&mut self, bytes: &[u8]) -> Result<(), String> {
        self.0
            .try_reserve(bytes.len())
            .map_err(|_| "could not grow provider evidence")?;
        self.0.extend_from_slice(bytes);
        Ok(())
    }

    fn count(&mut self, count: usize, max: usize) -> Result<(), String> {
        if count > max {
            return Err("evidence exceeds its item limit".into());
        }
        let count = u32::try_from(count).map_err(|_| "evidence count exceeds the wire format")?;
        self.append(&count.to_le_bytes())
    }

    fn field(&mut self, bytes: &[u8]) -> Result<(), String> {
        self.count(bytes.len(), WIRE_COUNT_MAX)?;
        self.append(bytes)
    }

    fn digest(&mut self, digest: Digest) -> Result<(), String> {
        self.append(digest.as_bytes())
    }

    fn snapshot<'a>(
        &mut self,
        manifest: &str,
        sources: impl Iterator<Item = (&'a str, &'a str)>,
    ) -> Result<(), String> {
        self.field(manifest.as_bytes())?;
        let sources: Vec<_> = sources.collect();
        self.count(sources.len(), WIRE_COUNT_MAX)?;
        for (path, source) in sources {
            self.field(path.as_bytes())?;
            self.field(source.as_bytes())?;
        }
        Ok(())
    }
}

struct Decoder<'a>(&'a [u8]);

impl<'a> Decoder<'a> {
    fn new(bytes: &'a [u8], magic: &[u8; 8], target: Target) -> Result<Self, String> {
        let bytes = bytes.strip_prefix(magic).ok_or("unknown evidence format")?;
        let bytes = bytes
            .strip_prefix(target.name().as_bytes())
            .ok_or("unexpected evidence target")?;
        Ok(Self(bytes))
    }

    fn take(&mut self, size: usize) -> Result<&'a [u8], String> {
        let (field, rest) = self.0.split_at_checked(size).ok_or("truncated evidence")?;
        self.0 = rest;
        Ok(field)
    }

    fn count(&mut self, max: usize) -> Result<usize, String> {
        let count = u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize;
        if count > max {
            return Err("evidence exceeds its item limit".into());
        }
        Ok(count)
    }

    fn field(&mut self, max: usize) -> Result<&'a [u8], String> {
        let size = self.count(max)?;
        self.take(size)
    }

    fn string(&mut self) -> Result<&'a str, String> {
        str::from_utf8(self.field(WIRE_COUNT_MAX)?).map_err(|_| "evidence text is not UTF-8".into())
    }

    fn digest(&mut self) -> Result<Digest, String> {
        Ok(Digest::from_bytes(self.take(32)?.try_into().unwrap()))
    }

    fn snapshot(&mut self) -> Result<Snapshot, String> {
        let manifest = self.string()?.to_owned();
        let sources = self.ordered(WIRE_COUNT_MAX, |bytes| {
            Ok((bytes.string()?.to_owned(), bytes.string()?.to_owned()))
        })?;
        Ok(Snapshot { manifest, sources })
    }

    fn ordered<K: Ord, V>(
        &mut self,
        max: usize,
        mut entry: impl FnMut(&mut Self) -> Result<(K, V), String>,
    ) -> Result<BTreeMap<K, V>, String> {
        let count = self.count(max)?;
        // Every record in this format consumes at least one four-byte
        // count/length field. Reject fabricated counts before visiting them.
        if count > self.0.len() / 4 {
            return Err("truncated evidence record collection".into());
        }
        let mut result = BTreeMap::new();
        for _ in 0..count {
            let (key, value) = entry(self)?;
            if result
                .last_key_value()
                .is_some_and(|(previous, _)| previous >= &key)
            {
                return Err("evidence keys are duplicated or unordered".into());
            }
            result.insert(key, value);
        }
        Ok(result)
    }

    fn finish(self) -> Result<(), String> {
        if !self.0.is_empty() {
            return Err("trailing bytes in evidence".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn provider_release_requires_a_supported_call_abi_revision() {
        let mut encoded = Encoder::new(PROVIDER_MAGIC, Target::DarwinArm64);
        encoded.append(&[4]).unwrap();
        let Err(error) = Release::decode(&encoded.0, Target::DarwinArm64) else {
            panic!("accepted an unknown provider call ABI");
        };
        assert_eq!(error, "unsupported provider call ABI revision");
        // Each revision belongs to the target whose bodies it describes.
        for (revision, target) in [(3, Target::DarwinArm64), (1, Target::DarwinAmd64)] {
            let mut encoded = Encoder::new(PROVIDER_MAGIC, target);
            encoded.append(&[revision]).unwrap();
            let Err(error) = Release::decode(&encoded.0, target) else {
                panic!("accepted another target's provider call ABI");
            };
            assert_eq!(error, "provider release call ABI differs from its target");
        }
    }

    #[test]
    fn register_call_abi_checks_widths_when_decoding() {
        for (arguments, result) in [([0, 1], 1), ([4, 5], 1), ([1, 1], 9)] {
            let mut encoded = Encoder::new(PROVIDER_MAGIC, Target::DarwinArm64);
            encoded.field(&arguments).unwrap();
            encoded.append(&[result]).unwrap();
            let mut decoded = Decoder::new(&encoded.0, PROVIDER_MAGIC, Target::DarwinArm64).unwrap();
            assert!(CallAbi::decode(&mut decoded, AbiRevision::Registers).is_err());
        }
    }

    #[test]
    fn provider_collections_and_fields_exceed_former_release_capacities() {
        let mut encoded = Encoder::new(PROVIDER_MAGIC, Target::DarwinArm64);
        encoded.count(2048, WIRE_COUNT_MAX).unwrap();
        for index in 0..2048 {
            encoded
                .field(format!("item-{index:04}").as_bytes())
                .unwrap();
            encoded.field(b"source").unwrap();
        }
        let contents = vec![19; 9 * 1024 * 1024];
        encoded.field(&contents).unwrap();

        let mut decoded = Decoder::new(&encoded.0, PROVIDER_MAGIC, Target::DarwinArm64).unwrap();
        let items = decoded
            .ordered(WIRE_COUNT_MAX, |input| {
                Ok((input.string()?.to_owned(), input.string()?.to_owned()))
            })
            .unwrap();
        assert_eq!(items.len(), 2048);
        assert_eq!(items.get("item-2047").unwrap(), "source");
        assert_eq!(decoded.field(WIRE_COUNT_MAX).unwrap(), contents);
        decoded.finish().unwrap();
    }

    #[test]
    fn forged_collection_counts_are_bounded_by_the_input_extent() {
        let mut encoded = Encoder::new(PROVIDER_MAGIC, Target::DarwinArm64);
        encoded.count(WIRE_COUNT_MAX, WIRE_COUNT_MAX).unwrap();
        let mut decoded = Decoder::new(&encoded.0, PROVIDER_MAGIC, Target::DarwinArm64).unwrap();
        let mut visited = false;
        let result: Result<BTreeMap<u8, u8>, _> = decoded.ordered(WIRE_COUNT_MAX, |_| {
            visited = true;
            Ok((0, 0))
        });
        assert!(!visited);
        assert!(
            result
                .unwrap_err()
                .contains("truncated evidence record collection")
        );
        if let Some(overflow) = WIRE_COUNT_MAX.checked_add(1) {
            assert!(encoded.count(overflow, usize::MAX).is_err());
        }
    }
}
