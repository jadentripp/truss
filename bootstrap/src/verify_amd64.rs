// Copyright Bret Taylor

//! Bind approved functions to the linked entries of an x86-64 macOS image,
//! starting at the entry adapter's call.
//!
//! Each private amd64 lowering emits one `call rel32` per checked call site
//! in source order, so the static site order proposes each binding. The
//! concrete execution then compares the reached target and arguments on
//! every call. A self-hosted image names its function ranges in its evidence.
//! A bootstrap image is regenerated from the program first, which places its
//! functions, and its own lowering is then validated in the same way.

#[path = "verify_amd64_host.rs"]
pub(crate) mod host;
#[path = "verify_amd64_probe.rs"]
pub(crate) mod probe;
#[path = "verify_amd64_stdout.rs"]
pub(crate) mod stdout;

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    ops::Range,
};

use super::{
    CallSite, LinkedFunctions, SourceCall, block_calls, check_rotate_site, provider_calls,
    scalar_check_order,
};
use crate::{
    amd64_decode::{self, Count, Instruction, Kind, Memory, Place, RSP, Shift},
    darwin_amd64::Adapter,
    host::Import,
    ir::{Callee, Program},
    macho_amd64::{self, Lowering, SelfHosted},
    native_validate::{self, LinkedCall, memory, rotate},
    target::Target,
};
use truss::digest::{Digest, sha256};

/// The checked parts of an image of either private lowering. A bootstrap
/// image must first be the regenerated object of the program, which places
/// its functions.
pub(crate) fn open<'a>(
    bytes: &'a [u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<SelfHosted<'a>, String> {
    if macho_amd64::Bound::read(bytes).is_ok_and(|bound| !bound.self_hosted()) {
        let functions = crate::native::darwin_amd64_function_ranges(bytes, program, lock, source)?;
        return macho_amd64::bootstrap(bytes, functions);
    }
    macho_amd64::self_hosted(bytes, lock, source)
}

/// The instructions of one function by their offset in `__text`.
pub(crate) fn decode_function(
    text: &[u8],
    range: &Range<usize>,
) -> Result<Vec<(usize, Instruction)>, String> {
    if range.end > text.len() {
        return Err("invalid native function range".into());
    }
    let mut instructions: Vec<(usize, Instruction)> = Vec::new();
    let mut at = range.start;
    while at < range.end {
        let instruction = amd64_decode::decode(text, at)
            .map_err(|error| format!("__text+{at:#x}: {error}"))?;
        at += instruction.length;
        // The bootstrap places a borrowed literal in the text. It loads the
        // address that follows a jump and jumps over the literal's bytes,
        // which no instruction can reach.
        if let Kind::Jump(resume) = instruction.kind
            && let Some((_, Instruction { kind: Kind::LoadCodeAddress { target, .. }, .. })) =
                instructions.last()
            && *target == at
            && (at..=range.end).contains(&resume)
        {
            instructions.push((at - instruction.length, instruction));
            at = resume;
            continue;
        }
        instructions.push((at - instruction.length, instruction));
    }
    if at != range.end {
        return Err("native function range splits an instruction".into());
    }
    Ok(instructions)
}

/// The instructions that a function can reach. The bootstrap's checks share
/// one trap beyond its functions. A branch there traps wherever the trap
/// lies, so each such trap joins the body after the function's own
/// instructions, which nothing may fall into.
pub(crate) fn decode_body(
    text: &[u8],
    range: &Range<usize>,
) -> Result<Vec<(usize, Instruction)>, String> {
    let mut instructions = decode_function(text, range)?;
    let mut traps = BTreeSet::new();
    for &(_, instruction) in &instructions {
        if let Kind::Jump(target) | Kind::Branch { target, .. } = instruction.kind
            && !range.contains(&target)
            && amd64_decode::traps_at(text, target)
        {
            traps.insert(target);
        }
    }
    if traps.is_empty() {
        return Ok(instructions);
    }
    if !matches!(
        instructions.last(),
        Some((_, Instruction { kind: Kind::Return | Kind::Jump(_) | Kind::Trap, .. }))
    ) {
        return Err("native function falls through its last instruction".into());
    }
    for at in traps {
        instructions.push((at, amd64_decode::decode(text, at)?));
    }
    Ok(instructions)
}

// The private convention returns at most this many words in registers.
const RESULT_REGISTER_WORDS: usize = 8;

/// The destination of a call in a position-independent function body.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum BodyTarget {
    Function(usize),
    Adapter(&'static str),
}

pub(crate) type NormalizedBody = (Vec<u8>, Vec<(usize, BodyTarget)>);

/// The position-independent bytes of a source-bound function. Its only
/// relocations are the displacements of its calls, by their offsets.
pub(crate) fn normalize_body(
    image: &SelfHosted<'_>,
    range: Range<usize>,
    calls: &[LinkedCall],
    bound: &Bound,
) -> Result<NormalizedBody, String> {
    let mut normalized = image
        .text
        .get(range.clone())
        .ok_or("invalid linked function range")?
        .to_vec();
    let functions: BTreeMap<_, _> = calls
        .iter()
        .map(|call| (range.start + call.offset, call.function))
        .collect();
    let mut relocations = Vec::new();
    for (at, instruction) in decode_function(image.text, &range)? {
        if !matches!(instruction.kind, Kind::Call(_)) {
            continue;
        }
        let target = match (functions.get(&at), bound.adapters.get(&at)) {
            (Some(&id), _) => BodyTarget::Function(id),
            (None, Some(adapter)) => BodyTarget::Adapter(adapter.name),
            (None, None) => return Err("call has no verified relocation target".into()),
        };
        let offset = at - range.start;
        normalized[offset + 1..offset + 5].fill(0);
        relocations.push((offset, target));
    }
    Ok((normalized, relocations))
}

pub(crate) struct Bound {
    pub(crate) linked: LinkedFunctions,
    /// Each call that leaves the program text, by the offset of its `call`,
    /// with the audited adapter it reaches.
    pub(crate) adapters: BTreeMap<usize, &'static Adapter>,
}

/// Bind an import-free call graph.
pub(crate) fn bind(image: &SelfHosted<'_>, program: &Program) -> Result<LinkedFunctions, String> {
    Ok(bind_graph(image, program, false)?.linked)
}

/// Bind a call graph whose functions can also reach audited host adapters.
pub(crate) fn bind_scoped(image: &SelfHosted<'_>, program: &Program) -> Result<Bound, String> {
    bind_graph(image, program, true)
}

/// Bind a caller object, whose stubbed functions are single traps that a
/// released provider body replaces.
pub(crate) fn bind_caller(
    image: &SelfHosted<'_>,
    program: &Program,
    stubs: &BTreeSet<usize>,
) -> Result<Bound, String> {
    bind_stubbed(image, program, true, Some(stubs))
}

fn bind_graph(image: &SelfHosted<'_>, program: &Program, scoped: bool) -> Result<Bound, String> {
    bind_stubbed(image, program, scoped, None)
}

/// The inline rotate that an instruction of the self-hosted lowering forms.
/// The x86-64 macOS lowering replaces a call of the rotate leaf with a
/// literal amount by a rotate of the top operand slot, and no other
/// operation of the lowering rotates.
pub(crate) fn inline_rotate(instruction: Instruction) -> Option<rotate::Literal> {
    match instruction.kind {
        Kind::Shift {
            operation: Shift::RotateRight,
            width: width @ (32 | 64),
            operand: Place::Memory(Memory { base: Some(RSP), index: None, displacement: 0 }),
            count: Count::Immediate(amount),
        } => Some(rotate::Literal { width, amount, source: 0, destination: 0, xor_with: None }),
        _ => None,
    }
}

// ud2
const STUB: [u8; 2] = [0x0f, 0x0b];

// What a source call became in the linked text.
enum NativeCall<'a> {
    Entry(&'a Range<usize>),
    Rotate(rotate::Literal),
}

fn bind_stubbed(
    image: &SelfHosted<'_>,
    program: &Program,
    scoped: bool,
    stubs: Option<&BTreeSet<usize>>,
) -> Result<Bound, String> {
    let entries: BTreeMap<_, _> = image
        .functions
        .iter()
        .map(|range| (range.start, range))
        .collect();
    let entry = entries
        .get(&image.entry)
        .copied()
        .ok_or("amd64 entry adapter does not reach a declared function entry")?;
    let entry_id = program.executable_entry()?;
    let mut bound = BTreeMap::from([(entry_id, entry.clone())]);
    let mut owners = BTreeMap::from([(entry.start, entry_id)]);
    let mut calls = BTreeMap::new();
    let mut adapters = BTreeMap::new();
    let mut pending = vec![entry_id];
    while let Some(id) = pending.pop() {
        let function = program
            .functions
            .get(id)
            .ok_or("unknown approved function")?;
        let range = bound[&id].clone();
        if let Some(stubs) = stubs {
            let stubbed = image.text[range.clone()] == STUB;
            if stubs.contains(&id) {
                if !stubbed {
                    return Err(format!(
                        "caller object lacks a trap stub for {}",
                        function.name
                    ));
                }
                calls.insert(id, Vec::new());
                continue;
            }
            if stubbed {
                return Err(format!(
                    "caller object unexpectedly stubs {}",
                    function.name
                ));
            }
        }
        let expected = if scoped {
            let mut sites = Vec::new();
            block_calls(&function.body, &mut sites);
            let mut targets = Vec::new();
            for site in sites {
                match site {
                    CallSite::Call(Callee::Function(function), amount) => {
                        targets.push(SourceCall { function, amount })
                    }
                    CallSite::Call(Callee::ParallelEach(id), _) => {
                        targets.extend([SourceCall::direct(id), SourceCall::direct(id)])
                    }
                    CallSite::Call(Callee::Spawn { worker, .. }, _) => {
                        targets.push(SourceCall::direct(worker))
                    }
                    CallSite::Call(
                        Callee::Mutex(crate::ir::MutexOperation::Create { invariant, .. }),
                        _,
                    ) => {
                        targets
                            .extend([SourceCall::direct(invariant), SourceCall::direct(invariant)]);
                    }
                    CallSite::Call(
                        Callee::Mutex(crate::ir::MutexOperation::Update { callback, .. }),
                        _,
                    ) => targets.push(SourceCall::direct(callback)),
                    _ => {}
                }
            }
            targets
        } else {
            provider_calls(function, false)?
        };
        let mut actual = Vec::new();
        let mut starts = BTreeSet::new();
        let instructions = decode_function(image.text, &range)
            .map_err(|error| format!("linked body of {}: {error}", function.name))?;
        for &(at, instruction) in &instructions {
            starts.insert(at);
            if let Some(literal) = inline_rotate(instruction)
                && image.lowering == Lowering::SelfHosted
            {
                actual.push((at - range.start, NativeCall::Rotate(literal)));
                continue;
            }
            let Kind::Call(destination) = instruction.kind else {
                continue;
            };
            if let Some(&target) = entries.get(&destination) {
                actual.push((at - range.start, NativeCall::Entry(target)));
            } else if let Some(&adapter) = image.adapters.get(&destination).filter(|_| scoped) {
                adapters.insert(at, adapter);
            } else {
                return Err("native call does not reach a declared function entry".into());
            }
        }
        for (index, &(at, instruction)) in instructions.iter().enumerate() {
            let (Kind::Jump(target)
            | Kind::Branch { target, .. }
            | Kind::LoadCodeAddress { target, .. }) = instruction.kind
            else {
                continue;
            };
            // A literal's address is the end of the jump over its bytes.
            let literal = matches!(instruction.kind, Kind::LoadCodeAddress { .. })
                && instructions.get(index + 1).is_some_and(|&(jump, next)| {
                    matches!(next.kind, Kind::Jump(_)) && jump + next.length == target
                });
            if !literal
                && !starts.contains(&target)
                && !amd64_decode::traps_at(image.text, target)
            {
                return Err(format!(
                    "native branch at __text+{at:#x} leaves the instructions of {}",
                    function.name
                ));
            }
        }
        if expected.len() != actual.len() {
            return Err(format!(
                "native call sites differ from approved function {}",
                function.name
            ));
        }
        let mut sites = Vec::new();
        for (source, (offset, native)) in expected.into_iter().zip(actual) {
            let callee = source.function;
            let target = match native {
                NativeCall::Entry(target) => target,
                NativeCall::Rotate(literal) => {
                    check_rotate_site(program, &source, literal)?;
                    sites.push(LinkedCall {
                        offset,
                        function: callee,
                        rotate: Some(literal),
                        record_probe: None,
                    });
                    continue;
                }
            };
            if bound
                .get(&callee)
                .is_some_and(|previous| previous != target)
                || owners
                    .get(&target.start)
                    .is_some_and(|&previous| previous != callee)
            {
                return Err("native calls disagree on the entry of an approved function".into());
            }
            if let std::collections::btree_map::Entry::Vacant(entry) = bound.entry(callee) {
                entry.insert(target.clone());
                owners.insert(target.start, callee);
                pending.push(callee);
            }
            sites.push(LinkedCall::direct(offset, callee));
        }
        calls.insert(id, sites);
    }
    Ok(Bound {
        linked: LinkedFunctions {
            ranges: bound,
            calls,
        },
        adapters,
    })
}

fn report(
    heading: &str,
    scope: &str,
    program: &Program,
    ranges: &BTreeMap<usize, Range<usize>>,
    bytes: &[u8],
    lock: Digest,
    source: Digest,
) -> String {
    let functions = ranges
        .iter()
        .map(|(&id, range)| {
            format!(
                "function {} at __text+{:#x}..{:#x}\n",
                program.functions[id].name, range.start, range.end
            )
        })
        .collect::<String>();
    format!(
        "{heading}\n\
         target {}\n\
         scope {scope}\n\
         {functions}\
         image-sha256 {}\n\
         source-sha256 {source}\n\
         lock-sha256 {lock}",
        Target::DarwinAmd64.name(),
        sha256(bytes),
    )
}

// Validate each function of a scalar call graph after its callees.
fn verify_scalar(
    image: &SelfHosted<'_>,
    program: &Program,
    linked: &LinkedFunctions,
) -> Result<(), String> {
    let entry = &program.functions[program.executable_entry()?];
    if entry.parameters != 0 || entry.result != crate::ir::Ty::Unsigned(8) {
        return Err("native scalar verification requires main() -> UInt8".into());
    }
    verify_scalar_scope(image, program, linked, |_| true)
}

/// Validate the selected functions of a scalar call graph after their callees.
pub(crate) fn verify_scalar_scope(
    image: &SelfHosted<'_>,
    program: &Program,
    linked: &LinkedFunctions,
    selected: impl Fn(usize) -> bool,
) -> Result<(), String> {
    let LinkedFunctions { ranges, calls } = linked;
    for id in scalar_check_order(ranges, calls, selected)? {
        let function = &program.functions[id];
        native_validate::validate_composed_amd64(
            function,
            image.text,
            ranges[&id].clone(),
            &calls[&id],
            &program.functions,
            image.lowering,
        )
        .map_err(|error| format!("linked body differs from {}: {error}", function.name))?;
    }
    Ok(())
}

/// Validate `main` in a sealed image: a scalar call graph for every
/// admitted input, and any other closed call graph by its one execution.
pub(crate) fn verify_program_bytes(
    bytes: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<String, String> {
    Ok(check_program_bytes(bytes, program, lock, source)?.report)
}

/// A closed image with the functions that its verification covered.
pub(crate) struct CheckedProgram<'a> {
    pub(crate) image: SelfHosted<'a>,
    pub(crate) linked: LinkedFunctions,
    pub(crate) report: String,
}

pub(crate) fn check_program_bytes<'a>(
    bytes: &'a [u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<CheckedProgram<'a>, String> {
    let image = open(bytes, program, lock, source)?;
    let mut linked = bind(&image, program)?;
    // Every argument word travels in an operand slot. Only a result beyond
    // the result registers changes the shape of a call.
    let shapes = |linked: &LinkedFunctions| {
        let bound = || linked.ranges.keys().map(|&id| &program.functions[id]);
        let borrowed = bound().any(|function| {
            function.locals[..function.parameters]
                .iter()
                .any(|ty| ty.borrow_mutability().is_some())
        });
        let wide = bound().any(|function| {
            function.result.words() > RESULT_REGISTER_WORDS
                || function.locals[..function.parameters]
                    .iter()
                    .map(|ty| ty.words())
                    .sum::<usize>()
                    > RESULT_REGISTER_WORDS
        });
        let indirect = bound().any(|function| function.result.words() > RESULT_REGISTER_WORDS);
        (borrowed, wide, indirect)
    };
    let (borrowed, wide, _) = shapes(&linked);
    // The symbolic scalar machine does not admit an inline rotate.
    let rotates = linked.calls.values().flatten().any(|call| call.rotate.is_some());
    if !borrowed && !wide && !rotates {
        // A scalar call graph is validated for every admitted input.
        verify_scalar(&image, program, &linked)?;
        let caller = &program.functions[program.executable_entry()?];
        let heading = if let [callee] = caller.calls.as_slice() {
            format!("verified main's call to {}", program.functions[*callee].name)
        } else {
            "verified main and its scalar call graph".into()
        };
        let scope =
            "import-free entry call graph with scalar inputs satisfying declared preconditions";
        let report = report(&heading, scope, program, &linked.ranges, bytes, lock, source);
        return Ok(CheckedProgram {
            image,
            linked,
            report,
        });
    }
    let executed =
        memory::verify_program_amd64(
        image.text,
        program,
        &linked.ranges,
        &linked.calls,
        image.lowering,
    )?;
    linked.ranges.retain(|id, _| executed.contains(id));
    let (borrowed, _, indirect) = shapes(&linked);
    let heading = if indirect {
        "verified main and its linked wide calls"
    } else if borrowed {
        "verified main and its linked borrowed calls"
    } else {
        "verified main's closed execution"
    };
    let mut properties = vec![
        "one closed import-free entry execution",
        if indirect {
            "linked operand-slot arguments, register results, and indirect results"
        } else {
            "linked operand-slot arguments and register results"
        },
    ];
    if borrowed {
        properties.push("borrowed storage and effects");
    }
    properties.push("return or trap");
    let scope = format!(
        "{}\npremises uninterrupted x86-64 execution and mapped, aligned stack space",
        properties.join(", ")
    );
    let report = report(heading, &scope, program, &linked.ranges, bytes, lock, source);
    Ok(CheckedProgram {
        image,
        linked,
        report,
    })
}

/// Validate each mapping scenario of `main` in a sealed image.
pub(crate) fn verify_heap_bytes(
    bytes: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<String, String> {
    Ok(check_heap_bytes(bytes, program, lock, source)?.report)
}

pub(crate) struct CheckedHeap<'a> {
    pub(crate) image: SelfHosted<'a>,
    pub(crate) bound: Bound,
    pub(crate) executed: BTreeSet<usize>,
    pub(crate) report: String,
}

pub(crate) fn check_heap_bytes<'a>(
    bytes: &'a [u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<CheckedHeap<'a>, String> {
    let image = open(bytes, program, lock, source)?;
    let bound = bind_scoped(&image, program)?;
    let mut imports = BTreeSet::new();
    for adapter in bound.adapters.values() {
        imports.insert(match adapter.name {
            "memory_map" | "runtime_map" => Import::Mmap,
            "memory_unmap" | "runtime_unmap" => Import::MemoryUnmap,
            _ => return Err("closed heap verification admits mapping and unmapping imports".into()),
        });
    }
    let execution = memory::verify_heap_amd64(
        image.text,
        program,
        &bound.linked.ranges,
        &bound.linked.calls,
        &bound.adapters,
        image.lowering,
    )?;
    let scenarios = execution.scenarios;
    let mut report = format!(
        "verified {} closed linked heap scenarios\ntarget {}\n\
         scope linked execution from main, allocation identities and extents, borrowed bytes, release, and return\n\
         model all eligible mappings succeed, then each baseline request fails individually\n\
         limits {} bytes per mapping and {} eligible mapping requests per execution\n\
         premises valid zero-filled private mappings of the requested bounded size, \
         successful unmapping of live extents, the audited mapping adapters, \
         and uninterrupted x86-64 execution with an aligned mapped stack\n",
        scenarios.len(),
        Target::DarwinAmd64.name(),
        memory::MAX_ALLOCATION_BYTES,
        memory::MAX_HEAP_REQUESTS,
    );
    if scenarios
        .iter()
        .any(|scenario| scenario.typed_accesses != 0)
    {
        writeln!(report, "typed heap scope initialized element access by allocation, offset, bytes, and direction").unwrap();
    }
    for scenario in scenarios {
        let outcome = scenario.failed_request.map_or_else(
            || "all allocations succeed".to_owned(),
            |request| format!("allocation request {request} fails"),
        );
        writeln!(
            report,
            "scenario {outcome}, {} mapped, {} released, exit {}",
            scenario.mappings, scenario.releases, scenario.exit
        )
        .unwrap();
        if scenario.typed_accesses != 0 {
            writeln!(
                report,
                "checked {} typed heap element accesses",
                scenario.typed_accesses
            )
            .unwrap();
        }
    }
    let assumptions: BTreeSet<_> = imports.iter().map(|import| import.assumption()).collect();
    for assumption in assumptions {
        writeln!(report, "assumption {assumption}").unwrap();
    }
    write!(
        report,
        "image-sha256 {}\nsource-sha256 {source}\nlock-sha256 {lock}",
        sha256(bytes),
    )
    .unwrap();
    Ok(CheckedHeap {
        image,
        bound,
        executed: execution.functions,
        report,
    })
}

/// Validate the linked body of one function for every valid call. A scalar
/// function's direct calls return abstract scalars after meeting their
/// requirements. A function that borrows a byte slice or a record is checked
/// with its admitted callees against the borrowed region.
pub(crate) fn verify_function_bytes(
    bytes: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
    function_name: &str,
) -> Result<String, String> {
    let image = open(bytes, program, lock, source)?;
    let mut matches = program
        .functions
        .iter()
        .enumerate()
        .filter(|(_, function)| function.name == function_name);
    let (id, function) = matches
        .next()
        .ok_or_else(|| format!("unknown approved function {function_name}"))?;
    if matches.next().is_some() {
        return Err(format!(
            "approved function name {function_name} is ambiguous"
        ));
    }
    let linked = bind_scoped(&image, program)?.linked;
    let range = linked.ranges.get(&id).ok_or_else(|| {
        format!("approved function {function_name} is outside the linked call graph")
    })?;
    let scalar = function.locals[..function.parameters]
        .iter()
        .all(|ty| ty.borrow_mutability().is_none());
    let claim = if scalar {
        if linked.calls[&id].iter().any(|call| call.rotate.is_some()) {
            return Err("symbolic scalar validation does not admit an inline rotate".into());
        }
        native_validate::validate_composed_amd64(
            function,
            image.text,
            range.clone(),
            &linked.calls[&id],
            &program.functions,
            image.lowering,
        )
        .map_err(|error| format!("linked scalar body differs from {function_name}: {error}"))?;
        format!(
            "scope selected scalar function's return, traps, direct call arguments, local stack accesses, and frame restoration\n\
             premises valid call with zero-extended scalar arguments in {} and enough aligned writable stack\n",
            image.lowering.arguments(),
        )
    } else {
        memory_claim(image.text, program, id, range.clone(), &linked, image.lowering)?
    };
    Ok(format!(
        "verified linked x86-64 body of {function_name} at __text+{:#x}..{:#x}\n\
         target {}\n\
         {claim}\
         establishing these premises is the caller's responsibility\n\
         image-sha256 {}\n\
         source-sha256 {source}\n\
         lock-sha256 {lock}",
        range.start,
        range.end,
        Target::DarwinAmd64.name(),
        sha256(bytes),
    ))
}

// The claim of a function that borrows a byte slice or a record.
fn memory_claim(
    text: &[u8],
    program: &Program,
    id: usize,
    range: Range<usize>,
    linked: &LinkedFunctions,
    lowering: Lowering,
) -> Result<String, String> {
    use memory::Premise;
    let function = &program.functions[id];
    let function_name = &function.name;
    if function_name == "fingerprint_compositional"
        || (function_name == "fingerprint"
            && function.representation_scope.is_some()
            && crate::core_derivation::check_fingerprint_model(program, id).is_ok())
    {
        return memory::byte_fingerprint_amd64::verify(text, program, id, linked, lowering).map_err(
            |error| format!("linked byte fingerprint differs from {function_name}: {error}"),
        );
    }
    if function_name == "publish_vacancy" {
        return memory::word_fill_amd64::verify_store(text, program, id, linked, lowering).map_err(|error| {
            format!("linked vacancy store differs from {function_name}: {error}")
        });
    }
    if memory::word_fill::admits(function) {
        return memory::word_fill_amd64::verify(text, program, id, linked, lowering)
            .map_err(|error| format!("linked word fill differs from {function_name}: {error}"));
    }
    if memory::record_probe::admits(function) {
        return memory::record_probe_amd64::verify(text, program, id, linked, lowering).map_err(|error| {
            format!("linked cyclic record probe differs from {function_name}: {error}")
        });
    }
    let cache_step = function_name == "proof_cache_decode_step";
    let premise = if cache_step || memory::is_byte_slice(function) {
        memory::verify_linked_slice_amd64(
            text,
            program,
            id,
            linked,
            cache_step.then_some(memory::SliceSpec::CacheStep),
            lowering,
        )
    } else {
        memory::verify_record_amd64(text, program, id, range, linked, lowering)
    }
    .map_err(|error| format!("linked memory body differs from {function_name}: {error}"))?;
    let storage = match premise {
        Premise::ByteSlice => {
            "a readable initialized byte slice with a nonwrapping extent of the supplied length"
        }
        Premise::MutableByteSlice => {
            "an exclusive mutable borrow of a live initialized byte slice with a nonwrapping extent of the supplied length"
        }
        Premise::MutableRecord => {
            "a live initialized aligned record in its approved C1 layout and an exclusive mutable borrow"
        }
        Premise::ReadOnlyRecord => {
            "a live initialized aligned record in its approved C1 layout and a read-only borrow"
        }
    };
    let model = if cache_step {
        "model Lean CacheStep decoder, all four return fields\n"
    } else {
        ""
    };
    let requires = if function.proof.requires.is_empty() {
        ""
    } else {
        "premise selected function's declared requires clauses hold\n"
    };
    let frame = if memory::has_frame_guarantee(function) {
        "frame write occurrence matches the typed execution\n"
    } else {
        ""
    };
    let arguments = lowering.arguments();
    Ok(format!(
        "scope selected function's returns, traps, memory bounds, effects, and final borrowed memory\n\
         {frame}\
         {model}\
         premises valid call with zero-extended scalar arguments in {arguments}, enough aligned writable stack for this function and its nested calls, and {storage}. Borrowed storage has representable addresses and is disjoint from those stack frames.\n\
         {requires}",
    ))
}

/// The part of a sealed image that a verification covers.
#[derive(Clone, Copy)]
pub(crate) enum Scope<'a> {
    /// The linked body of one function.
    Function(&'a str),
    /// One function and its callees, matched to a checked closed heap probe.
    Probe(&'a str, &'a crate::linked_probe::Probe),
    /// The closed, import-free execution of `main`.
    Closed,
    /// Each mapping scenario of `main`.
    Heap,
    /// The host call sites of the bound functions.
    Host,
    /// The host call sites, and each mutex predicate and update.
    Mutex,
}

pub(crate) fn verify(
    bytes: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
    scope: Scope<'_>,
) -> Result<String, String> {
    match scope {
        Scope::Function(name) => verify_function_bytes(bytes, program, lock, source, name),
        Scope::Probe(name, probe) => probe::verify_bytes(bytes, program, lock, source, name, probe),
        Scope::Closed => verify_program_bytes(bytes, program, lock, source),
        Scope::Heap => verify_heap_bytes(bytes, program, lock, source),
        Scope::Host => host::verify_bytes(bytes, program, lock, source, false),
        Scope::Mutex => host::verify_bytes(bytes, program, lock, source, true),
    }
}
