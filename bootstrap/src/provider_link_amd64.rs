// Copyright Bret Taylor

//! Link verified release bodies into a self-hosted x86-64 macOS caller.
//!
//! A released body is position independent except for the displacements of
//! its calls. The caller object keeps each released operation as one trap,
//! and its own functions keep their linked instructions.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

use truss::digest::Digest;

use super::{
    super::{Body, CallAbi, Destination, Operation},
    Audits, Mode, check_released_callees,
};
use crate::{
    elf_amd64::{Call, CallTarget, Object},
    host::Import,
    ir::{Function, Program},
    macho_amd64::{self, ENTRY_BYTES, SelfHosted},
    package::Loaded,
    verify_image::{
        self,
        amd64::{self, BodyTarget, Bound},
    },
};

// call rel32 with an unresolved displacement.
const CALL: [u8; 5] = [0xe8, 0, 0, 0, 0];

struct Part {
    instructions: Vec<u8>,
    // Function IDs preserve the caller's distinct bindings even when two
    // approved operations have the same release key.
    relocations: Vec<(usize, BodyTarget)>,
}

// The adapters that a released heap body can reach.
fn heap_adapter(import: Import) -> Option<&'static str> {
    match import {
        Import::MemoryMap | Import::MemoryUnmap => Some(import.name()),
        _ => None,
    }
}

fn heap_import(adapter: &str) -> Option<Import> {
    [Import::MemoryMap, Import::MemoryUnmap]
        .into_iter()
        .find(|import| import.name() == adapter)
}

/// The released form of a linked provider function.
pub(in crate::provider_artifact) fn normalize(
    image: &SelfHosted<'_>,
    bound: &Bound,
    id: usize,
    function: &Function,
    operation: impl Fn(usize) -> Result<Operation, String>,
) -> Result<Body, String> {
    let (instructions, relocations) = amd64::normalize_body(
        image,
        bound.linked.ranges[&id].clone(),
        &bound.linked.calls[&id],
        bound,
    )?;
    let relocations = relocations
        .into_iter()
        .map(|(offset, target)| {
            let destination = match target {
                BodyTarget::Function(id) => Destination::Function(operation(id)?),
                BodyTarget::Adapter(adapter) => Destination::Import(
                    heap_import(adapter).ok_or("provider body has a non-heap import")?,
                ),
            };
            Ok((offset, destination))
        })
        .collect::<Result<_, String>>()?;
    Ok(Body {
        abi: Some(CallAbi::for_function(function)?),
        instructions,
        relocations,
    })
}

/// Check that a released body is well formed x86-64 code whose calls are
/// exactly its relocations and whose branches stay inside it.
pub(in crate::provider_artifact) fn check_released_body(body: &Body) -> Result<(), String> {
    let range = 0..body.instructions.len();
    let instructions = amd64::decode_function(&body.instructions, &range)
        .map_err(|error| format!("invalid released provider body: {error}"))?;
    let starts: BTreeSet<_> = instructions.iter().map(|&(at, _)| at).collect();
    let mut calls = BTreeSet::new();
    for (at, instruction) in instructions {
        use crate::amd64_decode::Kind;
        match instruction.kind {
            Kind::Call(_) => {
                if body.instructions[at..at + 5] != CALL {
                    return Err("provider relocation does not name its canonical opcode".into());
                }
                calls.insert(at);
            }
            Kind::Jump(target) | Kind::Branch { target, .. }
                if !starts.contains(&target) =>
            {
                return Err("released provider body branches outside its instructions".into());
            }
            Kind::LoadCodeAddress { .. } | Kind::CallRegister(_) | Kind::CallMemory(_) => {
                return Err("released provider body forms a code address".into());
            }
            _ => {}
        }
    }
    if !body.relocations.keys().copied().eq(calls) {
        return Err("released provider calls differ from their relocations".into());
    }
    Ok(())
}

fn released_part(
    program: &Program,
    loaded: &Loaded,
    id: usize,
    operation: &Operation,
    body: &Body,
    heap: bool,
    releases: &BTreeMap<Operation, Body>,
) -> Result<Part, String> {
    body.check_abi(&program.functions[id])?;
    check_released_body(body)?;
    let expected = verify_image::provider_calls(&program.functions[id], heap)?;
    let mut calls = expected.into_iter();
    let mut relocations = Vec::with_capacity(body.relocations.len());
    // A call with a literal rotate amount has no relocation. Its rotate
    // takes the call's place in source order.
    let range = 0..body.instructions.len();
    let rotates: BTreeMap<_, _> = amd64::decode_function(&body.instructions, &range)?
        .into_iter()
        .filter_map(|(at, instruction)| Some((at, amd64::inline_rotate(instruction)?)))
        .collect();
    let mut rotates = rotates.into_iter().peekable();
    let mut check_rotates = |before: usize, calls: &mut std::vec::IntoIter<_>| -> Result<(), String> {
        while let Some((_, rotate)) = rotates.next_if(|&(at, _)| at < before) {
            let call = calls.next().ok_or("released body has an unexpected inline rotate")?;
            verify_image::check_rotate_site(program, &call, rotate)?;
        }
        Ok(())
    };
    for (&offset, target) in &body.relocations {
        check_rotates(offset, &mut calls)?;
        let target = match target {
            Destination::Trap => {
                return Err("released x86-64 body names a shared trap".into());
            }
            Destination::Import(import) => BodyTarget::Adapter(
                heap_adapter(*import)
                    .filter(|_| heap)
                    .ok_or("released body reaches a host operation outside a heap release")?,
            ),
            Destination::Function(expected) => {
                let callee = calls
                    .next()
                    .ok_or("released body has an unexpected call")?
                    .function;
                let actual = Operation::for_function(program, loaded, callee)?;
                if actual != *expected {
                    return Err(format!(
                        "released call destination differs from approved source in {operation:?}"
                    ));
                }
                if !releases.contains_key(expected) {
                    return Err(format!(
                        "approved releases lack native body for {expected:?}"
                    ));
                }
                BodyTarget::Function(callee)
            }
        };
        relocations.push((offset, target));
    }
    check_rotates(usize::MAX, &mut calls)?;
    if calls.next().is_some() {
        return Err(format!(
            "released body lacks an approved call in {operation:?}"
        ));
    }
    Ok(Part {
        instructions: body.instructions.clone(),
        relocations,
    })
}

pub(super) fn realize(
    caller: &[u8],
    source_lock: Digest,
    loaded: &Loaded,
    program: &Program,
    releases: &BTreeMap<Operation, Body>,
    mode: Mode<'_>,
) -> Result<Vec<u8>, String> {
    let image = macho_amd64::self_hosted(caller, source_lock, loaded.source_id)?;
    let stubs: BTreeSet<_> = program
        .functions
        .iter()
        .enumerate()
        .filter_map(|(id, function)| mode.stubs(function, loaded).then_some(id))
        .collect();
    let caller = amd64::bind_caller(&image, program, &stubs)?;
    let mut parts = BTreeMap::new();
    let heap = !matches!(mode, Mode::Legacy);
    let entry = program.executable_entry()?;
    let mut pending = vec![entry];
    while let Some(id) = pending.pop() {
        if parts.contains_key(&id) {
            continue;
        }
        let operation = program.functions[id]
            .representation_scope
            .map(|_| Operation::for_function(program, loaded, id))
            .transpose()?;
        let provider = operation
            .as_ref()
            .and_then(|operation| releases.get(operation).map(|body| (operation, body)));
        let part = if let Some((operation, body)) = provider {
            released_part(program, loaded, id, operation, body, heap, releases)?
        } else {
            if stubs.contains(&id) {
                let function = &program.functions[id];
                return Err(operation
                    .ok_or("provider stub does not name a released operation")?
                    .missing_body(function, releases));
            }
            let range = caller
                .linked
                .ranges
                .get(&id)
                .ok_or("caller object lacks a called function")?;
            let calls = caller
                .linked
                .calls
                .get(&id)
                .ok_or("caller object lacks bound call sites")?;
            let (instructions, relocations) =
                amd64::normalize_body(&image, range.clone(), calls, &caller)?;
            Part {
                instructions,
                relocations,
            }
        };
        pending.extend(
            part.relocations
                .iter()
                .filter_map(|(_, target)| match target {
                    BodyTarget::Function(id) => Some(*id),
                    BodyTarget::Adapter(_) => None,
                }),
        );
        parts.insert(id, part);
    }
    let object = assemble(&parts, entry)?;
    let ranges: Vec<_> = object
        .functions
        .iter()
        .zip(parts.values())
        .map(|(&start, part)| {
            ENTRY_BYTES + start..ENTRY_BYTES + start + part.instructions.len()
        })
        .collect();
    let symbols = macho_amd64::host_symbols(&object)?;
    let evidence =
        macho_amd64::self_hosted_evidence(loaded.lock_id, loaded.source_id, &ranges, &symbols)?;
    Ok(macho_amd64::link(&object, &evidence, &[])?.image)
}

// Lay the parts out in function order and name each call's destination.
fn assemble(parts: &BTreeMap<usize, Part>, entry: usize) -> Result<Object, String> {
    let mut text = Vec::new();
    let mut functions = Vec::with_capacity(parts.len());
    let mut index = BTreeMap::new();
    for (&id, part) in parts {
        index.insert(id, functions.len());
        functions.push(text.len());
        text.try_reserve(part.instructions.len())
            .map_err(|_| "could not allocate linked provider text")?;
        text.extend_from_slice(&part.instructions);
    }
    let mut calls = Vec::new();
    for (part, &start) in parts.values().zip(&functions) {
        for (offset, target) in &part.relocations {
            let site = start + offset;
            if text.get(site..site + 5) != Some(&CALL) {
                return Err("provider relocation requires its canonical opcode".into());
            }
            let target = match target {
                BodyTarget::Function(id) => CallTarget::Local(
                    *index
                        .get(id)
                        .ok_or("provider relocation lacks a defined destination")?,
                ),
                BodyTarget::Adapter(adapter) => CallTarget::Adapter(adapter),
            };
            calls.push(Call {
                offset: site,
                target,
            });
        }
    }
    let entry = functions[*index.get(&entry).ok_or("missing caller entry")?];
    Ok(Object {
        text,
        entry,
        functions,
        calls,
    })
}

pub(super) fn check(
    bytes: &[u8],
    loaded: &Loaded,
    program: &Program,
    releases: &BTreeMap<Operation, Body>,
    mode: Mode<'_>,
    audits: &Audits,
) -> Result<String, String> {
    // Check that the final image actually binds the declared destinations.
    // Compare every statically linked provider body, including untaken calls.
    let image = macho_amd64::self_hosted(bytes, loaded.lock_id, loaded.source_id)?;
    let hosted = !image.adapters.is_empty();
    let bound = if hosted {
        amd64::bind_scoped(&image, program)?
    } else {
        Bound {
            linked: amd64::bind(&image, program)?,
            adapters: BTreeMap::new(),
        }
    };
    let mut selected_providers = BTreeSet::new();
    let mut scalar_providers = BTreeSet::new();
    let mut provider_ranges = String::new();
    for (&id, range) in &bound.linked.ranges {
        let function = &program.functions[id];
        if function.representation_scope.is_none() {
            continue;
        }
        let operation = Operation::for_function(program, loaded, id)?;
        let Some(released) = releases.get(&operation) else {
            if mode.stubs(function, loaded) {
                return Err(operation.missing_body(function, releases));
            }
            continue;
        };
        let actual = normalize(&image, &bound, id, function, |callee| {
            Operation::for_function(program, loaded, callee)
        })?;
        if !released.same_realization(&actual) {
            return Err(format!(
                "linked code differs from pinned provider operation {operation:?}"
            ));
        }
        check_released_callees(released, releases)?;
        selected_providers.insert(id);
        if let Mode::HostedHeap { heap_checked, .. } = mode
            && !heap_checked.contains(&operation)
        {
            scalar_providers.insert(id);
        }
        if hosted {
            writeln!(
                provider_ranges,
                "function {} at __text+{:#x}..{:#x}",
                function.name, range.start, range.end
            )
            .unwrap();
        }
    }
    if selected_providers.is_empty() {
        return Err("image has no linked provider operations".into());
    }
    let audited = |mut report: String| -> Result<String, String> {
        if let Some(scope) = &audits.stdout_control {
            let scope = amd64::stdout::audit(&image, program, &bound, scope)?;
            write!(report, "\n\n{scope}").unwrap();
        }
        Ok(report)
    };
    if matches!(mode, Mode::ClosedHeap) {
        return audited(amd64::verify_heap_bytes(
            bytes,
            program,
            loaded.lock_id,
            loaded.source_id,
        )?);
    }
    if !hosted {
        return audited(amd64::verify_program_bytes(
            bytes,
            program,
            loaded.lock_id,
            loaded.source_id,
        )?);
    }
    let adapters =
        amd64::host::verify_bytes(bytes, program, loaded.lock_id, loaded.source_id, false)?;
    if matches!(mode, Mode::HostedHeap { .. }) {
        amd64::verify_scalar_scope(&image, program, &bound.linked, |id| {
            scalar_providers.contains(&id)
        })?;
        audited(format!(
            "verified pinned heap-provider bodies and linked host ABI sites\n\
             scope exact provider operation bytes, statically bound calls, call widths and native host sites\n\
             premise compiled caller and local dependency semantics and establishment of source call premises are trusted\n\
             premise dynamic allocation and storage evidence covers the replayed publisher probes under their reported limits\n\
             {provider_ranges}{adapters}"
        ))
    } else {
        amd64::verify_scalar_scope(&image, program, &bound.linked, |id| {
            selected_providers.contains(&id)
        })?;
        audited(format!(
            "verified linked provider bodies and hosted ABI sites\n\
             scope pinned scalar provider bodies and their reachable Truss callees\n\
             premises provider calls use the private operand-slot convention with declared preconditions and sufficient aligned writable stack\n\
             premise compiled hosted caller semantics and establishment of declared call premises are trusted\n\
             {provider_ranges}{adapters}"
        ))
    }
}
