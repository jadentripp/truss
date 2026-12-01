// Copyright Bret Taylor

//! Link verified release bodies into the C1 caller's private AArch64 ABI.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    ops::Range,
};

#[path = "provider_link_amd64.rs"]
pub(super) mod amd64;

use truss::digest::Digest;

use crate::{
    artifact,
    asm::{ExternalCall, ObjectCode},
    host::Import,
    ir::{Function, Program},
    macho_exec,
    native_validate::rotate,
    package::{Coordinate, Loaded},
    target::Target,
    verify_image::{self, BodyTarget},
};

use super::{Body, Destination, Operation};

const BRANCH: u32 = 0x1400_0000;
const CALL: u32 = 0x9400_0000;
const TRAP: u32 = 0xd420_0000;

struct Part {
    instructions: Vec<u8>,
    // Function IDs preserve the caller's distinct bindings even when two
    // approved operations have the same release key.
    relocations: Vec<(usize, BodyTarget)>,
}

#[derive(Clone, Copy)]
pub(super) enum Mode<'a> {
    Legacy,
    ClosedHeap,
    HostedHeap {
        stubs: &'a BTreeSet<Coordinate>,
        heap_checked: &'a BTreeSet<Operation>,
    },
}

impl Mode<'_> {
    fn stubs(self, function: &Function, loaded: &Loaded) -> bool {
        function
            .representation_scope
            .is_some_and(|scope| match self {
                Self::HostedHeap { stubs, .. } => {
                    stubs.contains(&loaded.bindings[scope].provider_scope)
                }
                _ => true,
            })
    }
}

pub(super) fn realize(
    caller: &[u8],
    source_lock: Digest,
    loaded: &Loaded,
    program: &Program,
    releases: &BTreeMap<Operation, Body>,
    mode: Mode<'_>,
    target: Target,
) -> Result<Vec<u8>, String> {
    if target == Target::DarwinAmd64 {
        return amd64::realize(caller, source_lock, loaded, program, releases, mode);
    }
    let (scoped, ranges) = artifact::read_scoped_image(caller, source_lock, loaded.source_id)?;
    let stubs: BTreeSet<_> = program
        .functions
        .iter()
        .enumerate()
        .filter_map(|(id, function)| mode.stubs(function, loaded).then_some(id))
        .collect();
    let caller = verify_image::bind_caller(
        &scoped.image,
        program,
        &ranges,
        &scoped.external_calls,
        &stubs,
    )?;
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
                .ranges
                .get(&id)
                .ok_or("caller object lacks a called function")?;
            let calls = caller
                .calls
                .get(&id)
                .ok_or("caller object lacks bound call sites")?;
            let (instructions, relocations) = verify_image::normalize_body(
                scoped.image.text,
                range.clone(),
                calls,
                &scoped.external_calls,
            )?;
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
                    BodyTarget::Trap | BodyTarget::Import(_) => None,
                }),
        );
        parts.insert(id, part);
    }
    let (object, ranges, imports) = assemble(parts, entry)?;
    let evidence = artifact::package_evidence(loaded.lock_id, loaded.source_id, &ranges, &imports)?;
    macho_exec::link(&object, &evidence)
}

#[derive(Default)]
pub(super) struct Audits {
    pub stdout_control: Option<verify_image::native_stdout::Scope>,
}

pub(super) fn check(
    bytes: &[u8],
    loaded: &Loaded,
    program: &Program,
    releases: &BTreeMap<Operation, Body>,
    mode: Mode<'_>,
    audits: &Audits,
    target: Target,
) -> Result<String, String> {
    if target == Target::DarwinAmd64 {
        return amd64::check(bytes, loaded, program, releases, mode, audits);
    }
    // Check that the final image actually binds the declared destinations.
    // Compare every statically linked provider body, including untaken calls.
    let (scoped, ranges) = artifact::read_scoped_image(bytes, loaded.lock_id, loaded.source_id)?;
    let hosted = !scoped.external_calls.is_empty();
    let linked = if hosted {
        verify_image::bind_scoped(&scoped.image, program, &ranges, &scoped.external_calls)?
    } else {
        verify_image::bind(&scoped.image, program, &ranges)?
    };
    let mut selected_providers = BTreeSet::new();
    let mut scalar_providers = BTreeSet::new();
    let mut provider_ranges = String::new();
    for (&id, range) in &linked.ranges {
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
        let actual = Body::normalize(
            scoped.image.text,
            range.clone(),
            function,
            &linked.calls[&id],
            &scoped.external_calls,
            |callee| Operation::for_function(program, loaded, callee),
        )?;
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
    let mut report = if matches!(mode, Mode::ClosedHeap) {
        verify_image::native_host::verify_heap_bytes(
            bytes,
            program,
            loaded.lock_id,
            loaded.source_id,
        )?
    } else if hosted {
        let adapters = verify_image::native_host::verify_bytes(
            bytes,
            program,
            loaded.lock_id,
            loaded.source_id,
        )?;
        if matches!(mode, Mode::HostedHeap { .. }) {
            verify_image::verify_scalar_scope(&scoped.image, program, &linked, |id| {
                scalar_providers.contains(&id)
            })?;
            format!(
                "verified pinned heap-provider bodies and linked host ABI adapters\n\
                 scope exact provider operation bytes, statically bound calls, ABI widths and native host adapter sites\n\
                 premise compiled caller and local dependency semantics and establishment of source call premises are trusted\n\
                 premise dynamic allocation and storage evidence covers the replayed publisher probes under their reported limits\n\
                 {provider_ranges}{adapters}"
            )
        } else {
            verify_image::verify_scalar_scope(&scoped.image, program, &linked, |id| {
                selected_providers.contains(&id)
            })?;
            format!(
                "verified linked provider bodies and hosted ABI adapters\n\
             scope pinned scalar provider bodies and their reachable Truss callees\n\
             premises provider calls use the private scalar ABI with declared preconditions and sufficient aligned writable stack\n\
             premise compiled hosted caller semantics and establishment of declared call premises are trusted\n\
             {provider_ranges}{adapters}"
            )
        }
    } else {
        artifact::verify_program_bytes(bytes, program, loaded.lock_id, loaded.source_id)?.report
    };
    if let Some(scope) = &audits.stdout_control {
        let scope = verify_image::native_stdout::audit(&scoped, program, &linked, scope)?;
        write!(report, "\n\n{scope}").unwrap();
    }
    Ok(report)
}

fn check_released_callees(body: &Body, releases: &BTreeMap<Operation, Body>) -> Result<(), String> {
    for destination in body.relocations.values() {
        if let Destination::Function(operation) = destination
            && !releases.contains_key(operation)
        {
            return Err(format!(
                "approved releases lack native body for {operation:?}"
            ));
        }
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
    let expected = verify_image::provider_calls(&program.functions[id], heap)?;
    let mut calls = expected.into_iter();
    let mut relocations = Vec::with_capacity(body.relocations.len());
    for (index, word) in body.instructions.as_chunks::<4>().0.iter().enumerate() {
        let offset = index * 4;
        let Some(target) = body.relocations.get(&offset) else {
            if let Some(rotate) = rotate::decode(u32::from_le_bytes(*word)) {
                let call = calls
                    .next()
                    .ok_or("released body has an unexpected inline rotate")?;
                verify_image::check_rotate_site(program, &call, rotate)?;
            }
            continue;
        };
        let target = match target {
            Destination::Trap => BodyTarget::Trap,
            Destination::Import(import) => BodyTarget::Import(*import),
            Destination::Function(expected) => {
                let callee = calls
                    .next()
                    .ok_or("released body has an unexpected call")?
                    .function;
                let actual = Operation::for_function(program, loaded, callee)?;
                if actual != *expected {
                    if expected.is_legacy_spelling_for(&actual) {
                        return Err(actual.missing_body(&program.functions[callee], releases));
                    }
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

type Assembled = (ObjectCode, Vec<Range<usize>>, BTreeSet<Import>);

fn assemble(parts: BTreeMap<usize, Part>, entry: usize) -> Result<Assembled, String> {
    let length = parts
        .values()
        .try_fold(4_usize, |length, part| {
            length.checked_add(part.instructions.len())?.checked_add(4)
        })
        .ok_or("provider link text exceeds the address space")?;
    let mut text = Vec::new();
    text.try_reserve_exact(length)
        .map_err(|_| "could not allocate linked provider text")?;
    let mut ranges = BTreeMap::new();
    for (&id, part) in &parts {
        if !text.is_empty() {
            text.extend(BRANCH.to_le_bytes());
        }
        let start = text.len();
        text.extend(&part.instructions);
        ranges.insert(id, start..text.len());
    }
    let trap = text.len();
    text.extend(TRAP.to_le_bytes());
    for range in ranges.values() {
        if range.end != trap {
            patch_branch(&mut text, range.end, trap, BRANCH)?;
        }
    }
    let mut external_calls = Vec::new();
    let mut imports = BTreeSet::new();
    for (id, part) in parts {
        let range = &ranges[&id];
        for (offset, target) in part.relocations {
            let site = range
                .start
                .checked_add(offset)
                .filter(|&at| range.contains(&at))
                .ok_or("provider relocation lies outside its body")?;
            match target {
                BodyTarget::Function(target) => {
                    let target = ranges
                        .get(&target)
                        .ok_or("provider relocation lacks a defined destination")?;
                    patch_branch(&mut text, site, target.start, CALL)?;
                }
                BodyTarget::Trap => patch_branch(&mut text, site, trap, BRANCH)?,
                BodyTarget::Import(import) => {
                    let offset = u32::try_from(site)
                        .map_err(|_| "host relocation exceeds the executable offset format")?;
                    let symbol = import.symbol().ok_or("invalid linked host relocation")?;
                    external_calls.push(ExternalCall {
                        offset,
                        symbol: symbol.to_owned(),
                    });
                    imports.insert(import);
                }
            }
        }
    }
    let entry_offset = u32::try_from(ranges.get(&entry).ok_or("missing caller entry")?.start)
        .map_err(|_| "caller entry exceeds the executable offset format")?;
    Ok((
        ObjectCode {
            text,
            entry_offset,
            external_calls,
        },
        ranges.into_values().collect(),
        imports,
    ))
}

fn patch_branch(text: &mut [u8], site: usize, target: usize, opcode: u32) -> Result<(), String> {
    if !site.is_multiple_of(4) || !target.is_multiple_of(4) || target >= text.len() {
        return Err("invalid provider branch relocation".into());
    }
    let offset = (target as i64 - site as i64) / 4;
    if !(-(1 << 25)..(1 << 25)).contains(&offset) {
        return Err("provider branch relocation exceeds its ARM64 range".into());
    }
    let word = text
        .get_mut(site..site + 4)
        .ok_or("provider branch relocation exceeds text")?;
    if word != opcode.to_le_bytes() {
        return Err("provider branch relocation requires its canonical opcode".into());
    }
    word.copy_from_slice(&(opcode | (offset as u32 & 0x03ff_ffff)).to_le_bytes());
    Ok(())
}
