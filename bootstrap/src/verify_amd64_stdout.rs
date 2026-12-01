// Copyright Bret Taylor

//! Scoped control and adapter audit of an already verified x86-64 provider
//! link.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

use super::{
    super::native_stdout::{FrameCallees, Scope, close_frames},
    Bound, decode_function,
};
use crate::{
    amd64_decode::Kind,
    elaborate,
    host::Import,
    ir::Program,
    macho_amd64::{self, SelfHosted},
    native_validate,
};

// The host operation of an adapter that a stdout scope can reach.
fn admitted_adapter(adapter: &str) -> Option<Import> {
    // The errno adapter carries the premise of the ARM64 errno import.
    [
        (Import::Read, Import::Read),
        (Import::MemoryMap, Import::Mmap),
        (Import::MemoryUnmap, Import::MemoryUnmap),
        (Import::ErrnoValue, Import::Errno),
    ]
    .into_iter()
    .find(|(operation, _)| operation.name() == adapter)
    .map(|(_, import)| import)
}

pub(crate) fn audit(
    image: &SelfHosted<'_>,
    program: &Program,
    bound: &Bound,
    scope: &Scope,
) -> Result<String, String> {
    let name = &scope.name;
    let linked = &bound.linked;
    let mut matches = linked
        .ranges
        .keys()
        .copied()
        .filter(|&id| program.functions[id].name == *name);
    let entry = matches.next().ok_or("stdout function is not linked")?;
    if matches.next().is_some() {
        return Err("linked stdout function name is ambiguous".into());
    }
    elaborate::check_stdout_closure(&program.functions, vec![entry]).map_err(String::from)?;
    let mut pending = vec![entry];
    let mut visited = BTreeSet::new();
    let mut assumptions = BTreeSet::new();
    let mut count = 0;
    let mut sites = 0;
    let mut validated_leaves = Vec::new();
    while let Some(id) = pending.pop() {
        if !visited.insert(id) {
            continue;
        }
        let function = &program.functions[id];
        let range = linked
            .ranges
            .get(&id)
            .ok_or("stdout call has no bound function")?;
        let direct: BTreeMap<_, _> = linked.calls[&id]
            .iter()
            .map(|call| (range.start + call.offset, call.function))
            .collect();
        let mut reached = 0;
        let mut leaf = true;
        // The decoder admits only the lowering's instructions, so a raw
        // system call or another exception instruction does not decode.
        for (at, instruction) in decode_function(image.text, range)
            .map_err(|error| format!("{error} in {}", function.name))?
        {
            count += 1;
            let unsupported = || {
                format!(
                    "unsupported native stdout control instruction in {} at __text+{at:#x}",
                    function.name
                )
            };
            match instruction.kind {
                Kind::CallRegister(_) | Kind::CallMemory(_) | Kind::LoadCodeAddress { .. } => return Err(unsupported()),
                Kind::Jump(target) | Kind::Branch { target, .. } if !range.contains(&target) => {
                    return Err(format!(
                        "branch leaves the selected native stdout function in {} at __text+{at:#x}",
                        function.name
                    ));
                }
                Kind::Call(_) => {
                    leaf = false;
                    if let Some(adapter) = bound.adapters.get(&at) {
                        let import = admitted_adapter(adapter.name).ok_or_else(|| {
                            format!(
                                "native stdout scope reaches {} in {}",
                                adapter.name, function.name
                            )
                        })?;
                        sites += 1;
                        assumptions.insert(import.assumption());
                        assumptions.extend(
                            adapter
                                .calls
                                .iter()
                                .map(|&(_, symbol)| macho_amd64::symbol_assumption(symbol)),
                        );
                    } else {
                        let callee = direct
                            .get(&at)
                            .ok_or("native stdout direct call lacks a bound target")?;
                        reached += 1;
                        pending.push(*callee);
                    }
                }
                _ => {}
            }
        }
        if reached != direct.len() {
            return Err("native stdout bound target lacks a direct call".into());
        }
        // The scalar verifier tracks the saved frame pointer and the return
        // address on every returning path in this call-free subset.
        if leaf
            && native_validate::admits(function)
            && native_validate::validate_composed_amd64(
                function,
                image.text,
                range.clone(),
                &[],
                &program.functions,
                image.lowering,
            )
            .is_ok()
        {
            validated_leaves.push(function.name.as_str());
        }
    }
    let functions = visited.len();
    let mut report = format!(
        "checked native stdout control of {name}\n\
         scope checked source closure and actual direct control and adapter sites in {functions} linked functions, {count} instructions, {sites} audited adapter sites\n\
         premise valid private convention and intact return addresses and saved frame pointers throughout the selected invocation\n\
         premise Darwin enforces the canonical text and import protection, honors the audited host assumptions and does not resume execution after traps\n"
    );
    validated_leaves.sort_unstable();
    for leaf in validated_leaves {
        writeln!(report, "checked scalar leaf frame {leaf}").unwrap();
    }
    for assumption in assumptions {
        writeln!(report, "assumption {assumption}").unwrap();
    }
    if scope.frames {
        writeln!(report).unwrap();
        append_return_frames(&mut report, image, program, bound, &visited, entry)?;
    }
    Ok(report)
}

fn append_return_frames(
    report: &mut String,
    image: &SelfHosted<'_>,
    program: &Program,
    bound: &Bound,
    visited: &BTreeSet<usize>,
    entry: usize,
) -> Result<(), String> {
    let linked = &bound.linked;
    let mut local = BTreeMap::new();
    for &id in visited {
        let range = &linked.ranges[&id];
        let Ok(calls) = native_validate::return_frame_amd64::check(image.text, range.clone())
        else {
            continue;
        };
        let mut callee = FrameCallees::default();
        for at in calls {
            if let Some(adapter) = bound.adapters.get(&at) {
                // The mapping adapters keep the premises of the ARM64 imports.
                // An adapter outside the scope's set keeps its frame premise.
                callee
                    .imports
                    .push(admitted_adapter(adapter.name).unwrap_or(Import::Read));
            } else {
                let call = linked.calls[&id]
                    .iter()
                    .find(|call| range.start + call.offset == at)
                    .ok_or("checked return-frame call lacks a bound target")?;
                callee.functions.push(call.function);
            }
        }
        local.insert(id, callee);
    }
    let truss = close_frames(&local, false);
    let hosted = close_frames(&local, true);
    let nonleaf = local
        .values()
        .filter(|callee| !callee.functions.is_empty() || !callee.imports.is_empty())
        .count();
    writeln!(report,
        "checked linked return frames\n\
         scope {} of {} local frames, {nonleaf} with calls, {} transitive through Truss, {} transitive with audited host premises\n\
         premise aligned nonwrapping writable stack, valid entry and terminal traps\n\
         premise a local frame relies on direct callees preserving incoming RSP and RBP and leaving memory at or above their entry RSP intact\n\
         premise hosted closure relies on private anonymous mappings, disjoint owned unmaps and errno not writing to the caller's frame\n\
         premise functions outside the transitive sets retain the private-convention and return-address premise",
        local.len(), visited.len(), truss.len(), hosted.len()
    ).unwrap();
    for id in local.keys() {
        let range = &linked.ranges[id];
        let name = &program.functions[*id].name;
        let coverage = if truss.contains(id) {
            "transitive-truss"
        } else if hosted.contains(id) {
            "transitive-hosted"
        } else {
            "local"
        };
        writeln!(
            report,
            "return-frame {coverage} {name} __text+{:#x}..{:#x}",
            range.start, range.end
        )
        .unwrap();
    }
    if !hosted.contains(&entry) {
        writeln!(
            report,
            "selected entry {} has remaining ABI premises",
            program.functions[entry].name
        )
        .unwrap();
    }
    Ok(())
}
