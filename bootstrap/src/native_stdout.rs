// Copyright Bret Taylor

//! Scoped control and import audit of an already verified provider link.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    ops::Range,
};

use crate::{elaborate, host::Import, ir::Program, linked::ScopedImage, native_validate};

use super::{
    B, BL, BRANCH_MASK, BRK, INSTRUCTION_BYTES, LinkedFunctions, branch_target,
    conditional_displacement, word_at,
};

const RETURN: u32 = 0xd65f_03c0;

pub(crate) struct Scope {
    pub name: String,
    pub frames: bool,
}

#[derive(Debug, PartialEq, Eq)]
enum Transfer {
    Call,
    Branch(usize),
    Return,
    Trap,
    Other,
}

fn control(text: &[u8], at: usize, range: &Range<usize>, trap: usize) -> Result<Transfer, String> {
    let word = word_at(text, at).ok_or("invalid native stdout instruction extent")?;
    let branch = |target: Option<usize>| {
        target
            .filter(|target| range.contains(target) || *target == trap)
            .map(Transfer::Branch)
            .ok_or_else(|| "branch leaves the selected native stdout function".into())
    };
    match word & BRANCH_MASK {
        BL => Ok(Transfer::Call),
        B => branch(branch_target(text, at, B)),
        _ if word == RETURN => Ok(Transfer::Return),
        _ if word == BRK => Ok(Transfer::Trap),
        _ if let Some(delta) = conditional_displacement(word) => {
            branch(at.checked_add_signed(delta))
        }
        // The branch, exception generation and system class. All admitted
        // transfers in this class were decoded above. This excludes raw
        // syscalls, other exception instructions and indirect branches.
        _ if (word >> 25) & 14 == 10 => Err("unsupported native stdout control instruction".into()),
        _ => Ok(Transfer::Other),
    }
}

fn admitted_import(import: Import) -> bool {
    matches!(
        import,
        Import::Read | Import::Mmap | Import::MemoryUnmap | Import::Errno
    )
}

pub(crate) fn audit(
    image: &ScopedImage<'_>,
    program: &Program,
    linked: &LinkedFunctions,
    scope: &Scope,
) -> Result<String, String> {
    let name = &scope.name;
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
    let text = image.image.text;
    let trap = text
        .len()
        .checked_sub(INSTRUCTION_BYTES)
        .ok_or("missing native trap")?;
    if word_at(text, trap) != Some(BRK) {
        return Err("missing native terminal trap".into());
    }
    let mut pending = vec![entry];
    let mut visited = BTreeSet::new();
    let mut imports = BTreeSet::new();
    let mut words = 0;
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
        let mut calls = linked.calls[&id]
            .iter()
            .filter(|call| call.rotate.is_none());
        let mut leaf = true;
        for at in range.clone().step_by(INSTRUCTION_BYTES) {
            words += 1;
            let transfer = control(text, at, range, trap)
                .map_err(|error| format!("{error} in {} at __text+{at:#x}", function.name))?;
            if transfer != Transfer::Call {
                continue;
            }
            leaf = false;
            if let Some(&import) = image.external_calls.get(&at) {
                if !admitted_import(import) {
                    return Err(format!(
                        "native stdout scope reaches {} in {}",
                        import.name(),
                        function.name
                    ));
                }
                sites += 1;
                imports.insert(import.assumption());
            } else {
                let call = calls
                    .next()
                    .filter(|call| call.reference_offset() == at - range.start)
                    .ok_or("native stdout direct call lacks a bound target")?;
                pending.push(call.function);
            }
        }
        if calls.next().is_some() {
            return Err("native stdout bound target lacks a direct call".into());
        }
        // The existing scalar verifier tracks saved return slots and restores
        // X30 on every returning path in this call-free subset.
        if leaf
            && native_validate::admits(function)
            && native_validate::validate_composed(
                function,
                text,
                range.clone(),
                &[],
                &program.functions,
            )
            .is_ok()
        {
            validated_leaves.push(function.name.as_str());
        }
    }
    let functions = visited.len();
    let mut report = format!(
        "checked native stdout control of {name}\n\
         scope checked source closure and actual direct control and import sites in {functions} linked functions, {words} instructions, {sites} audited import sites\n\
         premise valid private ABI and intact return registers and saved return slots throughout the selected invocation\n\
         premise Darwin enforces the canonical text and import protection, honors the audited host assumptions and does not resume execution after traps\n"
    );
    validated_leaves.sort_unstable();
    for leaf in validated_leaves {
        writeln!(report, "checked scalar leaf frame {leaf}").unwrap();
    }
    for assumption in imports {
        writeln!(report, "assumption {assumption}").unwrap();
    }
    if scope.frames {
        writeln!(report).unwrap();
        append_return_frames(&mut report, image, program, linked, &visited, entry, trap)?;
    }
    Ok(report)
}

#[derive(Default)]
pub(super) struct FrameCallees {
    pub(super) functions: Vec<usize>,
    pub(super) imports: Vec<Import>,
}

pub(super) fn close_frames(local: &BTreeMap<usize, FrameCallees>, host: bool) -> BTreeSet<usize> {
    let mut closed: BTreeSet<_> = local.keys().copied().collect();
    loop {
        let next: BTreeSet<_> = closed
            .iter()
            .copied()
            .filter(|id| {
                let dependencies = &local[id];
                dependencies
                    .functions
                    .iter()
                    .all(|target| closed.contains(target))
                    && dependencies.imports.iter().all(|&import| {
                        host && matches!(import, Import::Mmap | Import::MemoryUnmap | Import::Errno)
                    })
            })
            .collect();
        if next.len() == closed.len() {
            return next;
        }
        closed = next;
    }
}

fn append_return_frames(
    report: &mut String,
    image: &ScopedImage<'_>,
    program: &Program,
    linked: &LinkedFunctions,
    visited: &BTreeSet<usize>,
    entry: usize,
    trap: usize,
) -> Result<(), String> {
    let mut local = BTreeMap::new();
    for &id in visited {
        let range = &linked.ranges[&id];
        let Ok(calls) = native_validate::return_frame::check(image.image.text, range.clone(), trap)
        else {
            continue;
        };
        let mut callee = FrameCallees::default();
        for at in calls {
            if let Some(&import) = image.external_calls.get(&at) {
                callee.imports.push(import);
            } else {
                let call = linked.calls[&id]
                    .iter()
                    .find(|call| {
                        call.rotate.is_none() && call.reference_offset() == at - range.start
                    })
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
         premise a local frame relies on direct callees preserving incoming SP and X29 and leaving memory at or above their entry SP intact\n\
         premise hosted closure relies on private anonymous mappings, disjoint owned unmaps and errno not writing to the caller's frame\n\
         premise functions outside the transitive sets retain the private-ABI and return-slot premise",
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stdout_control_only_admits_local_direct_branches_and_canonical_returns() {
        fn test(word: u32) -> Result<Transfer, String> {
            let text = [word, RETURN, RETURN, BRK].map(u32::to_le_bytes).concat();
            control(&text, 0, &(0..8), 12)
        }
        assert_eq!(test(0x1400_0001), Ok(Transfer::Branch(4)));
        assert_eq!(test(0x1400_0003), Ok(Transfer::Branch(12)));
        assert_eq!(test(RETURN), Ok(Transfer::Return));
        for word in [
            0xd400_0001, // SVC
            0xd400_0002, // HVC
            0xd400_0003, // SMC
            0xd61f_0000, // BR X0
            0xd63f_0000, // BLR X0
            0xd65f_0000, // RET X0
            0x1400_0002, // B other function
            0x5400_0040, // B.EQ other function
            0xb400_0040, // CBZ other function
            0x3600_0040, // TBZ other function
        ] {
            assert!(test(word).is_err(), "{word:#010x}");
        }
    }

    #[test]
    fn call_free_scalar_frame_checks_the_saved_return_slot() {
        let source = crate::parser::parse_source("function main() -> UInt8 { 5 }").unwrap();
        let program = elaborate::elaborate(&source, &[], false).unwrap();
        for (write, valid) in [("", true), ("    str x0, [sp, #8]\n", false)] {
            let object = crate::asm::assemble(&format!(
                ".text\n.globl _main\n_main:\n    stp x29, x30, [sp, #-16]!\n    mov x29, sp\n    movz x0, #5\n{write}    ldp x29, x30, [sp], #16\n    ret\n    brk #0\n"
            )).unwrap();
            let result = native_validate::validate_composed(
                &program.functions[program.executable_entry().unwrap()],
                &object.text,
                0..object.text.len() - 4,
                &[],
                &program.functions,
            );
            if valid {
                result.unwrap();
            } else {
                assert!(
                    result
                        .unwrap_err()
                        .contains("native return fails to restore")
                );
            }
        }
    }

    #[test]
    fn frame_coverage_composes_only_through_supported_callees() {
        let local = BTreeMap::from([
            (
                0,
                FrameCallees {
                    functions: vec![1, 2],
                    imports: vec![],
                },
            ),
            (1, FrameCallees::default()),
            (
                2,
                FrameCallees {
                    functions: vec![],
                    imports: vec![Import::Mmap],
                },
            ),
            (
                3,
                FrameCallees {
                    functions: vec![],
                    imports: vec![Import::Read],
                },
            ),
            (
                4,
                FrameCallees {
                    functions: vec![5],
                    imports: vec![],
                },
            ),
            (
                6,
                FrameCallees {
                    functions: vec![4],
                    imports: vec![],
                },
            ),
        ]);
        assert_eq!(close_frames(&local, false), BTreeSet::from([1]));
        assert_eq!(close_frames(&local, true), BTreeSet::from([0, 1, 2]));
    }
}
