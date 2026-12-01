// Copyright Bret Taylor

//! Transfer a closed probe's native evidence across exact body relocations.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    path::{Path, PathBuf},
};

use truss::digest::{Digest, sha256};

use crate::{
    artifact, core_validate,
    ir::{Function, Program, Ty},
    linked::ScopedImage,
    package::{Inputs, TARGET},
    proof,
    proof_cache::Cache,
    verify_image::{self, BodyTarget, LinkedFunctions},
};

pub(crate) struct Probe {
    pub package: PathBuf,
    pub image: PathBuf,
}

struct CallGraph<'a, 'text> {
    image: &'a ScopedImage<'text>,
    program: &'a Program,
    linked: &'a LinkedFunctions,
}

pub(crate) fn verify(
    path: &Path,
    program: &Program,
    lock: Digest,
    source: Digest,
    function: &str,
    probe: &Probe,
) -> Result<String, String> {
    verify_bytes(
        &artifact::read_bytes(path)?,
        program,
        lock,
        source,
        function,
        probe,
    )
}

pub(crate) fn verify_bytes(
    bytes: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
    function: &str,
    probe: &Probe,
) -> Result<String, String> {
    let loaded = Inputs::resolve_with_overrides(&probe.package, &[], crate::target::Target::DarwinArm64)?
        .load_checked_lock()?;
    let probe_program = loaded.elaborate()?;
    core_validate::validate(&probe_program)
        .map_err(|error| format!("invalid probe core: {error}"))?;
    proof::verify_diagnostic(&probe_program, &mut Cache::default())
        .map_err(|error| format!("probe source verification failed: {error}"))?;
    let probe_bytes = artifact::read_bytes(&probe.image)?;
    let checked = verify_image::native_host::check_heap_bytes(
        &probe_bytes,
        &probe_program,
        loaded.lock_id,
        loaded.source_id,
    )?;

    let (image, ranges) = artifact::read_scoped_image(bytes, lock, source)?;
    let linked = verify_image::bind_scoped(&image.image, program, &ranges, &image.external_calls)?;
    let target = CallGraph {
        image: &image,
        program,
        linked: &linked,
    };
    let witness = CallGraph {
        image: &checked.image,
        program: &probe_program,
        linked: &checked.linked,
    };
    let entry = target.function(function)?;
    let witness_entry = witness.function(function)?;
    let validated = match_closure(&target, &witness, entry, witness_entry, &checked.executed)?;
    let range = &linked.ranges[&entry];
    let mut report = format!(
        "verified linked ARM64 body of {function} at __text+{:#x}..{:#x}\n\
         target {TARGET}\n\
         scope exact relocated instructions for the selected function and its complete reachable Truss callee set\n\
         premise behavior is checked for calls made during the supplied closed heap probe scenarios\n\
         premise the call begins with the probe scenario's argument values and initialized borrowed bytes, the private call ABI, and aligned writable stack\n\
         model checked probe source and image, paired by call offset with identical local instructions and ABI word widths\n\
         image-sha256 {}\nsource-sha256 {source}\nlock-sha256 {lock}\n",
        range.start,
        range.end,
        sha256(bytes),
    );
    for id in validated {
        let range = &linked.ranges[&id];
        writeln!(
            report,
            "validated function {} at __text+{:#x}..{:#x}",
            program.functions[id].name, range.start, range.end
        )
        .unwrap();
    }
    for line in checked.report.lines() {
        writeln!(report, "probe {line}").unwrap();
    }
    Ok(report)
}

impl CallGraph<'_, '_> {
    fn function(&self, name: &str) -> Result<usize, String> {
        let mut matches = self
            .linked
            .ranges
            .keys()
            .copied()
            .filter(|&id| self.program.functions[id].name == name);
        let id = matches
            .next()
            .ok_or_else(|| format!("linked call graph lacks {name}"))?;
        if matches.next().is_some() {
            return Err(format!("linked function name {name} is ambiguous"));
        }
        Ok(id)
    }
}

fn match_closure(
    target: &CallGraph<'_, '_>,
    probe: &CallGraph<'_, '_>,
    entry: usize,
    probe_entry: usize,
    executed: &BTreeSet<usize>,
) -> Result<Vec<usize>, String> {
    let mut paired = BTreeMap::new();
    let mut pending = vec![(entry, probe_entry)];
    while let Some((id, witness)) = pending.pop() {
        if let Some(&existing) = paired.get(&id) {
            if existing != witness {
                return Err("linked probe has inconsistent call destinations".into());
            }
            continue;
        }
        paired.insert(id, witness);
        let actual = &target.program.functions[id];
        let expected = &probe.program.functions[witness];
        if !executed.contains(&witness) {
            return Err(format!("closed probe never executes {}", expected.name));
        }
        if actual.name != expected.name || !same_call_widths(actual, expected) {
            return Err(format!(
                "linked probe call ABI or function differs for {}",
                actual.name
            ));
        }
        let normalize = |graph: &CallGraph<'_, '_>, id| {
            verify_image::normalize_body(
                graph.image.image.text,
                graph.linked.ranges[&id].clone(),
                &graph.linked.calls[&id],
                &graph.image.external_calls,
            )
        };
        let (actual_text, actual_relocations) = normalize(target, id)?;
        let (expected_text, expected_relocations) = normalize(probe, witness)?;
        if actual_text != expected_text || actual_relocations.len() != expected_relocations.len() {
            return Err(format!(
                "linked body differs from closed probe for {}",
                actual.name
            ));
        }
        for ((actual_at, actual_target), (probe_at, probe_target)) in
            actual_relocations.into_iter().zip(expected_relocations)
        {
            if actual_at != probe_at {
                return Err(format!(
                    "linked call site differs from closed probe for {}",
                    actual.name
                ));
            }
            match (actual_target, probe_target) {
                (BodyTarget::Trap, BodyTarget::Trap) => {}
                (BodyTarget::Function(id), BodyTarget::Function(witness)) => {
                    pending.push((id, witness))
                }
                _ => {
                    return Err(format!(
                        "linked probe requires a closed Truss call graph for {}",
                        actual.name
                    ));
                }
            }
        }
    }
    Ok(paired.into_keys().collect())
}

fn same_call_widths(actual: &Function, expected: &Function) -> bool {
    actual.result.words() == expected.result.words()
        && actual.locals[..actual.parameters]
            .iter()
            .copied()
            .map(Ty::words)
            .eq(expected.locals[..expected.parameters]
                .iter()
                .copied()
                .map(Ty::words))
}
