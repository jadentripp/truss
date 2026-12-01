// Copyright Bret Taylor

//! Transfer a closed probe's native evidence across exact body relocations
//! of a self-hosted x86-64 macOS image.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
};

use truss::digest::{Digest, sha256};

use super::{BodyTarget, Bound, NormalizedBody, bind_scoped, check_heap_bytes, normalize_body};
use crate::{
    artifact, core_validate,
    ir::{Function, Program, Ty},
    linked_probe::Probe,
    macho_amd64::{self, SelfHosted},
    package::Inputs,
    proof,
    proof_cache::Cache,
    target::Target,
};

struct CallGraph<'a, 'text> {
    image: &'a SelfHosted<'text>,
    program: &'a Program,
    bound: &'a Bound,
}

pub(crate) fn verify_bytes(
    bytes: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
    function: &str,
    probe: &Probe,
) -> Result<String, String> {
    let loaded = Inputs::resolve_with_overrides(&probe.package, &[], Target::DarwinAmd64)?
        .load_checked_lock()?;
    let probe_program = loaded.elaborate()?;
    core_validate::validate(&probe_program)
        .map_err(|error| format!("invalid probe core: {error}"))?;
    proof::verify_diagnostic(&probe_program, &mut Cache::default())
        .map_err(|error| format!("probe source verification failed: {error}"))?;
    let probe_bytes = artifact::read_bytes(&probe.image)?;
    let checked = check_heap_bytes(
        &probe_bytes,
        &probe_program,
        loaded.lock_id,
        loaded.source_id,
    )?;

    let image = macho_amd64::self_hosted(bytes, lock, source)?;
    let bound = bind_scoped(&image, program)?;
    let target = CallGraph {
        image: &image,
        program,
        bound: &bound,
    };
    let witness = CallGraph {
        image: &checked.image,
        program: &probe_program,
        bound: &checked.bound,
    };
    let entry = target.function(function)?;
    let witness_entry = witness.function(function)?;
    let validated = match_closure(&target, &witness, entry, witness_entry, &checked.executed)?;
    let range = &bound.linked.ranges[&entry];
    let mut report = format!(
        "verified linked x86-64 body of {function} at __text+{:#x}..{:#x}\n\
         target {}\n\
         scope exact relocated instructions for the selected function and its complete reachable Truss callee set\n\
         premise behavior is checked for calls made during the supplied closed heap probe scenarios\n\
         premise the call begins with the probe scenario's argument values and initialized borrowed bytes, the private call convention, and aligned writable stack\n\
         model checked probe source and image, paired by call offset with identical local instructions and argument word widths\n\
         image-sha256 {}\nsource-sha256 {source}\nlock-sha256 {lock}\n",
        range.start,
        range.end,
        Target::DarwinAmd64.name(),
        sha256(bytes),
    );
    for id in validated {
        let range = &bound.linked.ranges[&id];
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
            .bound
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

    fn normalize(&self, id: usize) -> Result<NormalizedBody, String> {
        normalize_body(
            self.image,
            self.bound.linked.ranges[&id].clone(),
            &self.bound.linked.calls[&id],
            self.bound,
        )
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
        let (actual_text, actual_relocations) = target.normalize(id)?;
        let (expected_text, expected_relocations) = probe.normalize(witness)?;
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
