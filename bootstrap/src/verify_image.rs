// Copyright Bret Taylor

//! Bind approved functions to actual linked entries starting at LC_MAIN.

#[path = "verify_amd64.rs"]
pub(crate) mod amd64;
#[path = "native_host.rs"]
pub(crate) mod native_host;
#[path = "native_stdout.rs"]
pub(crate) mod native_stdout;

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    ops::Range,
};

use crate::{
    host::Import,
    ir::{
        Binary, Block, Callee, ChannelOperation, Element, Expr, ExprKind, Function, Program, Stmt,
        Ty,
    },
    linked::PureImage,
    native_validate::{self, LinkedCall, memory::record_probe, rotate},
};

const INSTRUCTION_BYTES: usize = 4;
const BRANCH_MASK: u32 = 0xfc00_0000;
const B: u32 = 0x1400_0000;
const BL: u32 = 0x9400_0000;
const BRK: u32 = 0xd420_0000;
const ROTATE_CHECK_BYTES: usize = 4 * INSTRUCTION_BYTES;

type Ranges = BTreeMap<usize, Range<usize>>;

pub(crate) struct LinkedFunctions {
    pub ranges: Ranges,
    pub calls: BTreeMap<usize, Vec<LinkedCall>>,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) enum BodyTarget {
    Trap,
    Function(usize),
    Import(Import),
}

type NormalizedBody = (Vec<u8>, Vec<(usize, BodyTarget)>);

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum CallSite {
    Call(Callee, Option<u64>),
    ChannelAllocate(Element),
    ChannelReclaim(Ty),
    InlineChannel(InlineChannel),
}

impl CallSite {
    /// The site of a call. A constant second argument selects among the
    /// lowerings of some host operations.
    pub(crate) fn call(callee: Callee, args: &[Expr]) -> Self {
        let amount = match args {
            [
                _,
                Expr {
                    ty: Ty::Unsigned(64),
                    kind: ExprKind::Number(amount),
                    ..
                },
            ] => Some(*amount),
            _ => None,
        };
        Self::Call(callee, amount)
    }

    /// The site of a channel operation.
    pub(crate) fn channel(operation: &ChannelOperation) -> Self {
        match operation {
            ChannelOperation::Allocate { element, .. } => Self::ChannelAllocate(*element),
            ChannelOperation::CloseReceiver(receiver) => Self::ChannelReclaim(receiver.ty),
            ChannelOperation::CloseSender(_) => Self::InlineChannel(InlineChannel::CloseSender),
            ChannelOperation::Send { element, .. } => {
                Self::InlineChannel(InlineChannel::Send(*element))
            }
            ChannelOperation::Receive { element, .. } => {
                Self::InlineChannel(InlineChannel::Receive(*element))
            }
            ChannelOperation::RequestClose { .. } => {
                Self::InlineChannel(InlineChannel::RequestClose)
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum InlineChannel {
    Send(Element),
    Receive(Element),
    RequestClose,
    CloseSender,
}

pub(crate) struct SourceCall {
    pub(crate) function: usize,
    amount: Option<u64>,
}

impl SourceCall {
    fn direct(function: usize) -> Self {
        Self {
            function,
            amount: None,
        }
    }
}

pub(crate) fn check_rotate_site(
    program: &Program,
    source: &SourceCall,
    native: rotate::Literal,
) -> Result<(), String> {
    if native.amount == 0
        || native.amount >= native.width
        || source.amount != Some(u64::from(native.amount))
        || program
            .functions
            .get(source.function)
            .and_then(rotate::source_width)
            != Some(native.width)
    {
        return Err(
            "inline rotate differs from the approved callee or admitted literal shift".into(),
        );
    }
    Ok(())
}

pub(crate) fn provider_calls(function: &Function, heap: bool) -> Result<Vec<SourceCall>, String> {
    let mut calls = Vec::new();
    block_calls(&function.body, &mut calls);
    let mut functions = Vec::new();
    for callee in calls {
        match callee {
            CallSite::Call(Callee::Function(function), amount) => {
                functions.push(SourceCall { function, amount })
            }
            CallSite::InlineChannel(_) => {}
            CallSite::Call(
                Callee::External(Import::Mmap | Import::MemoryMap | Import::MemoryUnmap),
                _,
            ) if heap => {}
            _ if heap => {
                return Err(
                    "provider relinking requires Truss calls or audited heap adapters".into(),
                );
            }
            _ => return Err("independent verification requires import-free calls".into()),
        }
    }
    Ok(functions)
}

pub fn verify_scalar(
    image: &PureImage<'_>,
    program: &Program,
    linked: &LinkedFunctions,
) -> Result<(), String> {
    let entry = program
        .functions
        .get(program.executable_entry()?)
        .ok_or("unknown approved function")?;
    if entry.parameters != 0 || entry.result != Ty::Unsigned(8) {
        return Err("native scalar verification requires main() -> UInt8".into());
    }
    verify_scalar_scope(image, program, linked, |_| true)
}

pub(crate) fn verify_scalar_scope(
    image: &PureImage<'_>,
    program: &Program,
    linked: &LinkedFunctions,
    selected: impl Fn(usize) -> bool,
) -> Result<(), String> {
    let LinkedFunctions { ranges, calls } = linked;
    for id in scalar_check_order(ranges, calls, selected)? {
        let function = program
            .functions
            .get(id)
            .ok_or("unknown approved function")?;
        native_validate::validate_composed(
            function,
            image.text,
            ranges[&id].clone(),
            &calls[&id],
            &program.functions,
        )
        .map_err(|error| format!("linked body differs from {}: {error}", function.name))?;
    }
    Ok(())
}

// Resolve every call edge once. Repeatedly scanning all ranges made a
// reverse-ordered acyclic chain require a full graph pass per function.
fn scalar_check_order(
    ranges: &Ranges,
    calls: &BTreeMap<usize, Vec<LinkedCall>>,
    selected: impl Fn(usize) -> bool,
) -> Result<Vec<usize>, String> {
    let mut remaining = BTreeMap::new();
    let mut callers: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut ready = VecDeque::new();
    for id in ranges.keys().copied().filter(|&id| selected(id)) {
        let edges = calls.get(&id).ok_or("missing linked call table")?;
        if edges.iter().any(|call| call.rotate.is_some()) {
            return Err("symbolic scalar validation does not admit an inline rotate".into());
        }
        remaining.insert(id, edges.len());
        if edges.is_empty() {
            ready.push_back(id);
        }
        for call in edges {
            if !ranges.contains_key(&call.function) {
                return Err("unknown linked callee".into());
            }
            if !selected(call.function) {
                return Err("linked scalar call leaves the selected scope".into());
            }
            callers.entry(call.function).or_default().push(id);
        }
    }
    let count = remaining.len();
    let mut order = Vec::with_capacity(count);
    while let Some(id) = ready.pop_front() {
        order.push(id);
        if let Some(parents) = callers.get(&id) {
            for parent in parents {
                let count = remaining.get_mut(parent).unwrap();
                *count -= 1;
                if *count == 0 {
                    ready.push_back(*parent);
                }
            }
        }
    }
    if order.len() != count {
        return Err("native scalar validation requires an acyclic call graph".into());
    }
    Ok(order)
}

pub(crate) fn bind(
    image: &PureImage<'_>,
    program: &Program,
    ranges: &[Range<usize>],
) -> Result<LinkedFunctions, String> {
    bind_graph(image, program, ranges, BindMode::Pure)
}

pub(crate) fn bind_caller(
    image: &PureImage<'_>,
    program: &Program,
    ranges: &[Range<usize>],
    external_calls: &BTreeMap<usize, Import>,
    stubs: &BTreeSet<usize>,
) -> Result<LinkedFunctions, String> {
    let hosted_calls = (!external_calls.is_empty()).then_some(external_calls);
    bind_graph(
        image,
        program,
        ranges,
        BindMode::CallerObject(hosted_calls, stubs),
    )
}

pub(crate) fn bind_scoped(
    image: &PureImage<'_>,
    program: &Program,
    ranges: &[Range<usize>],
    external_calls: &BTreeMap<usize, Import>,
) -> Result<LinkedFunctions, String> {
    bind_graph(image, program, ranges, BindMode::Scoped(external_calls))
}

enum BindMode<'a> {
    Pure,
    CallerObject(Option<&'a BTreeMap<usize, Import>>, &'a BTreeSet<usize>),
    Scoped(&'a BTreeMap<usize, Import>),
}

enum NativeCall<'a> {
    Direct(&'a Range<usize>),
    InlineRotate(rotate::Literal),
    InlineRecordProbe(&'a Range<usize>, record_probe::Inline),
}

fn bind_graph(
    image: &PureImage<'_>,
    program: &Program,
    ranges: &[Range<usize>],
    mode: BindMode<'_>,
) -> Result<LinkedFunctions, String> {
    let external_calls = match mode {
        BindMode::Pure => None,
        BindMode::CallerObject(calls, _) => calls,
        BindMode::Scoped(calls) => Some(calls),
    };
    let entry = function_ranges(image, ranges)?;
    let entries: BTreeMap<_, _> = ranges.iter().map(|range| (range.start, range)).collect();
    let entry_id = program.executable_entry()?;
    let mut bound = BTreeMap::from([(entry_id, entry.clone())]);
    let mut owners = BTreeMap::from([(entry.start, entry_id)]);
    let mut calls = BTreeMap::new();
    let mut pending = vec![entry_id];
    let mut rotate_sites = BTreeSet::new();
    let mut inline_probes = BTreeMap::new();
    let mut checked_probes = BTreeSet::new();
    while let Some(id) = pending.pop() {
        let function = program
            .functions
            .get(id)
            .ok_or("unknown approved function")?;
        let range = bound[&id].clone();
        if let BindMode::CallerObject(_, stubs) = mode {
            let stubbed = image.text[range.clone()] == BRK.to_le_bytes();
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
        let expected = if external_calls.is_some() {
            let mut calls = Vec::new();
            block_calls(&function.body, &mut calls);
            let mut targets = Vec::new();
            for callee in calls {
                match callee {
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
        let mut checked_transfers = false;
        let mut inline_end = range.start;
        for at in range.clone().step_by(INSTRUCTION_BYTES) {
            if at < inline_end {
                continue;
            }
            let word = word_at(image.text, at).ok_or("invalid native function range")?;
            if let Some(probe) = record_probe::inline_at(image, &range, at)? {
                inline_end = at + record_probe::INLINE_WORDS * INSTRUCTION_BYTES;
                let reference = at + record_probe::INLINE_TARGET;
                if external_calls.is_some_and(|calls| calls.range(at..inline_end).next().is_some())
                {
                    return Err("inline cyclic record probe overlaps a host relocation".into());
                }
                let target = branch_target(image.text, reference, BL)
                    .and_then(|entry| entries.get(&entry).copied())
                    .ok_or("inline cyclic record probe reference lacks a function entry")?;
                inline_probes.insert(at, inline_end);
                actual.push((
                    at - range.start,
                    NativeCall::InlineRecordProbe(target, probe),
                ));
            } else if word & BRANCH_MASK == BL {
                if external_calls.is_some_and(|calls| calls.contains_key(&at)) {
                    continue;
                }
                let destination = branch_target(image.text, at, BL)
                    .ok_or("native call does not reach a declared function entry")?;
                let target = if let Some(&target) = entries.get(&destination) {
                    target
                } else {
                    let target = destination
                        .checked_sub(ROTATE_CHECK_BYTES)
                        .and_then(|start| entries.get(&start).copied())
                        .ok_or("native call does not reach a declared function entry")?;
                    let width = guarded_rotate_width(image.text, target)
                        .ok_or("native call bypasses an unrecognized function prefix")?;
                    let argument = at
                        .checked_sub(INSTRUCTION_BYTES)
                        .filter(|previous| range.contains(previous))
                        .and_then(|previous| word_at(image.text, previous))
                        .filter(|word| word & 0xffe0_001f == 0xd280_0001)
                        .map(|word| (word >> 5) & 0xffff);
                    if argument.is_none_or(|amount| amount == 0 || amount >= width) {
                        return Err(
                            "native rotate fast entry requires an in-range X1 literal".into()
                        );
                    }
                    if !checked_transfers {
                        check_rotate_caller_transfers(image.text, &range)?;
                        checked_transfers = true;
                    }
                    rotate_sites.insert(at);
                    target
                };
                actual.push((at - range.start, NativeCall::Direct(target)));
            } else if let Some(rotate) = rotate::decode(word) {
                actual.push((at - range.start, NativeCall::InlineRotate(rotate)));
            }
        }
        if expected.len() != actual.len() {
            return Err(format!(
                "native call sites differ from approved function {}",
                function.name
            ));
        }
        let mut sites = Vec::new();
        // Static site order proposes the bindings. Dynamic validation also
        // compares the reached target and arguments on every feasible path.
        for (source, (offset, native)) in expected.into_iter().zip(actual) {
            let callee = source.function;
            let mut call = LinkedCall::direct(offset, callee);
            let target = match native {
                NativeCall::Direct(target) => target,
                NativeCall::InlineRecordProbe(target, probe) => {
                    if !program
                        .functions
                        .get(callee)
                        .is_some_and(record_probe::admits)
                    {
                        return Err(
                            "inline cyclic record probe differs from its approved callee".into(),
                        );
                    }
                    if checked_probes.insert(target.start) {
                        record_probe::verify_leaf(image, target.clone())?;
                    }
                    call.record_probe = Some(probe);
                    target
                }
                NativeCall::InlineRotate(rotate) => {
                    check_rotate_site(program, &source, rotate)?;
                    call.rotate = Some(rotate);
                    sites.push(call);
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
            sites.push(call);
        }
        calls.insert(id, sites);
    }
    if !rotate_sites.is_empty() || !inline_probes.is_empty() {
        for (at, target) in direct_control_edges(image.text) {
            if rotate_sites.contains(&target) {
                return Err("native branch bypasses the rotate call's literal argument".into());
            }
            if let Some((&start, &end)) = inline_probes.range(..target).next_back()
                && target < end
                && !(start..end).contains(&at)
            {
                return Err("native branch enters an inline cyclic record probe's interior".into());
            }
        }
    }
    Ok(LinkedFunctions {
        ranges: bound,
        calls,
    })
}

// The full and tail entries agree for an in-range X1. The skipped
// instructions change only flags and X9, both caller-saved.
fn guarded_rotate_width(text: &[u8], range: &Range<usize>) -> Option<u32> {
    if range.len() != 6 * INSTRUCTION_BYTES {
        return None;
    }
    let start = range.start;
    let trap = text.len().checked_sub(INSTRUCTION_BYTES)?;
    if word_at(text, start) != Some(0xd100_0429)
        || word_at(text, start + 8) != Some(0x5400_0043)
        || branch_target(text, start + 12, B) != Some(trap)
        || word_at(text, trap) != Some(BRK)
        || word_at(text, start + 20) != Some(0xd65f_03c0)
    {
        return None;
    }
    match (word_at(text, start + 4), word_at(text, start + 16)) {
        (Some(0xf100_7d3f), Some(0x1ac1_2c00)) => Some(32),
        (Some(0xf100_fd3f), Some(0x9ac1_2c00)) => Some(64),
        _ => None,
    }
}

fn check_rotate_caller_transfers(text: &[u8], range: &Range<usize>) -> Result<(), String> {
    for at in range.clone().step_by(INSTRUCTION_BYTES) {
        let word = word_at(text, at).ok_or("invalid native function extent")?;
        if word & 0xfe00_0000 == 0xd600_0000 && word != 0xd65f_03c0 {
            return Err("native rotate caller has an unsupported indirect transfer".into());
        }
    }
    Ok(())
}

fn direct_control_edges(text: &[u8]) -> impl Iterator<Item = (usize, usize)> {
    (0..text.len())
        .step_by(INSTRUCTION_BYTES)
        .filter_map(move |at| {
            let word = word_at(text, at)?;
            let opcode = word & BRANCH_MASK;
            let target = if opcode == B || opcode == BL {
                branch_target(text, at, opcode)
            } else {
                conditional_displacement(word).and_then(|delta| at.checked_add_signed(delta))
            }?;
            Some((at, target))
        })
}

/// Produce position-independent bytes from a source-bound function. The
/// permitted relocations are direct function calls, audited import calls,
/// and branches to the shared terminal trap. A verified rotate tail call
/// relinks at the ordinary guarded entry with the same literal argument.
pub(crate) fn normalize_body(
    text: &[u8],
    range: Range<usize>,
    calls: &[LinkedCall],
    external_calls: &BTreeMap<usize, Import>,
) -> Result<NormalizedBody, String> {
    let trap = text
        .len()
        .checked_sub(INSTRUCTION_BYTES)
        .filter(|&at| word_at(text, at) == Some(BRK))
        .ok_or("linked provider image lacks its terminal trap")?;
    let bytes = text
        .get(range.clone())
        .filter(|bytes| !bytes.is_empty() && bytes.len().is_multiple_of(INSTRUCTION_BYTES))
        .ok_or("invalid linked provider range")?;
    let mut normalized = Vec::with_capacity(bytes.len());
    let mut relocations = Vec::new();
    let mut calls = calls.iter().filter(|call| call.rotate.is_none());
    for (index, &word) in bytes.as_chunks::<4>().0.iter().enumerate() {
        let offset = index * INSTRUCTION_BYTES;
        let at = range.start + offset;
        let word = u32::from_le_bytes(word);
        let opcode = word & BRANCH_MASK;
        let replacement = match opcode {
            BL => {
                let target = if let Some(&import) = external_calls.get(&at) {
                    BodyTarget::Import(import)
                } else {
                    let call = calls
                        .next()
                        .filter(|call| call.reference_offset() == offset)
                        .ok_or("provider call has no verified relocation target")?;
                    BodyTarget::Function(call.function)
                };
                relocations.push((offset, target));
                opcode
            }
            B if branch_target(text, at, B) == Some(trap) => {
                relocations.push((offset, BodyTarget::Trap));
                opcode
            }
            B if branch_target(text, at, B).is_none_or(|target| !range.contains(&target)) => {
                return Err("provider branch leaves its verified function".into());
            }
            _ if conditional_displacement(word).is_some_and(|displacement| {
                at.checked_add_signed(displacement)
                    .is_none_or(|target| !range.contains(&target))
            }) =>
            {
                return Err("provider conditional branch leaves its verified function".into());
            }
            _ if word & 0x1f00_0000 == 0x1000_0000 || word & 0x3b00_0000 == 0x1800_0000 => {
                return Err("provider uses an unsupported PC-relative data reference".into());
            }
            _ if word & 0xfe00_0000 == 0xd600_0000 && word != 0xd65f_03c0 => {
                return Err("provider uses an unsupported indirect control transfer".into());
            }
            _ => word,
        };
        normalized.extend(replacement.to_le_bytes());
    }
    if calls.next().is_some() {
        return Err("verified provider call is missing from its body".into());
    }
    Ok((normalized, relocations))
}

fn conditional_displacement(word: u32) -> Option<isize> {
    let bits = if word & 0xff00_0000 == 0x5400_0000 || word & 0x7e00_0000 == 0x3400_0000 {
        19 // B.cond, BC.cond, CBZ, and CBNZ
    } else if word & 0x7e00_0000 == 0x3600_0000 {
        14 // TBZ and TBNZ
    } else {
        return None;
    };
    let displacement = ((word << (27 - bits)) as i32 >> (32 - bits)) as isize;
    Some(displacement * INSTRUCTION_BYTES as isize)
}

enum CallWork<'a> {
    Block(&'a Block),
    Statement(&'a Stmt),
    Expression(&'a Expr),
    Emit(CallSite),
}

pub(crate) fn block_uses_only_calls(
    block: &Block,
    mut permits: impl FnMut(Callee) -> bool,
) -> bool {
    let mut calls = Vec::new();
    block_calls(block, &mut calls);
    calls
        .into_iter()
        .all(|site| matches!(site, CallSite::Call(callee, _) if permits(callee)))
}

// Keep the static call order of native lowering without following executable
// tree depth on the verifier's own process stack.
fn block_calls(block: &Block, calls: &mut Vec<CallSite>) {
    walk_code(block, |site| calls.push(site), |_| {});
}

/// Visit every expression of a block.
pub(crate) fn visit_expressions(block: &Block, visit: impl FnMut(&Expr)) {
    walk_code(block, |_| {}, visit);
}

pub(crate) fn arithmetic_source_spans(function: &Function) -> BTreeSet<(u32, u32)> {
    let mut spans = BTreeSet::new();
    walk_code(
        &function.body,
        |_| {},
        |expression| {
            if let ExprKind::Binary { op, .. } = &expression.kind
                && matches!(
                    op,
                    Binary::Add
                        | Binary::Subtract
                        | Binary::Multiply
                        | Binary::Divide
                        | Binary::Modulo
                )
                && let Some(span) = expression.arithmetic_span
            {
                spans.insert(span);
            }
        },
    );
    spans
}

fn walk_code(block: &Block, mut call: impl FnMut(CallSite), mut visit: impl FnMut(&Expr)) {
    let mut pending = vec![CallWork::Block(block)];
    while let Some(work) = pending.pop() {
        if let CallWork::Expression(expression) = &work {
            visit(expression);
        }
        match work {
            CallWork::Emit(site) => call(site),
            CallWork::Block(block) => {
                pending.extend(block.tail.as_deref().map(CallWork::Expression));
                pending.extend(block.statements.iter().rev().map(CallWork::Statement));
            }
            CallWork::Statement(statement) => match statement {
                Stmt::Set(_, value)
                | Stmt::SetField { value, .. }
                | Stmt::SetBorrowedField { value, .. }
                | Stmt::Eval(value)
                | Stmt::Return(value) => pending.push(CallWork::Expression(value)),
                Stmt::Store { base, index, value } => {
                    pending.push(CallWork::Expression(value));
                    pending.push(CallWork::Expression(index));
                    pending.push(CallWork::Expression(base));
                }
                Stmt::While {
                    condition, body, ..
                } => {
                    pending.push(CallWork::Block(body));
                    pending.push(CallWork::Expression(condition));
                }
                Stmt::Assert(_) | Stmt::ApplyLemma { .. } | Stmt::ScopeCheck(_) => {}
            },
            CallWork::Expression(expression) => match &expression.kind {
                ExprKind::Call { callee, args } => {
                    pending.push(CallWork::Emit(CallSite::call(*callee, args)));
                    pending.extend(args.iter().rev().map(CallWork::Expression));
                }
                ExprKind::Channel(operation) => {
                    pending.push(CallWork::Emit(CallSite::channel(operation)));
                    match operation {
                        ChannelOperation::Allocate { capacity, .. } => {
                            pending.push(CallWork::Expression(capacity));
                        }
                        ChannelOperation::CloseReceiver(value)
                        | ChannelOperation::CloseSender(value)
                        | ChannelOperation::Send { value, .. } => {
                            pending.push(CallWork::Expression(value));
                        }
                        ChannelOperation::Receive { .. } | ChannelOperation::RequestClose { .. } => {}
                    }
                }
                ExprKind::AllocateStorage { capacity, .. } => {
                    pending.push(CallWork::Emit(CallSite::Call(
                        Callee::External(Import::MemoryMap),
                        None,
                    )));
                    pending.push(CallWork::Expression(capacity));
                }
                ExprKind::ReleaseStorage { owner, .. } => {
                    pending.push(CallWork::Emit(CallSite::Call(
                        Callee::External(Import::MemoryUnmap),
                        None,
                    )));
                    pending.push(CallWork::Expression(owner));
                }
                ExprKind::InitializeStorage { value, .. } => {
                    pending.push(CallWork::Expression(value))
                }
                ExprKind::Binary { left, right, .. }
                | ExprKind::WrappingInteger { left, right, .. }
                | ExprKind::Index {
                    base: left,
                    index: right,
                    ..
                } => {
                    pending.push(CallWork::Expression(right));
                    pending.push(CallWork::Expression(left));
                }
                ExprKind::Cast { value, .. }
                | ExprKind::Reinterpret(value)
                | ExprKind::RepeatArray(value)
                | ExprKind::Borrow(value)
                | ExprKind::Len(value)
                | ExprKind::Project { base: value, .. }
                | ExprKind::ResultSuccess(value) => pending.push(CallWork::Expression(value)),
                ExprKind::Subslice { base, start, end } => {
                    pending.push(CallWork::Expression(end));
                    pending.push(CallWork::Expression(start));
                    pending.push(CallWork::Expression(base));
                }
                ExprKind::If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    pending.extend(else_body.as_ref().map(CallWork::Block));
                    pending.push(CallWork::Block(then_body));
                    pending.push(CallWork::Expression(condition));
                }
                ExprKind::MatchResult {
                    value,
                    success_body,
                    error_body,
                    ..
                } => {
                    pending.push(CallWork::Block(error_body));
                    pending.push(CallWork::Block(success_body));
                    pending.push(CallWork::Expression(value));
                }
                ExprKind::MatchTag { value, arms } => {
                    pending.extend(arms.iter().rev().map(|arm| CallWork::Block(&arm.body)));
                    pending.push(CallWork::Expression(value));
                }
                ExprKind::Array(values) | ExprKind::CheckedInteger { args: values, .. } => {
                    pending.extend(values.iter().rev().map(CallWork::Expression))
                }
                ExprKind::Pack { fields, .. } => pending.extend(
                    fields
                        .iter()
                        .rev()
                        .map(|(_, value)| CallWork::Expression(value)),
                ),
                ExprKind::Unit
                | ExprKind::Number(_)
                | ExprKind::Local(_)
                | ExprKind::MoveLocal(_)
                | ExprKind::Consume(_)
                | ExprKind::BorrowRecord { .. }
                | ExprKind::ReadBorrowedField { .. }
                | ExprKind::MoveField { .. }
                | ExprKind::RecordArray { .. }
                | ExprKind::StorageExtent { .. }
                | ExprKind::PopStorage { .. }
                | ExprKind::TransferStorage { .. }
                | ExprKind::ResultError => {}
            },
        }
    }
}

fn function_ranges(image: &PureImage<'_>, ranges: &[Range<usize>]) -> Result<Range<usize>, String> {
    let text = image.text;
    let trap = text
        .len()
        .checked_sub(INSTRUCTION_BYTES)
        .filter(|&at| word_at(text, at) == Some(BRK))
        .ok_or("native text is missing its terminal trap")?;
    let mut start = 0;
    let mut entry = None;
    for (index, range) in ranges.iter().enumerate() {
        if range.start != start
            || range.start >= range.end
            || range.end > trap
            || !range.end.is_multiple_of(INSTRUCTION_BYTES)
        {
            return Err("invalid native function range table".into());
        }
        if range.start == image.entry {
            entry = Some(range.clone());
        }
        if index + 1 < ranges.len() {
            if branch_target(text, range.end, B) != Some(trap) {
                return Err("native function ranges lack a separating trap branch".into());
            }
            start = range.end + INSTRUCTION_BYTES;
        } else if range.end != trap {
            return Err("native function ranges do not cover the linked text".into());
        }
    }
    entry.ok_or_else(|| "linked entry point does not match a native function entry".into())
}

fn word_at(text: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(
        text.get(at..at.checked_add(INSTRUCTION_BYTES)?)?
            .try_into()
            .ok()?,
    ))
}

pub(crate) fn branch_target(text: &[u8], at: usize, opcode: u32) -> Option<usize> {
    let word = word_at(text, at)?;
    if word & BRANCH_MASK != opcode {
        return None;
    }
    let displacement = ((word << 6) as i32 >> 6) as isize;
    at.checked_add_signed(displacement * INSTRUCTION_BYTES as isize)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{asm, elaborate, linked, macho_exec, parser};

    const SOURCE: &str = "
function checked(value: UInt8) -> UInt8 { value + 1 }
function backup(value: UInt8) -> UInt8 { value }
function main() -> UInt8 { checked(41) }
";

    // The stack operations, frame slots, and checked arithmetic mirror the
    // native C1 encoder. The trap is shared by both functions and the entry.
    const ASSEMBLY: &str = ".text
.globl _main
Lchecked:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    sub sp, sp, #16
    movz x10, #8
    sub x10, x29, x10
    str x0, [x10]
    movz x10, #8
    sub x10, x29, x10
    ldr x0, [x10]
    str x0, [sp, #-16]!
    movz x0, #1
    str x0, [sp, #-16]!
    ldr x0, [sp], #16
    ldr x9, [sp], #16
    adds x0, x9, x0
    b.lo 1f
    b Ltrap
1:
    lsr x10, x0, #8
    cbz x10, 2f
    b Ltrap
2:
    str x0, [sp, #-16]!
    ldr x0, [sp], #16
    mov sp, x29
    ldp x29, x30, [sp], #16
    ret
Lchecked_end:
    b Ltrap
Lbackup:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    str x0, [sp, #-16]!
    ldr x0, [sp], #16
    mov sp, x29
    ldp x29, x30, [sp], #16
    ret
Lbackup_end:
    b Ltrap
_main:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    movz x0, #41
    str x0, [sp, #-16]!
    ldr x0, [sp], #16
    bl Lchecked
Lafter_call:
    str x0, [sp, #-16]!
    ldr x0, [sp], #16
    mov sp, x29
    ldp x29, x30, [sp], #16
    ret
Ltrap:
    brk #0
";

    fn verify_fixture(source: &str, assembly: &str) -> Result<Ranges, String> {
        Ok(checked_fixture(source, assembly)?.1.ranges)
    }

    fn checked_fixture(source: &str, assembly: &str) -> Result<(Vec<u8>, LinkedFunctions), String> {
        let source = parser::parse_source(source).unwrap();
        let program = elaborate::elaborate(&source, &[], false).unwrap();
        let (object, labels) = asm::assemble_with_labels(assembly).unwrap();
        let range = |start, end| labels[start] as usize..labels[end] as usize;
        let mut ranges = vec![range("Lchecked", "Lchecked_end")];
        if labels.contains_key("Lunused") {
            ranges.push(range("Lunused", "Lunused_end"));
        }
        ranges.extend([range("Lbackup", "Lbackup_end"), range("_main", "Ltrap")]);
        // Recompute signatures and loader metadata for each changed program.
        let image = macho_exec::link(&object, b"unchecked receipt").unwrap();
        let parsed = linked::pure_image(&image).unwrap();
        let bound = bind(&parsed, &program, &ranges)?;
        verify_scalar(&parsed, &program, &bound)?;
        Ok((parsed.text.to_vec(), bound))
    }

    const NESTED_SOURCE: &str = "
function checked(value: UInt8) -> UInt8 requires value < 255 { value + 1 }
function backup(value: UInt8) -> UInt8 requires value < 254 { checked(value + 1) }
function main() -> UInt8 { backup(40) }
";

    fn nested_assembly() -> String {
        ASSEMBLY
            .replace(
                "Lbackup:\n    stp x29, x30, [sp, #-16]!\n    mov x29, sp",
                "Lbackup:\n    stp x29, x30, [sp, #-16]!\n    mov x29, sp\n    add x0, x0, #1\n    bl Lchecked",
            )
            .replace("movz x0, #41", "movz x0, #40")
            .replace("bl Lchecked\nLafter_call:", "bl Lbackup\nLafter_call:")
    }

    #[test]
    fn normalizes_only_bound_call_and_shared_trap_displacements_after_relinking() {
        let assembly = nested_assembly();
        let shifted = assembly.replace(
            "Lbackup:\n",
            "Lunused:\n    ret\nLunused_end:\n    b Ltrap\nLbackup:\n",
        );
        let (first, first_bound) = checked_fixture(NESTED_SOURCE, &assembly).unwrap();
        let (second, second_bound) = checked_fixture(NESTED_SOURCE, &shifted).unwrap();
        let imports = BTreeMap::new();
        for id in [0, 1] {
            let old = first_bound.ranges[&id].clone();
            let new = second_bound.ranges[&id].clone();
            assert_ne!(&first[old.clone()], &second[new.clone()]);
            let before = normalize_body(&first, old, &first_bound.calls[&id], &imports).unwrap();
            let after = normalize_body(&second, new, &second_bound.calls[&id], &imports).unwrap();
            assert_eq!(before, after);
            assert!(before.1.iter().any(|(_, target)| *target
                == if id == 1 {
                    BodyTarget::Function(0)
                } else {
                    BodyTarget::Trap
                }));
        }
    }

    #[test]
    fn rejects_untracked_references_when_normalizing_a_provider_body() {
        let words = |instruction| {
            [instruction, 0xd65f_03c0, BRK]
                .map(u32::to_le_bytes)
                .concat()
        };
        let imports = BTreeMap::new();
        for branch in [
            0x5400_0000,
            0x5400_0010,
            0xb400_0000,
            0x3500_0000,
            0x3600_0000,
            0x3700_0000,
        ] {
            assert!(normalize_body(&words(branch | (1 << 5)), 0..8, &[], &imports).is_ok());
            let error = normalize_body(&words(branch | (2 << 5)), 0..8, &[], &imports).unwrap_err();
            assert!(error.contains("conditional branch leaves"), "{error}");
        }
        for instruction in [0x1000_0000, 0x9000_0000, 0x5800_0000, 0xd61f_0000] {
            assert!(normalize_body(&words(instruction), 0..8, &[], &imports).is_err());
        }
    }

    #[test]
    fn rejects_semantic_changes_to_a_freshly_signed_linked_body_or_entry() {
        let verify = |assembly: &str| verify_fixture(SOURCE, assembly);
        assert_eq!(verify(ASSEMBLY).unwrap()[&0].start, 0);

        for (from, to, diagnostic) in [
            ("movz x0, #1\n", "movz x0, #2\n", "linked body differs"),
            ("bl Lchecked\n", "bl Lbackup\n", "linked body differs"),
            (
                "movz x0, #41\n",
                "movz x0, #40\n",
                "passes a different scalar argument",
            ),
            (
                "ldr x0, [sp], #16\n    bl Lchecked\n",
                "b Lafter_call\n    bl Lchecked\n",
                "makes or skips a typed-core call",
            ),
        ] {
            let mutated = ASSEMBLY.replace(from, to);
            assert_ne!(mutated, ASSEMBLY);
            let error = verify(&mutated).unwrap_err();
            assert!(error.contains(diagnostic), "{error}");
        }
    }

    #[test]
    fn checks_a_nested_call_precondition_across_the_callers_input_domain() {
        let assembly = nested_assembly();
        assert_eq!(verify_fixture(NESTED_SOURCE, &assembly).unwrap().len(), 3);
        for (instruction, diagnostic) in [
            ("add x0, x0, #0", "passes a different scalar argument"),
            ("add x0, x0, #2", "precondition is not established"),
        ] {
            let bad = assembly.replace("add x0, x0, #1", instruction);
            let error = verify_fixture(NESTED_SOURCE, &bad).unwrap_err();
            assert!(error.contains("linked body differs from backup"), "{error}");
            assert!(error.contains(diagnostic), "{error}");
        }
    }
    #[test]
    fn orders_large_reverse_call_graphs_and_rejects_cycles() {
        let count = 20_000;
        let ranges: Ranges = (0..count).map(|id| (id, id * 4..id * 4 + 4)).collect();
        let mut calls: BTreeMap<_, _> = (0..count)
            .map(|id| {
                let edges = if id + 1 == count {
                    vec![]
                } else {
                    vec![LinkedCall::direct(0, id + 1)]
                };
                (id, edges)
            })
            .collect();
        assert_eq!(
            scalar_check_order(&ranges, &calls, |_| true).unwrap(),
            (0..count).rev().collect::<Vec<_>>()
        );
        // Multiple call sites to the same function must all discharge.
        calls.get_mut(&0).unwrap().push(LinkedCall::direct(4, 1));
        assert_eq!(
            scalar_check_order(&ranges, &calls, |_| true).unwrap().len(),
            count
        );
        calls
            .get_mut(&(count - 1))
            .unwrap()
            .push(LinkedCall::direct(0, 0));
        assert!(
            scalar_check_order(&ranges, &calls, |_| true)
                .unwrap_err()
                .contains("acyclic")
        );
        calls.get_mut(&(count - 1)).unwrap()[0].function = count;
        assert!(
            scalar_check_order(&ranges, &calls, |_| true)
                .unwrap_err()
                .contains("unknown")
        );
    }
}
