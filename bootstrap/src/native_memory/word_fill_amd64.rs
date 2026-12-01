// Copyright Bret Taylor

//! Symbolic paths for exact linked UInt64 stores and cutpoint induction for
//! fill, on the x86-64 stack lowering.
//!
//! The lowering keeps its loop state in frame slots, so the cutpoint is the
//! loop head with an empty operand stack. The index is the one local that the
//! entry segment initializes to zero.

use std::{collections::BTreeMap, ops::Range};

use super::{
    Budget, Check, Linear, Path, Relation, constrain_width, equal, implies, limit, number,
    restrict, word_fill::admits,
};
use crate::{
    amd64_decode::{Instruction, Kind, Memory, Place, RAX, RBP, Source},
    core_derivation,
    ir::Program,
    native_validate::{
        MAX_STEPS,
        amd64::{Machine, Next, Value, advance, decode},
    },
    verify_image::LinkedFunctions,
};

struct Body {
    instructions: Vec<(usize, Instruction)>,
    index: BTreeMap<usize, usize>,
    // The offset of the helper call, when the body has one.
    call: Option<usize>,
}

fn body(text: &[u8], range: &Range<usize>, call: Option<(usize, usize)>) -> Check<Body> {
    let (instructions, index) = decode(text, range)?;
    let mut site = None;
    for &(at, instruction) in &instructions {
        match instruction.kind {
            Kind::Call(target) => {
                let Some((offset, helper)) = call else {
                    return Err("word fill helper must be acyclic and call-free".into());
                };
                if at != range.start + offset || target != helper {
                    return Err("word fill call does not enter its checked helper".into());
                }
                site = Some(at);
            }
            Kind::Jump(target) | Kind::Branch { target, .. }
                if target <= at && call.is_none() =>
            {
                return Err("word fill helper must be acyclic and call-free".into());
            }
            _ => {}
        }
    }
    Ok(Body {
        instructions,
        index,
        call: site,
    })
}

struct Words {
    length: Linear,
    index: Linear,
    cell: Linear,
}

impl Words {
    fn remaining(&self) -> Check<Linear> {
        self.length.clone().sub(self.index.clone())
    }

    fn in_bounds(&self, machine: &Machine) -> Check<()> {
        if !implies(&machine.path, &self.remaining()?.sub(number(1))?)? {
            return Err("word fill index may exceed the slice extent".into());
        }
        Ok(())
    }

    // Whether a base and an index name the cell at the proof's index.
    fn address(&self, machine: &Machine, base: &Value, index: &Value) -> Check<()> {
        let (Value::Slice { view: 0, offset }, Value::Word(index)) = (base, index) else {
            return Err("word fill access lacks its slice base".into());
        };
        if !equal(&machine.path, offset, &number(0))?
            || !equal(&machine.path, index, &self.index)?
        {
            return Err("word slice access targets the wrong cell".into());
        }
        self.in_bounds(machine)
    }

    fn slice(&self) -> [Value; 2] {
        [
            Value::Slice {
                view: 0,
                offset: number(0),
            },
            Value::Word(self.length.clone()),
        ]
    }
}

fn matches_word(machine: &Machine, value: &Value, expected: &Linear) -> Check<bool> {
    match value {
        Value::Word(value) => equal(&machine.path, value, expected),
        _ => Ok(false),
    }
}

#[derive(Clone)]
struct Execution {
    machine: Machine,
    calls: u8,
    accesses: u8,
    stack: i64,
}

#[derive(Clone, Copy, PartialEq)]
enum Exit {
    Head,
    Return,
}

#[derive(Clone, Copy)]
enum Segment {
    Entry { head: usize },
    Helper,
    Store,
    Loop { head: usize, helper_stack: i64 },
}

// A 64-bit load or store of the cell at [base + index * 8].
fn word_access(instruction: Instruction) -> Option<(u8, u8, u8, bool)> {
    let cell = |memory: Memory| match memory {
        Memory {
            base: Some(base),
            index: Some((index, 8)),
            displacement: 0,
        } => Some((base, index)),
        _ => None,
    };
    match instruction.kind {
        Kind::Move {
            width: 64,
            destination: Place::Register(register),
            source: Source::Place(Place::Memory(memory)),
        } => cell(memory).map(|(base, index)| (register, base, index, true)),
        Kind::Move {
            width: 64,
            destination: Place::Memory(memory),
            source: Source::Place(Place::Register(register)),
        } => cell(memory).map(|(base, index)| (register, base, index, false)),
        _ => None,
    }
}

fn trace(
    body: &Body,
    words: &Words,
    machine: Machine,
    segment: Segment,
    budget: &mut Budget,
) -> Check<Vec<(Exit, Execution)>> {
    let (start, head) = match segment {
        Segment::Entry { head } => (0, Some(head)),
        Segment::Helper | Segment::Store => (0, None),
        Segment::Loop { head, .. } => (head, Some(head)),
    };
    let mut outcomes = Vec::new();
    let mut pending = vec![(
        start,
        true,
        Execution {
            machine,
            calls: 0,
            accesses: 0,
            stack: 0,
        },
    )];
    while let Some((pc, first, mut state)) = pending.pop() {
        budget.step()?;
        state.stack = state.stack.max(-state.machine.sp);
        if Some(pc) == head && !first {
            outcomes.push((Exit::Head, state));
            limit(&outcomes)?;
            continue;
        }
        let &(at, instruction) = body
            .instructions
            .get(pc)
            .ok_or("word fill flow leaves its validated range")?;
        if let Some((register, base, index, load)) = word_access(instruction) {
            let registers = &state.machine.registers;
            words.address(
                &state.machine,
                &registers[usize::from(base)],
                &registers[usize::from(index)],
            )?;
            let value = registers[usize::from(register)].clone();
            match (segment, state.accesses, load) {
                (Segment::Helper, 0, true) => state
                    .machine
                    .write(register, Value::Word(words.cell.clone()))?,
                (Segment::Helper, 1, false)
                    if matches_word(&state.machine, &value, &number(0))? => {}
                (Segment::Helper, ..) => {
                    return Err(
                        "word fill helper must read one cell and write zero to it once".into(),
                    );
                }
                (Segment::Store, 0, false)
                    if matches_word(&state.machine, &value, &words.cell)? => {}
                (Segment::Store, ..) => {
                    return Err("vacancy store must write the supplied marker once".into());
                }
                _ => {
                    return Err("word fill operator accesses the slice outside its helper".into());
                }
            }
            state.accesses += 1;
            pending.push((pc + 1, false, state));
            limit(&pending)?;
            continue;
        }
        match advance(&body.index, pc, at, instruction, state.machine.clone())? {
            Next::States(states) => {
                for (pc, machine) in states {
                    pending.push((
                        pc,
                        false,
                        Execution {
                            machine,
                            ..state.clone()
                        },
                    ));
                }
            }
            Next::Return(machine) => {
                outcomes.push((Exit::Return, Execution { machine, ..state }));
                limit(&outcomes)?;
            }
            Next::Trap(_) => return Err("word fill can reach a native trap".into()),
            Next::Call(mut machine) => {
                let Segment::Loop { helper_stack, .. } = segment else {
                    return Err("word fill calls its helper outside the loop".into());
                };
                if body.call != Some(at) || !machine.aligned() {
                    return Err("word fill call does not enter its checked helper".into());
                }
                let (base, length, index) = (
                    machine.argument(0, 3)?,
                    machine.argument(1, 3)?,
                    machine.argument(2, 3)?,
                );
                words.address(&machine, &base, &index)?;
                if state.calls != 0 || !matches_word(&machine, &length, &words.length)? {
                    return Err(
                        "word fill must call the checked helper once with the original slice"
                            .into(),
                    );
                }
                // The call pushes its return address beneath the arguments.
                let stack = state.stack.max(-machine.sp + 8 + helper_stack);
                machine.finish_call();
                machine.write(RAX, Value::Word(words.cell.clone()))?;
                pending.push((
                    pc + 1,
                    false,
                    Execution {
                        machine,
                        calls: 1,
                        accesses: state.accesses,
                        stack,
                    },
                ));
            }
        }
        limit(&pending)?;
    }
    Ok(outcomes)
}

fn peak(outcomes: &[(Exit, Execution)]) -> Check<i64> {
    outcomes
        .iter()
        .map(|(_, state)| state.stack)
        .max()
        .ok_or_else(|| "word fill has no feasible outcomes".into())
}

fn same_value(path: &Path, actual: &Value, expected: &Value) -> Check<bool> {
    match (actual, expected) {
        (Value::Word(a), Value::Word(b)) => equal(path, a, b),
        (
            Value::Slice { view: a, offset: x },
            Value::Slice { view: b, offset: y },
        ) if a == b => equal(path, x, y),
        (Value::Frame(a), Value::Frame(b)) => Ok(a == b),
        (Value::CallerFrame, Value::CallerFrame)
        | (Value::ReturnAddress, Value::ReturnAddress) => Ok(true),
        _ => Ok(false),
    }
}

// Whether a state keeps the stack pointer, the frame pointer, and every
// frame slot of the cutpoint other than the index.
pub(super) fn same_frame(machine: &Machine, expected: &Machine, skipped: &[i64]) -> Check<bool> {
    if machine.sp != expected.sp
        || !same_value(
            &machine.path,
            &machine.registers[usize::from(RBP)],
            &expected.registers[usize::from(RBP)],
        )?
    {
        return Ok(false);
    }
    for (&slot, value) in &expected.stack {
        if skipped.contains(&slot) {
            continue;
        }
        let Some(actual) = machine.stack.get(&slot) else {
            return Ok(false);
        };
        if !same_value(&machine.path, actual, value)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn prove_helper(
    body: &Body,
    words: &Words,
    invariant: &Path,
    budget: &mut Budget,
    lowering: crate::macho_amd64::Lowering,
) -> Check<i64> {
    let paths = restrict(invariant, &words.remaining()?, Relation::Gt)?;
    let [path] = paths.as_slice() else {
        return Err("word fill helper has no admitted inputs".into());
    };
    let [base, length] = words.slice();
    let entry = Machine::entry(
            lowering,
        path.clone(),
        vec![base, length, Value::Word(words.index.clone())],
    );
    let outcomes = trace(body, words, entry, Segment::Helper, budget)?;
    for (exit, state) in &outcomes {
        if *exit != Exit::Return
            || state.accesses != 2
            || !state.machine.restores_entry()
            || !matches_word(
                &state.machine,
                &state.machine.registers[usize::from(RAX)],
                &words.cell,
            )?
        {
            return Err(
                "word fill helper must restore its frame and return its old cell after a zero write"
                    .into(),
            );
        }
    }
    peak(&outcomes)
}

fn prove_loop(
    body: &Body,
    head: usize,
    words: &Words,
    entry: Path,
    invariant: Path,
    helper_stack: i64,
    budget: &mut Budget,
    lowering: crate::macho_amd64::Lowering,
) -> Check<i64> {
    let outcomes = trace(
        body,
        words,
        Machine::entry(lowering, entry, words.slice().into()),
        Segment::Entry { head },
        budget,
    )?;
    let [(Exit::Head, state)] = outcomes.as_slice() else {
        return Err("word fill entry does not establish its loop head".into());
    };
    // The index is the one local that the entry segment sets to zero.
    let zeroed: Vec<_> = state
        .machine
        .stack
        .iter()
        .filter(|&(&slot, value)| {
            slot < 0 && matches!(value, Value::Word(word) if *word == number(0))
        })
        .map(|(&slot, _)| slot)
        .collect();
    let [index] = zeroed.as_slice() else {
        return Err("word fill entry does not start at index zero".into());
    };
    let mut assumed = state.machine.clone();
    assumed.path = invariant;
    // Treat previous-iteration temporaries as unknown. Any read before a
    // write must use a frame slot established at the cutpoint.
    for (register, value) in assumed.registers.iter_mut().enumerate() {
        if register != usize::from(RBP) {
            *value = Value::Undefined;
        }
    }
    assumed.stack.insert(*index, Value::Word(words.index.clone()));
    assumed.flags = None;
    let iterations = trace(
        body,
        words,
        assumed.clone(),
        Segment::Loop { head, helper_stack },
        budget,
    )?;
    let mut has_back_edge = false;
    let mut has_return = false;
    for (exit, state) in &iterations {
        let machine = &state.machine;
        match exit {
            Exit::Head => {
                words.in_bounds(machine)?;
                let next = words.index.clone().add(number(1))?;
                let advanced = match machine.stack.get(index) {
                    Some(value) => matches_word(machine, value, &next)?,
                    None => false,
                };
                if state.calls != 1
                    || !advanced
                    || !implies(&machine.path, &words.length.clone().sub(next)?)?
                    || !same_frame(machine, &assumed, &[*index])?
                {
                    return Err(
                        "word fill back edge must advance one cell and preserve its loop state"
                            .into(),
                    );
                }
                has_back_edge = true;
            }
            Exit::Return => {
                if state.calls != 0
                    || !machine.restores_entry()
                    || !equal(&machine.path, &words.index, &words.length)?
                    || !matches_word(machine, &machine.registers[usize::from(RAX)], &words.length)?
                {
                    return Err("word fill exit must return the extent at the end of the slice and restore its frame".into());
                }
                has_return = true;
            }
        }
    }
    if !has_back_edge || !has_return {
        return Err("word fill proof did not cover both loop outcomes".into());
    }
    Ok(state.stack.max(peak(&iterations)?))
}

pub(crate) fn verify(
    text: &[u8],
    program: &Program,
    id: usize,
    linked: &LinkedFunctions,
    lowering: crate::macho_amd64::Lowering,
) -> Check<String> {
    if !admits(&program.functions[id]) {
        return Err("typed function is outside the word fill subset".into());
    }
    let (helper, model) = core_derivation::check_fill_model(program, id)?;
    let root_range = linked.ranges.get(&id).ok_or("missing linked word fill")?;
    let helper_range = linked
        .ranges
        .get(&helper)
        .ok_or("missing linked word fill helper")?;
    let [call] = linked.calls[&id].as_slice() else {
        return Err("word fill requires one linked helper call".into());
    };
    if call.function != helper || !linked.calls[&helper].is_empty() {
        return Err("word fill helper graph differs from the approved source".into());
    }
    let helper_body = body(text, helper_range, None)?;
    let root = body(text, root_range, Some((call.offset, helper_range.start)))?;
    let edges: Vec<_> = root
        .instructions
        .iter()
        .filter_map(|&(at, instruction)| match instruction.kind {
            Kind::Jump(target) if target <= at => Some(Ok(target)),
            Kind::Branch { target, .. } if target <= at => {
                Some(Err("word fill requires one unconditional backward edge"))
            }
            _ => None,
        })
        .collect::<Result<_, _>>()?;
    let [head] = edges.as_slice() else {
        return Err("word fill requires one unconditional backward edge".into());
    };
    let head = root.index[head];
    if head == 0 {
        return Err("word fill loop lacks an entry segment".into());
    }

    let words = Words {
        length: Linear::symbol(0),
        index: Linear::symbol(1),
        cell: Linear::symbol(2),
    };
    // Address nonwrapping is a boundary premise. Compare indices as mathematical words.
    let entry = vec![
        words.length.clone(),
        number(i128::from(u64::MAX / 8)).sub(words.length.clone())?,
    ];
    let mut invariant = entry.clone();
    invariant.extend([words.index.clone(), words.remaining()?]);
    constrain_width(&mut invariant, &words.cell, 64)?;
    let mut budget = Budget(MAX_STEPS);
    let helper_stack = prove_helper(&helper_body, &words, &invariant, &mut budget, lowering)?;
    let stack = prove_loop(
        &root,
        head,
        &words,
        entry,
        invariant,
        helper_stack,
        &mut budget,
        lowering,
    )?;
    let helper_name = &program.functions[helper].name;
    let arguments = lowering.arguments();
    Ok(format!(
        "scope symbolic-length UInt64 slice fill, including linked helper {helper_name} at __text+{:#x}..{:#x}\n\
         claim loop entry, back edge, and exit establish termination, zero-filled extent, returned extent, no trap, frame restoration, and unchanged storage outside the slice and private stack\n\
         helper claim one in-bounds UInt64 read followed by one zero write to the same cell, returning its old value\n\
         premises valid x86-64 call with the aligned slice base and its length in {arguments}, an exclusive live readable and writable initialized slice, representable 8 * length and base + 8 * length, {stack} aligned writable stack bytes disjoint from the slice, and ordinary uninterrupted execution\n\
         core-model-sha256 {model}\n",
        helper_range.start, helper_range.end,
    ))
}

pub(crate) fn verify_store(
    text: &[u8],
    program: &Program,
    id: usize,
    linked: &LinkedFunctions,
    lowering: crate::macho_amd64::Lowering,
) -> Check<String> {
    let model = core_derivation::check_publication_model(program, id)?;
    let range = linked
        .ranges
        .get(&id)
        .ok_or("missing linked vacancy store")?;
    let body = body(text, range, None)?;
    let words = Words {
        length: Linear::symbol(0),
        index: Linear::symbol(1),
        cell: Linear::symbol(2),
    };
    let home = Linear::symbol(3);
    let distance = Linear::symbol(4);
    let mut path = vec![
        words.length.clone(),
        number(i128::from(u64::MAX / 8)).sub(words.length.clone())?,
        words.index.clone(),
        words.remaining()?.sub(number(1))?,
    ];
    for word in [&home, &distance, &words.cell] {
        constrain_width(&mut path, word, 64)?;
    }
    let [base, length] = words.slice();
    let entry = Machine::entry(
            lowering,
        path,
        vec![
            base,
            length,
            Value::Word(home),
            Value::Word(distance),
            Value::Word(words.index.clone()),
            Value::Word(words.cell.clone()),
        ],
    );
    let outcomes = trace(&body, &words, entry, Segment::Store, &mut Budget(MAX_STEPS))?;
    for (exit, state) in &outcomes {
        if *exit != Exit::Return || state.accesses != 1 || !state.machine.restores_entry() {
            return Err("vacancy store must write exactly one cell and restore its frame".into());
        }
    }
    let stack = peak(&outcomes)?;
    let arguments = lowering.arguments();
    Ok(format!(
        "scope selected linked UInt64 vacancy store\n\
         claim one in-bounds UInt64 write of marker to buckets[at], all other cells unchanged, no trap, termination, and frame restoration\n\
         premises valid x86-64 call with the aligned slice base, its length, the home and distance words, at, and marker in {arguments}; at < length; live initialized exclusively borrowed storage; representable 8 * length and base + 8 * length; {stack} aligned writable stack bytes disjoint from the slice; ordinary uninterrupted execution\n\
         core-model-sha256 {model}\n",
    ))
}
