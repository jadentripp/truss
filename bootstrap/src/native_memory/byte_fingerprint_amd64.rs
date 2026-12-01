// Copyright Bret Taylor

//! Cutpoint induction for the audited read-only byte fold on the x86-64
//! stack lowering.
//!
//! The typed function is the sequential fingerprint model: an accumulator
//! that starts at the offset basis and takes one wrapping XOR-and-multiply
//! step per byte, in order. The lowering keeps the accumulator and the index
//! in frame slots, so the cutpoint is the loop head with an empty operand
//! stack.

use std::collections::BTreeMap;

use super::{
    Budget, Check, Linear, Path, constrain_width, equal, implies, limit, number,
    word_fill_amd64::same_frame,
};
use crate::{
    amd64_decode::{Binary, Instruction, Kind, Memory, Place, RAX, RBP, RDX, Source},
    core_derivation,
    ir::Program,
    native_validate::{
        MAX_STEPS,
        amd64::{Machine, Next, Value, advance, decode},
    },
    verify_image::LinkedFunctions,
};

const OFFSET_BASIS: i128 = 14_695_981_039_346_656_037;
const PRIME: i128 = 1_099_511_628_211;

struct Fold {
    length: Linear,
    index: Linear,
    hash: Linear,
    byte: Linear,
    mixed: Linear,
    product: Linear,
}

#[derive(Clone)]
struct Execution {
    machine: Machine,
    // The byte read, the XOR, and the multiplication of one step, in order.
    stage: u8,
    stack: i64,
}

#[derive(Clone, Copy, PartialEq)]
enum Exit {
    Head,
    Return,
}

fn word(machine: &Machine, register: u8, expected: &Linear) -> Check<bool> {
    match &machine.registers[usize::from(register)] {
        Value::Word(value) => equal(&machine.path, value, expected),
        _ => Ok(false),
    }
}

fn trace(
    instructions: &[(usize, Instruction)],
    index: &BTreeMap<usize, usize>,
    fold: &Fold,
    machine: Machine,
    start: usize,
    head: usize,
    budget: &mut Budget,
) -> Check<Vec<(Exit, Execution)>> {
    let mut outcomes = Vec::new();
    let mut pending = vec![(
        start,
        true,
        Execution {
            machine,
            stage: 0,
            stack: 0,
        },
    )];
    while let Some((pc, first, mut state)) = pending.pop() {
        budget.step()?;
        state.stack = state.stack.max(-state.machine.sp);
        if pc == head && !first {
            outcomes.push((Exit::Head, state));
            limit(&outcomes)?;
            continue;
        }
        let &(at, instruction) = instructions
            .get(pc)
            .ok_or("byte fold flow leaves its validated range")?;
        let step = match instruction.kind {
            // movzx r32, byte [base + index]: the byte at the fold's index.
            Kind::Extend {
                width: 32,
                from: 8,
                signed: false,
                destination,
                source:
                    Place::Memory(Memory {
                        base: Some(base),
                        index: Some((position, 1)),
                        displacement: 0,
                    }),
            } => {
                let machine = &state.machine;
                let Value::Slice { view: 0, offset } = &machine.registers[usize::from(base)]
                else {
                    return Err("byte fold read lacks its slice base".into());
                };
                if state.stage != 0
                    || !equal(&machine.path, offset, &number(0))?
                    || !word(machine, position, &fold.index)?
                    || !implies(
                        &machine.path,
                        &fold.length.clone().sub(fold.index.clone())?.sub(number(1))?,
                    )?
                {
                    return Err("byte fold must read the one in-bounds byte at its index".into());
                }
                Some((destination, fold.byte.clone()))
            }
            // The accumulator mixed with the byte.
            Kind::Binary {
                operation: Binary::Xor,
                width: 64,
                destination: Place::Register(left),
                source: Source::Place(Place::Register(right)),
            } if left != right => {
                let machine = &state.machine;
                let mixes = |first: u8, second: u8| {
                    Ok::<_, String>(
                        word(machine, first, &fold.hash)? && word(machine, second, &fold.byte)?,
                    )
                };
                if state.stage != 1 || !(mixes(left, right)? || mixes(right, left)?) {
                    return Err("byte fold must mix the accumulator with the byte it read".into());
                }
                Some((left, fold.mixed.clone()))
            }
            // The low word of the product with the prime.
            Kind::SignedMultiply {
                width: 64,
                destination,
                source: Place::Register(source),
                immediate: None,
            } => {
                let machine = &state.machine;
                let scales = |first: u8, second: u8| {
                    Ok::<_, String>(
                        word(machine, first, &fold.mixed)? && word(machine, second, &number(PRIME))?,
                    )
                };
                if state.stage != 2 || !(scales(destination, source)? || scales(source, destination)?)
                {
                    return Err("byte fold must multiply the mixed word by its prime".into());
                }
                Some((destination, fold.product.clone()))
            }
            // The bootstrap takes the low word of the unsigned product in
            // RAX, which leaves the high word in RDX.
            Kind::Multiply {
                width: 64,
                operand: Place::Register(source),
            } => {
                let machine = &state.machine;
                let scales = |first: u8, second: u8| {
                    Ok::<_, String>(
                        word(machine, first, &fold.mixed)? && word(machine, second, &number(PRIME))?,
                    )
                };
                if state.stage != 2 || !(scales(RAX, source)? || scales(source, RAX)?) {
                    return Err("byte fold must multiply the mixed word by its prime".into());
                }
                state.machine.write(RDX, Value::Undefined)?;
                Some((RAX, fold.product.clone()))
            }
            _ => None,
        };
        if let Some((register, value)) = step {
            state.machine.write(register, Value::Word(value))?;
            state.machine.flags = None;
            state.stage += 1;
            pending.push((pc + 1, false, state));
            continue;
        }
        match advance(index, pc, at, instruction, state.machine.clone())? {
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
            Next::Trap(_) => return Err("byte fold can reach a native trap".into()),
            Next::Call(_) => return Err("linked byte fingerprint must be a leaf".into()),
        }
        limit(&pending)?;
    }
    Ok(outcomes)
}

// The one local frame slot that holds a constant after the entry segment.
fn constant_slot(machine: &Machine, constant: i128) -> Check<i64> {
    let slots: Vec<_> = machine
        .stack
        .iter()
        .filter(|&(&slot, value)| {
            slot < 0 && matches!(value, Value::Word(word) if *word == number(constant))
        })
        .map(|(&slot, _)| slot)
        .collect();
    match slots.as_slice() {
        [slot] => Ok(*slot),
        _ => Err("byte fold entry does not establish its accumulator and index".into()),
    }
}

pub(crate) fn verify(
    text: &[u8],
    program: &Program,
    id: usize,
    linked: &LinkedFunctions,
    lowering: crate::macho_amd64::Lowering,
) -> Check<String> {
    let model = core_derivation::check_fingerprint_model(program, id)?;
    let range = linked
        .ranges
        .get(&id)
        .ok_or("missing linked byte fingerprint")?;
    if !linked.calls[&id].is_empty() {
        return Err("linked byte fingerprint must be a leaf".into());
    }
    let (instructions, index) = decode(text, range)?;
    let edges: Vec<_> = instructions
        .iter()
        .filter_map(|&(at, instruction)| match instruction.kind {
            Kind::Jump(target) if target <= at => Some(Ok(target)),
            Kind::Branch { target, .. } if target <= at => {
                Some(Err("byte fold requires one unconditional backward edge"))
            }
            _ => None,
        })
        .collect::<Result<_, _>>()?;
    let [head] = edges.as_slice() else {
        return Err("byte fold requires one unconditional backward edge".into());
    };
    let head = index[head];

    let fold = Fold {
        length: Linear::symbol(0),
        index: Linear::symbol(1),
        hash: Linear::symbol(2),
        byte: Linear::symbol(3),
        mixed: Linear::symbol(4),
        product: Linear::symbol(5),
    };
    // Address nonwrapping is a boundary premise. Compare indices as
    // mathematical words.
    let mut entry: Path = Vec::new();
    constrain_width(&mut entry, &fold.length, 64)?;
    let slice = vec![
        Value::Slice {
            view: 0,
            offset: number(0),
        },
        Value::Word(fold.length.clone()),
    ];
    let mut budget = Budget(MAX_STEPS);
    let outcomes = trace(
        &instructions,
        &index,
        &fold,
        Machine::entry(lowering, entry.clone(), slice),
        0,
        head,
        &mut budget,
    )?;
    let [(Exit::Head, state)] = outcomes.as_slice() else {
        return Err("byte fold entry does not establish its loop head".into());
    };
    if state.stage != 0 {
        return Err("byte fold reads before its loop".into());
    }
    let hash_slot = constant_slot(&state.machine, OFFSET_BASIS)?;
    let index_slot = constant_slot(&state.machine, 0)?;

    let mut invariant = entry;
    invariant.extend([
        fold.index.clone(),
        fold.length.clone().sub(fold.index.clone())?,
    ]);
    for (word, width) in [
        (&fold.hash, 64),
        (&fold.byte, 8),
        (&fold.mixed, 64),
        (&fold.product, 64),
    ] {
        constrain_width(&mut invariant, word, width)?;
    }
    let mut assumed = state.machine.clone();
    assumed.path = invariant;
    // Treat previous-iteration temporaries as unknown. Any read before a
    // write must use a frame slot established at the cutpoint.
    for (register, value) in assumed.registers.iter_mut().enumerate() {
        if register != usize::from(RBP) {
            *value = Value::Undefined;
        }
    }
    assumed.stack.insert(hash_slot, Value::Word(fold.hash.clone()));
    assumed.stack.insert(index_slot, Value::Word(fold.index.clone()));
    assumed.flags = None;
    let iterations = trace(
        &instructions,
        &index,
        &fold,
        assumed.clone(),
        head,
        head,
        &mut budget,
    )?;
    let slot = |machine: &Machine, slot: i64, expected: &Linear| match machine.stack.get(&slot) {
        Some(Value::Word(value)) => equal(&machine.path, value, expected),
        _ => Ok(false),
    };
    let (mut has_back_edge, mut has_return) = (false, false);
    for (exit, state) in &iterations {
        let machine = &state.machine;
        match exit {
            Exit::Head => {
                let next = fold.index.clone().add(number(1))?;
                if state.stage != 3
                    || !slot(machine, index_slot, &next)?
                    || !slot(machine, hash_slot, &fold.product)?
                    || !implies(&machine.path, &fold.length.clone().sub(next)?)?
                    || !same_frame(machine, &assumed, &[hash_slot, index_slot])?
                {
                    return Err(
                        "byte fold back edge must take one step and preserve its loop state".into(),
                    );
                }
                has_back_edge = true;
            }
            Exit::Return => {
                if state.stage != 0
                    || !machine.restores_entry()
                    || !equal(&machine.path, &fold.index, &fold.length)?
                    || !word(machine, RAX, &fold.hash)?
                {
                    return Err("byte fold exit must return its accumulator at the end of the slice and restore its frame".into());
                }
                has_return = true;
            }
        }
    }
    if !has_back_edge || !has_return {
        return Err("byte fold proof did not cover both loop outcomes".into());
    }
    let stack = iterations
        .iter()
        .map(|(_, state)| state.stack)
        .chain([state.stack])
        .max()
        .unwrap_or(0);
    let arguments = lowering.arguments();
    Ok(format!(
        "scope selected linked read-only byte fingerprint\n\
         claim termination, one in-bounds byte read per element in order, wrapping 64-bit XOR-and-multiply fold, unchanged memory, no trap, and frame restoration\n\
         premises valid x86-64 call with the live initialized readable slice base and its length in {arguments}, representable base + length, {stack} aligned writable stack bytes disjoint from the slice, and ordinary uninterrupted execution\n\
         core-model-sha256 {model}\n"
    ))
}
