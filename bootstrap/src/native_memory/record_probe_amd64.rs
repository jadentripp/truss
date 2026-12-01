// Copyright Bret Taylor

//! Cutpoint induction for a whole symbolic-length cyclic probe on the x86-64
//! stack lowering.
//!
//! The typed function has the one admitted probe shape. The lowering keeps
//! the position and the remaining count in frame slots, so the cutpoint is
//! the loop head with an empty operand stack. One pass from the entry finds
//! those two slots as the ones that an iteration changes, and a second pass
//! proves the step for an arbitrary position and count.

use std::collections::BTreeMap;

use super::{
    Budget, Check, Linear, Path, Relation, constrain_width, equal, implies, limit, number,
    record_probe::admits, restrict, word_fill_amd64::same_frame,
};
use crate::{
    macho_amd64::Lowering,
    amd64_decode::{Binary, Instruction, Kind, Memory, Place, RAX, RBP, RCX, RDX, Source},
    ir::Program,
    native_validate::{
        MAX_STEPS,
        amd64::{Machine, Next, Value, advance, decode},
    },
    verify_image::LinkedFunctions,
};

const ROW_BYTES: i128 = 16;
const COUNT_OFFSET: i64 = 8;

struct Probe {
    length: Linear,
    key: Linear,
    position: Linear,
    remaining: Linear,
    row_key: Linear,
    row_count: Linear,
    residue: Linear,
}

#[derive(Clone)]
struct Execution {
    machine: Machine,
    divided: bool,
    read_key: bool,
    read_count: bool,
    writes: u8,
    stack: i64,
}

#[derive(Clone, Copy, PartialEq)]
enum Exit {
    Head,
    Return,
    Trap,
}

fn holds(machine: &Machine, value: &Value, expected: &Linear) -> Check<bool> {
    match value {
        Value::Word(value) => equal(&machine.path, value, expected),
        _ => Ok(false),
    }
}

fn register(machine: &Machine, register: u8) -> &Value {
    &machine.registers[usize::from(register)]
}

// The field offset of an access to the row at the probe's position.
fn row_field(probe: &Probe, machine: &Machine, memory: Memory) -> Check<Option<i64>> {
    let Memory {
        base: Some(base),
        index: None,
        displacement,
    } = memory
    else {
        return Ok(None);
    };
    let Value::Slice { view: 0, offset } = register(machine, base) else {
        return Ok(None);
    };
    if !matches!(displacement, 0 | COUNT_OFFSET)
        || !equal(&machine.path, offset, &probe.position.clone().scale(ROW_BYTES)?)?
        || !implies(
            &machine.path,
            &probe.length.clone().sub(probe.position.clone())?.sub(number(1))?,
        )?
    {
        return Err("cyclic record probe access leaves the row at its position".into());
    }
    Ok(Some(displacement))
}

fn trace(
    instructions: &[(usize, Instruction)],
    index: &BTreeMap<usize, usize>,
    probe: &Probe,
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
            divided: false,
            read_key: false,
            read_count: false,
            writes: 0,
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
            .ok_or("cyclic record probe flow leaves its validated range")?;
        let handled = match instruction.kind {
            // The unsigned residue of the key at a nonzero length. The
            // quotient is dead, and the residue is below the length.
            Kind::Divide {
                width: 64,
                operand: Place::Register(RCX),
                signed: false,
            } => {
                let machine = &mut state.machine;
                if state.divided
                    || !holds(machine, register(machine, RAX), &probe.key)?
                    || !holds(machine, register(machine, RDX), &number(0))?
                    || !holds(machine, register(machine, RCX), &probe.length)?
                    || !implies(&machine.path, &probe.length.clone().sub(number(1))?)?
                {
                    return Err(
                        "cyclic record probe must reduce its key by the nonzero length once".into(),
                    );
                }
                for fact in [
                    probe.residue.clone(),
                    probe.length.clone().sub(probe.residue.clone())?.sub(number(1))?,
                ] {
                    if !machine.path.contains(&fact) {
                        machine.path.push(fact);
                    }
                }
                machine.write(RAX, Value::Undefined)?;
                machine.write(RDX, Value::Word(probe.residue.clone()))?;
                machine.flags = None;
                state.divided = true;
                true
            }
            // The byte offset of a row below the length.
            Kind::SignedMultiply {
                width: 64,
                destination,
                source: Place::Register(source),
                immediate: Some(16),
            } => {
                let machine = &mut state.machine;
                let Value::Word(row) = register(machine, source).clone() else {
                    return Err("cyclic record probe scales a value that is not a row index".into());
                };
                if !implies(&machine.path, &row)?
                    || !implies(
                        &machine.path,
                        &probe.length.clone().sub(row.clone())?.sub(number(1))?,
                    )?
                {
                    return Err("cyclic record probe row offset may exceed the slice".into());
                }
                machine.write(destination, Value::Word(row.scale(ROW_BYTES)?))?;
                machine.flags = None;
                true
            }
            Kind::Binary {
                operation: Binary::Add,
                width: 64,
                destination: Place::Register(base),
                source: Source::Place(Place::Register(delta)),
            } if matches!(register(&state.machine, base), Value::Slice { .. }) => {
                let machine = &mut state.machine;
                let (Value::Slice { view, offset }, Value::Word(delta)) =
                    (register(machine, base).clone(), register(machine, delta).clone())
                else {
                    return Err("cyclic record probe forms an address from a non-offset".into());
                };
                machine.write(
                    base,
                    Value::Slice {
                        view,
                        offset: offset.add(delta)?,
                    },
                )?;
                machine.flags = None;
                true
            }
            // The bootstrap forms the row address in a scratch register.
            Kind::LoadAddress {
                destination,
                address: Memory { base: Some(base), index: Some((delta, 1)), displacement: 0 },
            } if matches!(register(&state.machine, base), Value::Slice { .. }) => {
                let machine = &mut state.machine;
                let (Value::Slice { view, offset }, Value::Word(delta)) =
                    (register(machine, base).clone(), register(machine, delta).clone())
                else {
                    return Err("cyclic record probe forms an address from a non-offset".into());
                };
                machine.write(
                    destination,
                    Value::Slice {
                        view,
                        offset: offset.add(delta)?,
                    },
                )?;
                true
            }
            Kind::Move {
                width: 64,
                destination: Place::Register(destination),
                source: Source::Place(Place::Memory(memory)),
            } => match row_field(probe, &state.machine, memory)? {
                Some(field) => {
                    let (seen, value) = if field == 0 {
                        (&mut state.read_key, &probe.row_key)
                    } else {
                        (&mut state.read_count, &probe.row_count)
                    };
                    if std::mem::replace(seen, true) || state.writes != 0 {
                        return Err(
                            "cyclic record probe must read each field of its row once".into(),
                        );
                    }
                    state.machine.write(destination, Value::Word(value.clone()))?;
                    true
                }
                None => false,
            },
            Kind::Move {
                width: 64,
                destination: Place::Memory(memory),
                source: Source::Place(Place::Register(source)),
            } => match row_field(probe, &state.machine, memory)? {
                Some(field) => {
                    let machine = &state.machine;
                    let value = register(machine, source);
                    // The self-hosted lowering stores a record's last word
                    // first, and the bootstrap its first.
                    let first = match machine.lowering {
                        Lowering::SelfHosted => COUNT_OFFSET,
                        Lowering::Bootstrap => 0,
                    };
                    let ordered = (state.writes == 0) == (field == first)
                        && state.writes < 2
                        && if field == COUNT_OFFSET {
                            holds(machine, value, &probe.row_count.clone().add(number(1))?)?
                        } else {
                            holds(machine, value, &probe.key)?
                        };
                    if !ordered || !state.read_key || !state.read_count {
                        return Err(
                            "cyclic record probe must write the incremented count and the key in its lowering's order"
                                .into(),
                        );
                    }
                    state.writes += 1;
                    true
                }
                None => false,
            },
            _ => false,
        };
        if handled {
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
            Next::Return(machine) => outcomes.push((Exit::Return, Execution { machine, ..state })),
            Next::Trap(machine) => outcomes.push((Exit::Trap, Execution { machine, ..state })),
            Next::Call(_) => return Err("cyclic record probe must be a leaf".into()),
        }
        limit(&outcomes)?;
        limit(&pending)?;
    }
    Ok(outcomes)
}

// Whether no feasible path through `facts` remains.
fn excluded(path: &Path, facts: &[(Linear, Relation)]) -> Check<bool> {
    let mut paths = vec![path.clone()];
    for (value, relation) in facts {
        let mut next = Vec::new();
        for path in &paths {
            next.extend(restrict(path, value, *relation)?);
        }
        paths = next;
    }
    Ok(paths.is_empty())
}

// Check the outcomes of one step from the loop head. `slots` are the
// position and remaining slots, with the frame that every step preserves.
fn check_step(
    probe: &Probe,
    outcomes: &[(Exit, Execution)],
    frame: Option<(&Machine, i64, i64)>,
) -> Check<()> {
    let differs = probe.row_key.clone().sub(probe.key.clone())?;
    let (mut advances, mut finds, mut exhausts) = (false, false, false);
    for (exit, state) in outcomes {
        let machine = &state.machine;
        let path = &machine.path;
        let both = state.read_key && state.read_count;
        // The row is found exactly when its count is zero or its key matches.
        let found = excluded(
            path,
            &[
                (probe.row_count.clone(), Relation::Gt),
                (differs.clone(), Relation::Ne),
            ],
        )?;
        let absent = excluded(path, &[(probe.row_count.clone(), Relation::Eq)])?
            && excluded(path, &[(differs.clone(), Relation::Eq)])?;
        match exit {
            Exit::Head => {
                if !both || state.writes != 0 || !absent {
                    return Err("cyclic record probe continues past a matching row".into());
                }
                if let Some((assumed, position, remaining)) = frame {
                    let next = probe.position.clone().add(number(1))?;
                    let wraps = equal(path, &next, &probe.length)?;
                    let expected = if wraps { number(0) } else { next.clone() };
                    let step = probe.remaining.clone().sub(number(1))?;
                    let slot = |slot: i64, expected: &Linear| match machine.stack.get(&slot) {
                        Some(value) => holds(machine, value, expected),
                        None => Ok(false),
                    };
                    if !slot(position, &expected)?
                        || (!wraps && !implies(path, &probe.length.clone().sub(next)?.sub(number(1))?)?)
                        || !slot(remaining, &step)?
                        || !implies(path, &step)?
                        || !same_frame(machine, assumed, &[position, remaining])?
                    {
                        return Err(
                            "cyclic record probe back edge must advance cyclically and preserve its loop state"
                                .into(),
                        );
                    }
                }
                advances = true;
            }
            Exit::Return if state.writes == 2 => {
                if !both
                    || !found
                    || !machine.restores_entry()
                    || !holds(machine, register(machine, RAX), &number(1))?
                {
                    return Err("cyclic record probe must report the row it replaced".into());
                }
                finds = true;
            }
            Exit::Return => {
                if state.read_key
                    || state.read_count
                    || state.writes != 0
                    || !machine.restores_entry()
                    || !holds(machine, register(machine, RAX), &number(0))?
                    || !equal(path, &probe.remaining, &number(0))?
                {
                    return Err(
                        "cyclic record probe must report absence only after its last row".into(),
                    );
                }
                exhausts = true;
            }
            // The count overflow traps before either write.
            Exit::Trap => {
                if !both
                    || state.writes != 0
                    || !found
                    || !equal(path, &probe.row_count, &number(i128::from(u64::MAX)))?
                {
                    return Err("cyclic record probe can reach a native trap".into());
                }
            }
        }
    }
    if !advances || !finds || (frame.is_some() && !exhausts) {
        return Err("cyclic record probe proof did not cover every loop outcome".into());
    }
    Ok(())
}

pub(crate) fn verify(
    text: &[u8],
    program: &Program,
    id: usize,
    linked: &LinkedFunctions,
    lowering: Lowering,
) -> Check<String> {
    if !admits(&program.functions[id]) {
        return Err("typed function is outside the cyclic record probe subset".into());
    }
    let range = linked.ranges[&id].clone();
    if !linked.calls[&id].is_empty() {
        return Err("cyclic record probe must be a leaf".into());
    }
    let (instructions, index) = decode(text, &range)?;
    let edges: Vec<_> = instructions
        .iter()
        .filter_map(|&(at, instruction)| match instruction.kind {
            Kind::Jump(target) if target <= at => Some(Ok(target)),
            Kind::Branch { target, .. } if target <= at => {
                Some(Err("cyclic record probe requires one unconditional backward edge"))
            }
            _ => None,
        })
        .collect::<Result<_, _>>()?;
    let [head] = edges.as_slice() else {
        return Err("cyclic record probe requires one unconditional backward edge".into());
    };
    let head = index[head];

    let length = Linear::symbol(0);
    let key = Linear::symbol(1);
    let residue = Linear::symbol(6);
    // Address nonwrapping is a boundary premise: 16 * length is representable.
    let mut entry: Path = vec![
        length.clone(),
        number(i128::from(u64::MAX)).sub(length.clone().scale(ROW_BYTES)?)?,
    ];
    constrain_width(&mut entry, &key, 64)?;
    let rows = |path: Path| {
        Machine::entry(
            lowering,
            path,
            vec![
                Value::Slice {
                    view: 0,
                    offset: number(0),
                },
                Value::Word(length.clone()),
                Value::Word(key.clone()),
            ],
        )
    };
    let symbols = |position: Linear, remaining: Linear, path: &mut Path| -> Check<Probe> {
        let probe = Probe {
            length: length.clone(),
            key: key.clone(),
            position,
            remaining,
            row_key: Linear::symbol(4),
            row_count: Linear::symbol(5),
            residue: residue.clone(),
        };
        constrain_width(path, &probe.row_key, 64)?;
        constrain_width(path, &probe.row_count, 64)?;
        Ok(probe)
    };
    let mut budget = Budget(MAX_STEPS);

    // The entry returns false at length zero, or reaches the head with the
    // position at the key's residue and the whole length remaining.
    let first = symbols(residue.clone(), length.clone(), &mut entry)?;
    let outcomes = trace(&instructions, &index, &first, rows(entry.clone()), 0, head, &mut budget)?;
    let mut at_head = None;
    for (exit, state) in outcomes {
        let machine = &state.machine;
        match exit {
            Exit::Head if at_head.is_none() && state.divided && !state.read_key && !state.read_count => {
                at_head = Some(state)
            }
            Exit::Return
                if !state.divided
                    && machine.restores_entry()
                    && holds(machine, register(machine, RAX), &number(0))?
                    && equal(&machine.path, &length, &number(0))? => {}
            _ => return Err("cyclic record probe entry does not establish its loop head".into()),
        }
    }
    let at_head = at_head.ok_or("cyclic record probe entry does not establish its loop head")?;

    // One step from the entry state changes exactly the two loop slots.
    let mut discovery = at_head.machine.clone();
    for (register, value) in discovery.registers.iter_mut().enumerate() {
        if register != usize::from(RBP) {
            *value = Value::Undefined;
        }
    }
    discovery.flags = None;
    let steps = trace(&instructions, &index, &first, discovery.clone(), head, head, &mut budget)?;
    check_step(&first, &steps, None)?;
    let mut changed = BTreeMap::new();
    for (exit, state) in &steps {
        if *exit != Exit::Head {
            continue;
        }
        for (&slot, before) in &discovery.stack {
            let same = match (state.machine.stack.get(&slot), before) {
                (Some(Value::Word(after)), Value::Word(before)) => {
                    equal(&state.machine.path, after, before)?
                }
                (Some(_), Value::Word(_)) | (None, _) => false,
                (Some(_), _) => true,
            };
            if !same {
                changed.insert(slot, before.clone());
            }
        }
    }
    let slot_of = |expected: &Linear| -> Check<i64> {
        let slots: Vec<_> = changed
            .iter()
            .filter(|(_, value)| matches!(value, Value::Word(word) if word == expected))
            .map(|(&slot, _)| slot)
            .collect();
        match slots.as_slice() {
            [slot] if changed.len() == 2 => Ok(*slot),
            _ => Err("cyclic record probe does not keep one position and one remaining count".into()),
        }
    };
    let (position_slot, remaining_slot) = (slot_of(&residue)?, slot_of(&length)?);

    // The step from an arbitrary position below the length with at most the
    // length remaining.
    let position = Linear::symbol(2);
    let remaining = Linear::symbol(3);
    let mut invariant = entry;
    invariant.extend([
        length.clone().sub(number(1))?,
        position.clone(),
        length.clone().sub(position.clone())?.sub(number(1))?,
        remaining.clone(),
        length.clone().sub(remaining.clone())?,
    ]);
    let probe = symbols(position.clone(), remaining.clone(), &mut invariant)?;
    let mut assumed = discovery;
    assumed.path = invariant;
    assumed.stack.insert(position_slot, Value::Word(position));
    assumed.stack.insert(remaining_slot, Value::Word(remaining));
    let iterations = trace(&instructions, &index, &probe, assumed.clone(), head, head, &mut budget)?;
    check_step(
        &probe,
        &iterations,
        Some((&assumed, position_slot, remaining_slot)),
    )?;
    let stack = iterations
        .iter()
        .chain(&steps)
        .map(|(_, state)| state.stack)
        .chain([at_head.stack])
        .max()
        .unwrap_or(0);
    let arguments = lowering.arguments();
    let order = match lowering {
        Lowering::SelfHosted => "count/key",
        Lowering::Bootstrap => "key/count",
    };
    Ok(format!(
        "scope symbolic-length cyclic probe over two-UInt64 records\n\
         claim loop entry, back edge, and exit establish termination and preserve the return value, count-overflow trap before any write, exact key/count reads and ordered {order} writes, and unchanged storage outside the selected row\n\
         premises valid x86-64 call with the aligned slice base, its length, and the key in {arguments}, exclusive live initialized readable and writable rows, representable 16 * length and base + 16 * length, {stack} aligned writable stack bytes disjoint from the rows, and ordinary uninterrupted execution\n"
    ))
}
