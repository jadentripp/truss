// Copyright Bret Taylor

//! Symbolic execution of the scalar x86-64 lowering of a self-hosted image.
//!
//! The private lowering is a stack machine. Operands occupy 16-byte slots
//! with their word at the low address, locals sit beneath the frame pointer,
//! and argument words sit above the return address with the last word nearest
//! it. A scalar result returns in RAX. Each word is an affine expression of
//! the argument words, and an operation that wraps or tests a word splits the
//! path on the facts that decide it.

use std::{collections::BTreeMap, ops::Range};

use super::{
    Budget, CallEvent, Check, Execution, LinkedCall, MAX_CALLS, MAX_FRAME_BYTES, MAX_NATIVE_WORDS,
    MAX_PATHS,
    MAX_STEPS, Outcome, Path, Relation, call_result, check_requirements, integer,
    modulus, restrict, scalar_bits, wrapping_paths,
};
use crate::{
    amd64_decode::{
        Binary, Count, Instruction, Kind, Memory, Place, RAX, RBP, RCX, RDX, RSP, Shift, Source,
        Unary,
    },
    ir::{Function, Ty},
    linear::Linear,
};

const WORD: u8 = 64;

#[derive(Clone)]
enum Value {
    Undefined,
    // A canonical unsigned 64-bit word.
    Word(Linear),
    // The low byte holds a Boolean and the rest of the register is stale.
    LowByte(bool),
    // A word shifted left, which only the matching right shift can consume.
    ShiftedLeft(Linear, u8),
    CallerFrame,
    ReturnAddress,
    // The frame pointer, as an offset from the stack pointer at entry.
    Frame(i64),
}

#[derive(Clone)]
enum Flags {
    // ADD, SUB, CMP, NEG, INC, and DEC of 64-bit words. `borrow` is CF.
    Arithmetic {
        left: Linear,
        right: Linear,
        subtract: bool,
        result: Linear,
        carry: Option<bool>,
    },
    // TEST of a word with itself, and logical operations on words.
    Logic(Linear),
    // SHR of a word by a constant: ZF holds exactly when the word fits.
    Fit(Linear, u8),
}

#[derive(Clone)]
struct Machine {
    registers: [Value; 16],
    sp: i64,
    stack: BTreeMap<i64, Value>,
    flags: Option<Flags>,
    path: Path,
    calls: Vec<CallEvent>,
}

fn word(value: i128) -> Value {
    Value::Word(Linear::constant(value))
}

impl Machine {
    fn read(&self, register: u8) -> Check<Linear> {
        match &self.registers[usize::from(register)] {
            Value::Word(value) => Ok(value.clone()),
            _ => Err(format!("native register {register} does not hold a scalar word")),
        }
    }

    fn write(&mut self, register: u8, value: Value) -> Check<()> {
        if register == RSP {
            return Err("native stack pointer receives a computed value".into());
        }
        self.registers[usize::from(register)] = value;
        Ok(())
    }

    // The offset from the entry stack pointer of an 8-byte stack slot.
    fn slot(&self, memory: Memory) -> Check<i64> {
        if memory.index.is_some() {
            return Err("scalar native code indexes memory".into());
        }
        let base = match memory.base {
            Some(RSP) => self.sp,
            Some(RBP) => match self.registers[usize::from(RBP)] {
                Value::Frame(offset) => offset,
                _ => return Err("native frame access precedes the frame pointer".into()),
            },
            _ => return Err("scalar native code addresses memory outside its frame".into()),
        };
        base.checked_add(memory.displacement)
            .filter(|offset| offset % 8 == 0)
            .ok_or_else(|| "native frame access is misaligned".into())
    }

    fn load(&self, memory: Memory) -> Check<Value> {
        let slot = self.slot(memory)?;
        self.stack
            .get(&slot)
            .cloned()
            .ok_or_else(|| "native load reads an uninitialized stack slot".into())
    }

    fn store(&mut self, memory: Memory, value: Value) -> Check<()> {
        let slot = self.slot(memory)?;
        // The return address and the argument words are not the callee's.
        if slot < self.sp || slot >= 0 {
            return Err("native store leaves the live frame".into());
        }
        self.stack.insert(slot, value);
        Ok(())
    }

    fn set_sp(&mut self, sp: i64) -> Check<()> {
        if sp > 0 || sp % 8 != 0 {
            return Err("native stack pointer leaves its frame".into());
        }
        // A larger frame needs the page probes of the general lowering.
        if sp < -MAX_FRAME_BYTES {
            return Err("native frame exceeds the scalar validation capacity".into());
        }
        // Released slots are dead.
        self.stack.retain(|&slot, _| slot >= sp);
        self.sp = sp;
        Ok(())
    }

    fn push(&mut self, value: Value) -> Check<()> {
        self.set_sp(self.sp - 8)?;
        self.stack.insert(self.sp, value);
        Ok(())
    }

    fn pop(&mut self) -> Check<Value> {
        let value = self
            .stack
            .get(&self.sp)
            .cloned()
            .ok_or("native pop reads an uninitialized stack slot")?;
        self.set_sp(self.sp + 8)?;
        Ok(value)
    }

    fn place(&self, place: Place) -> Check<Value> {
        match place {
            Place::Register(register) => Ok(self.registers[usize::from(register)].clone()),
            Place::Memory(memory) => self.load(memory),
        }
    }

    fn scalar(&self, place: Place) -> Check<Linear> {
        match self.place(place)? {
            Value::Word(value) => Ok(value),
            _ => Err("native operand does not hold a scalar word".into()),
        }
    }

    fn source(&self, source: Source) -> Check<Linear> {
        match source {
            Source::Place(place) => self.scalar(place),
            // An immediate is sign-extended to the word.
            Source::Immediate(value) => Ok(Linear::constant(i128::from(value as u64))),
        }
    }

    fn assign(&mut self, place: Place, value: Value) -> Check<()> {
        match place {
            Place::Register(register) => self.write(register, value),
            Place::Memory(memory) => self.store(memory, value),
        }
    }

    fn with_path(&self, path: Path) -> Self {
        Self {
            path,
            ..self.clone()
        }
    }
}

// The paths on which a condition code holds, or does not hold.
fn condition(state: &Machine, code: u8, truth: bool) -> Check<Vec<Path>> {
    let flags = state
        .flags
        .as_ref()
        .ok_or("native condition reads unset flags")?;
    let wanted = truth == (code & 1 == 0);
    let constant = |holds: bool| {
        Ok((holds == wanted)
            .then(|| state.path.clone())
            .into_iter()
            .collect())
    };
    let relate = |value: &Linear, relation: Relation| {
        restrict(
            &state.path,
            value,
            if wanted { relation } else { relation.negate() },
        )
    };
    let sign_bit = |value: &Linear| value.clone().sub(Linear::constant(modulus(WORD - 1)));
    match (code >> 1, flags) {
        // Overflow.
        (0, Flags::Arithmetic { left, right, subtract, .. }) => {
            let mut paths = Vec::new();
            for (path, result) in signed_result(&state.path, left, right, *subtract)? {
                let boundary = modulus(WORD - 1);
                let low = result.clone().add(Linear::constant(boundary))?;
                let high = Linear::constant(boundary - 1).sub(result)?;
                if wanted {
                    paths.extend(restrict(&path, &low, Relation::Lt)?);
                    paths.extend(restrict(&path, &high, Relation::Lt)?);
                } else {
                    for path in restrict(&path, &low, Relation::Ge)? {
                        paths.extend(restrict(&path, &high, Relation::Ge)?);
                    }
                }
            }
            Ok(paths)
        }
        (0, Flags::Logic(_)) => constant(false),
        // Carry, which is a borrow after a subtraction.
        (1, Flags::Arithmetic { carry: Some(carry), .. }) => constant(*carry),
        (1, Flags::Logic(_)) => constant(false),
        // Zero.
        (2, Flags::Arithmetic { result, .. }) | (2, Flags::Logic(result)) => {
            relate(result, Relation::Eq)
        }
        (2, Flags::Fit(value, bits)) => {
            relate(&value.clone().sub(Linear::constant(modulus(*bits)))?, Relation::Lt)
        }
        // Below or equal: an unsigned comparison of the two operands.
        (3, Flags::Arithmetic { left, right, subtract: true, carry: Some(_), .. }) => {
            relate(&left.clone().sub(right.clone())?, Relation::Le)
        }
        // Sign.
        (4, Flags::Arithmetic { result, .. }) | (4, Flags::Logic(result)) => {
            relate(&sign_bit(result)?, Relation::Ge)
        }
        // Signed less, and signed less or equal, of a subtraction.
        (6 | 7, Flags::Arithmetic { left, right, subtract: true, .. }) => {
            let relation = if code >> 1 == 6 { Relation::Lt } else { Relation::Le };
            let mut paths = Vec::new();
            for (path, difference) in signed_result(&state.path, left, right, true)? {
                paths.extend(restrict(
                    &path,
                    &difference,
                    if wanted { relation } else { relation.negate() },
                )?);
            }
            Ok(paths)
        }
        _ => Err("unsupported native flag condition".into()),
    }
}

// The mathematical signed sum or difference of two words.
fn signed_result(
    path: &Path,
    left: &Linear,
    right: &Linear,
    subtract: bool,
) -> Check<Vec<(Path, Linear)>> {
    let mut results = Vec::new();
    for (path, left) in integer::signed_paths(path, left, WORD)? {
        for (path, right) in integer::signed_paths(&path, right, WORD)? {
            let result = if subtract {
                left.clone().sub(right)?
            } else {
                left.clone().add(right)?
            };
            results.push((path, result));
        }
    }
    Ok(results)
}

// The wrapped word and the carry or borrow of a 64-bit sum or difference.
fn arithmetic(
    path: &Path,
    left: &Linear,
    right: &Linear,
    subtract: bool,
) -> Check<Vec<(Path, Linear, bool)>> {
    let raw = if subtract {
        left.clone().sub(right.clone())?
    } else {
        left.clone().add(right.clone())?
    };
    Ok(wrapping_paths(path, &raw, WORD)?
        .into_iter()
        .map(|(path, result)| {
            let wrapped = result != raw;
            (path, result, wrapped)
        })
        .collect())
}

struct Body<'a> {
    instructions: Vec<(usize, Instruction)>,
    index: BTreeMap<usize, usize>,
    calls: BTreeMap<usize, usize>,
    functions: &'a [Function],
}

/// Run the linked body of a scalar function on symbolic argument words.
pub(super) fn execute(
    text: &[u8],
    range: &Range<usize>,
    calls: &[LinkedCall],
    path: Path,
    parameters: Vec<Linear>,
    result: Ty,
    functions: &[Function],
) -> Check<Vec<Execution>> {
    let instructions = crate::verify_image::amd64::decode_function(text, range)?;
    if instructions.len() > MAX_NATIVE_WORDS {
        return Err("native function exceeds the validation capacity".into());
    }
    let body = Body {
        index: instructions
            .iter()
            .enumerate()
            .map(|(index, &(at, _))| (at, index))
            .collect(),
        calls: calls
            .iter()
            .map(|call| (range.start + call.offset, call.function))
            .collect(),
        instructions,
        functions,
    };
    let input_words = parameters.len();
    let mut initial = Machine {
        registers: [const { Value::Undefined }; 16],
        sp: 0,
        stack: BTreeMap::from([(0, Value::ReturnAddress)]),
        flags: None,
        path,
        calls: Vec::new(),
    };
    initial.registers[usize::from(RBP)] = Value::CallerFrame;
    // The last argument word is nearest the return address.
    for (index, value) in parameters.into_iter().enumerate() {
        let slot = 8 + 16 * (input_words - 1 - index) as i64;
        initial.stack.insert(slot, Value::Word(value));
    }
    let mut active = vec![(0, initial)];
    let mut outcomes = Vec::new();
    let mut budget = Budget(MAX_STEPS);
    while let Some((pc, state)) = active.pop() {
        budget.step()?;
        let &(at, instruction) = body
            .instructions
            .get(pc)
            .ok_or("native execution falls through the function")?;
        step(&body, pc, at, instruction, state, input_words, result, &mut active, &mut outcomes)?;
        if active.len() + outcomes.len() > MAX_PATHS {
            return Err("native validation path budget exhausted".into());
        }
    }
    Ok(outcomes)
}

#[allow(clippy::too_many_arguments)]
fn step(
    body: &Body<'_>,
    pc: usize,
    at: usize,
    instruction: Instruction,
    mut state: Machine,
    input_words: usize,
    result: Ty,
    active: &mut Vec<(usize, Machine)>,
    outcomes: &mut Vec<Execution>,
) -> Check<()> {
    // A fresh quotient is private to this instruction on this path.
    let fresh = 8 + MAX_CALLS + pc;
    let target = |target: usize| {
        body.index
            .get(&target)
            .copied()
            .ok_or("native branch leaves its function's instructions")
    };
    let mut next = |state: Machine| active.push((pc + 1, state));
    match instruction.kind {
        Kind::Return => {
            if state.sp != 0
                || !matches!(state.stack.get(&0), Some(Value::ReturnAddress))
                || !matches!(state.registers[usize::from(RBP)], Value::CallerFrame)
            {
                return Err("native return fails to restore its frame and return address".into());
            }
            let value = scalar_bits(result)
                .map(|_| state.read(RAX))
                .transpose()?;
            outcomes.push(Execution {
                path: state.path,
                calls: state.calls,
                outcome: Outcome::Return(value),
            });
        }
        Kind::Trap => outcomes.push(Execution {
            path: state.path,
            calls: state.calls,
            outcome: Outcome::Trap,
        }),
        Kind::Nop(_) => next(state),
        Kind::Call(_) => {
            let &id = body
                .calls
                .get(&at)
                .ok_or("native call lacks a checked destination")?;
            let callee = body.functions.get(id).ok_or("unknown native call target")?;
            // The entry stack pointer is eight bytes past an aligned address.
            if (state.sp + 8) % 16 != 0 || scalar_bits(callee.result).is_none() && callee.result != Ty::Unit {
                return Err("native call violates the scalar convention".into());
            }
            let arguments = (0..callee.parameters)
                .map(|index| {
                    let slot = state.sp + 16 * (callee.parameters - 1 - index) as i64;
                    match state.stack.get(&slot) {
                        Some(Value::Word(value)) if slot < 0 => Ok(value.clone()),
                        _ => Err(String::from("native call lacks a scalar argument word")),
                    }
                })
                .collect::<Check<Vec<_>>>()?;
            check_requirements(&state.path, callee, &arguments)?;
            let prefix = state.path.clone();
            let value = call_result(&mut state.path, input_words, state.calls.len(), callee.result)?;
            state.calls.push(CallEvent {
                function: id,
                arguments,
                prefix,
            });
            // The private convention preserves only the stack and frame.
            for register in 0..16 {
                if register != RSP && register != RBP {
                    state.registers[usize::from(register)] = Value::Undefined;
                }
            }
            state.flags = None;
            if let Some(value) = value {
                state.registers[usize::from(RAX)] = Value::Word(value);
            }
            next(state);
        }
        Kind::Jump(destination) => active.push((target(destination)?, state)),
        Kind::Branch {
            condition: code,
            target: destination,
        } => {
            for truth in [false, true] {
                let to = if truth { target(destination)? } else { pc + 1 };
                for path in condition(&state, code, truth)? {
                    active.push((to, state.with_path(path)));
                }
            }
        }
        Kind::Set {
            condition: code,
            destination: Place::Register(register),
        } => {
            for truth in [false, true] {
                for path in condition(&state, code, truth)? {
                    let mut state = state.with_path(path);
                    state.write(register, Value::LowByte(truth))?;
                    active.push((pc + 1, state));
                }
            }
        }
        Kind::Move {
            width: WORD,
            destination,
            source,
        } => {
            let value = match source {
                Source::Place(Place::Register(RSP)) if destination == Place::Register(RBP) => {
                    Value::Frame(state.sp)
                }
                Source::Place(place) => state.place(place)?,
                Source::Immediate(value) => word(i128::from(value as u64)),
            };
            if matches!(value, Value::Undefined) {
                return Err("native move reads an undefined value".into());
            }
            state.assign(destination, value)?;
            next(state);
        }
        // mov r32, r32 keeps the low half of a word.
        Kind::Move {
            width: 32,
            destination: Place::Register(register),
            source: Source::Place(source @ Place::Register(_)),
        } => {
            let value = state.scalar(source)?;
            for (path, low) in integer::low_word_paths(&state.path, &value, 32, fresh)? {
                let mut state = state.with_path(path);
                state.write(register, Value::Word(low))?;
                active.push((pc + 1, state));
            }
        }
        Kind::Move {
            width: 32,
            destination: Place::Register(register),
            source: Source::Immediate(value),
        } => {
            state.write(register, word(i128::from(value as u32)))?;
            next(state);
        }
        Kind::Extend {
            width,
            from,
            signed,
            destination,
            source: source @ Place::Register(_),
        } if signed == (width == WORD) => {
            if let (Value::LowByte(truth), false, 8) = (state.place(source)?, signed, from) {
                state.write(destination, word(i128::from(truth)))?;
                next(state);
                return Ok(());
            }
            let value = state.scalar(source)?;
            for (path, low) in integer::low_word_paths(&state.path, &value, from, fresh)? {
                if !signed {
                    let mut state = state.with_path(path);
                    state.write(destination, Value::Word(low))?;
                    active.push((pc + 1, state));
                    continue;
                }
                for (path, value) in integer::signed_paths(&path, &low, from)? {
                    for (path, extended) in integer::encode_paths(&path, &value, Ty::Signed(WORD))? {
                        let mut state = state.with_path(path);
                        state.write(destination, Value::Word(extended))?;
                        active.push((pc + 1, state));
                    }
                }
            }
        }
        Kind::Push(Source::Place(Place::Register(register))) => {
            let value = state.registers[usize::from(register)].clone();
            if matches!(value, Value::Undefined | Value::LowByte(_) | Value::ShiftedLeft(..)) {
                return Err("native push reads an undefined value".into());
            }
            state.push(value)?;
            next(state);
        }
        Kind::Pop(Place::Register(register)) => {
            let value = state.pop()?;
            state.write(register, value)?;
            next(state);
        }
        Kind::Leave => {
            let Value::Frame(frame) = state.registers[usize::from(RBP)] else {
                return Err("native frame pointer is not a frame address".into());
            };
            if frame < state.sp {
                return Err("native frame pointer is beneath its stack".into());
            }
            state.set_sp(frame)?;
            let saved = state.pop()?;
            state.registers[usize::from(RBP)] = saved;
            next(state);
        }
        // The stack pointer moves by constants.
        Kind::Binary {
            operation: operation @ (Binary::Add | Binary::Subtract),
            width: WORD,
            destination: Place::Register(RSP),
            source: Source::Immediate(amount),
        } => {
            let amount = if operation == Binary::Add { amount } else { -amount };
            let sp = state.sp.checked_add(amount).ok_or("native stack pointer overflows")?;
            state.set_sp(sp)?;
            state.flags = None;
            next(state);
        }
        // The zeroing idiom does not read its register.
        Kind::Binary {
            operation: Binary::Xor,
            width: 32 | WORD,
            destination: Place::Register(register),
            source: Source::Place(Place::Register(same)),
        } if register == same => {
            state.write(register, word(0))?;
            state.flags = Some(Flags::Logic(Linear::constant(0)));
            next(state);
        }
        Kind::Binary {
            operation: operation @ (Binary::Add | Binary::Subtract | Binary::Compare),
            width: WORD,
            destination,
            source,
        } => {
            let (left, right) = (state.scalar(destination)?, state.source(source)?);
            let subtract = operation != Binary::Add;
            for (path, result, carry) in arithmetic(&state.path, &left, &right, subtract)? {
                let mut state = state.with_path(path);
                state.flags = Some(Flags::Arithmetic {
                    left: left.clone(),
                    right: right.clone(),
                    subtract,
                    result: result.clone(),
                    carry: Some(carry),
                });
                if operation != Binary::Compare {
                    state.assign(destination, Value::Word(result))?;
                }
                active.push((pc + 1, state));
            }
        }
        Kind::Binary {
            operation: Binary::Test,
            width: WORD,
            destination,
            source: Source::Place(source),
        } if destination == source => {
            state.flags = Some(Flags::Logic(state.scalar(destination)?));
            next(state);
        }
        Kind::Unary {
            operation: operation @ (Unary::Negate | Unary::Increment | Unary::Decrement),
            width: WORD,
            operand,
        } => {
            let value = state.scalar(operand)?;
            let (left, right, subtract) = match operation {
                Unary::Negate => (Linear::constant(0), value, true),
                Unary::Increment => (value, Linear::constant(1), false),
                _ => (value, Linear::constant(1), true),
            };
            for (path, result, carry) in arithmetic(&state.path, &left, &right, subtract)? {
                let mut state = state.with_path(path);
                state.flags = Some(Flags::Arithmetic {
                    left: left.clone(),
                    right: right.clone(),
                    subtract,
                    result: result.clone(),
                    // INC and DEC preserve the carry flag.
                    carry: (operation == Unary::Negate).then_some(carry),
                });
                state.assign(operand, Value::Word(result))?;
                active.push((pc + 1, state));
            }
        }
        Kind::Shift {
            operation,
            width: WORD,
            operand: Place::Register(register),
            count: Count::Immediate(count),
        } if (1..WORD).contains(&count) => match (operation, &state.registers[usize::from(register)]) {
            // The fit test of an unsigned word leaves only its flags live.
            (Shift::Right, Value::Word(value)) => {
                state.flags = Some(Flags::Fit(value.clone(), count));
                state.write(register, Value::Undefined)?;
                next(state);
            }
            // A left shift and its matching right shift keep the low bits.
            (Shift::Left, Value::Word(value)) => {
                let value = value.clone();
                state.write(register, Value::ShiftedLeft(value, count))?;
                state.flags = None;
                next(state);
            }
            (Shift::Right, Value::ShiftedLeft(value, shifted)) if *shifted == count => {
                let value = value.clone();
                for (path, low) in integer::low_word_paths(&state.path, &value, WORD - count, fresh)? {
                    let mut state = state.with_path(path);
                    state.write(register, Value::Word(low))?;
                    state.flags = None;
                    active.push((pc + 1, state));
                }
            }
            _ => return Err("unsupported native shift".into()),
        },
        Kind::SignExtendAccumulator => {
            let value = state.read(RAX)?;
            for (relation, high) in [(Relation::Lt, 0), (Relation::Ge, modulus(WORD) - 1)] {
                let sign = value.clone().sub(Linear::constant(modulus(WORD - 1)))?;
                for path in restrict(&state.path, &sign, relation)? {
                    let mut state = state.with_path(path);
                    state.write(RDX, word(high))?;
                    active.push((pc + 1, state));
                }
            }
        }
        Kind::Divide {
            width: WORD,
            operand: Place::Register(RCX),
            signed,
        } => {
            let (low, high, divisor) = (state.read(RAX)?, state.read(RDX)?, state.read(RCX)?);
            if !divisor.terms.is_empty() {
                return Err("native division requires a constant divisor".into());
            }
            let ty = if signed { Ty::Signed(WORD) } else { Ty::Unsigned(WORD) };
            let divisor = if signed {
                i128::from(divisor.constant as u64 as i64)
            } else {
                divisor.constant
            };
            if divisor == 0 {
                return Err("native division reaches a zero divisor".into());
            }
            for (path, dividend) in integer::value_paths(&state.path, &low, ty)? {
                // The high half extends the dividend, and INT64_MIN / -1 faults.
                let extension = if signed {
                    restrict(&path, &dividend, Relation::Lt)?
                        .into_iter()
                        .map(|path| (path, modulus(WORD) - 1))
                        .chain(restrict(&path, &dividend, Relation::Ge)?.into_iter().map(|path| (path, 0)))
                        .collect::<Vec<_>>()
                } else {
                    vec![(path, 0)]
                };
                for (path, expected) in extension {
                    let difference = high.clone().sub(Linear::constant(expected))?;
                    if !restrict(&path, &difference, Relation::Ne)?.is_empty() {
                        return Err("native division has an unextended dividend".into());
                    }
                    if signed && divisor == -1 {
                        let minimum = dividend.clone().add(Linear::constant(modulus(WORD - 1)))?;
                        if !restrict(&path, &minimum, Relation::Eq)?.is_empty() {
                            return Err("native signed division can overflow".into());
                        }
                    }
                    for (path, quotient, remainder) in
                        integer::quotient_paths(&path, &dividend, divisor, fresh, !signed)?
                    {
                        for (path, quotient) in integer::encode_paths(&path, &quotient, ty)? {
                            for (path, remainder) in integer::encode_paths(&path, &remainder, ty)? {
                                let mut state = state.with_path(path);
                                state.write(RAX, Value::Word(quotient.clone()))?;
                                state.write(RDX, Value::Word(remainder))?;
                                state.flags = None;
                                active.push((pc + 1, state));
                            }
                        }
                    }
                }
            }
        }
        _ => {
            return Err(format!(
                "scalar native validation does not admit the instruction at __text+{at:#x}"
            ));
        }
    }
    Ok(())
}
