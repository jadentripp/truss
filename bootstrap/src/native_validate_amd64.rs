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
        Binary, Count, Instruction, Kind, Memory, PRESERVED, Place, RAX, RBP, RCX, RDX, RSP, Shift,
        Source, Unary,
    },
    ir::{Function, Ty},
    linear::Linear,
    macho_amd64::Lowering,
};

const WORD: u8 = 64;

#[derive(Clone)]
pub(super) enum Value {
    Undefined,
    // A canonical unsigned 64-bit word.
    Word(Linear),
    // The low byte holds a Boolean and the rest of the register is stale.
    LowByte(bool),
    // A word shifted left, which only the matching right shift can consume.
    ShiftedLeft(Linear, u8),
    CallerFrame,
    ReturnAddress,
    // The caller's value of a preserved register, which the function may
    // save and must restore.
    Saved(u8),
    // The frame pointer, as an offset from the stack pointer at entry.
    Frame(i64),
    // An address at a constant offset from a borrowed record.
    Borrowed(i64),
    // An address at an affine offset in the root byte region, with the
    // view of the frame that grants access to it.
    Slice { view: usize, offset: Linear },
}

#[derive(Clone)]
pub(super) enum Flags {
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
pub(super) struct Machine {
    pub(super) registers: [Value; 16],
    pub(super) sp: i64,
    pub(super) stack: BTreeMap<i64, Value>,
    pub(super) flags: Option<Flags>,
    pub(super) path: Path,
    pub(super) calls: Vec<CallEvent>,
    pub(super) lowering: Lowering,
}

pub(super) fn word(value: i128) -> Value {
    Value::Word(Linear::constant(value))
}

impl Machine {
    pub(super) fn read(&self, register: u8) -> Check<Linear> {
        match &self.registers[usize::from(register)] {
            Value::Word(value) => Ok(value.clone()),
            _ => Err(format!("native register {register} does not hold a scalar word")),
        }
    }

    pub(super) fn write(&mut self, register: u8, value: Value) -> Check<()> {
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

    pub(super) fn set_sp(&mut self, sp: i64) -> Check<()> {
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

    pub(super) fn push(&mut self, value: Value) -> Check<()> {
        self.set_sp(self.sp - 8)?;
        self.stack.insert(self.sp, value);
        Ok(())
    }

    pub(super) fn pop(&mut self) -> Check<Value> {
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

    pub(super) fn with_path(&self, path: Path) -> Self {
        Self {
            path,
            ..self.clone()
        }
    }
}

// The paths on which a condition code holds, or does not hold.
pub(super) fn condition(state: &Machine, code: u8, truth: bool) -> Check<Vec<Path>> {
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

/// A cell of loop state is a frame slot, by its offset, or a preserved
/// register, by its number above this base.
pub(super) const REGISTER_CELL: i64 = 1 << 32;

impl Machine {
    /// Each frame slot and preserved register with its value.
    pub(super) fn cells(&self) -> impl Iterator<Item = (i64, &Value)> {
        self.stack.iter().map(|(&slot, value)| (slot, value)).chain(
            PRESERVED
                .iter()
                .map(|&register| (REGISTER_CELL + i64::from(register), &self.registers[usize::from(register)]))
                .filter(|(_, value)| !matches!(value, Value::Undefined)),
        )
    }

    pub(super) fn cell(&self, cell: i64) -> Option<&Value> {
        match u8::try_from(cell - REGISTER_CELL) {
            Ok(register) if PRESERVED.contains(&register) => Some(&self.registers[usize::from(register)]),
            _ => self.stack.get(&cell),
        }
    }

    pub(super) fn set_cell(&mut self, cell: i64, value: Value) {
        match u8::try_from(cell - REGISTER_CELL) {
            Ok(register) if PRESERVED.contains(&register) => self.registers[usize::from(register)] = value,
            _ => {
                self.stack.insert(cell, value);
            }
        }
    }

    /// Forget every register that a cutpoint does not keep as loop state.
    /// A preserved register that the frame has saved and no local occupies
    /// yet is also unknown: an iteration may assign it, and a return must
    /// restore it from its frame slot.
    pub(super) fn forget_temporaries(&mut self) {
        for register in 0..16 {
            let saved = matches!(self.registers[usize::from(register)], Value::Saved(_))
                && self.stack.values().any(|value| matches!(value, Value::Saved(slot) if *slot == register));
            if register != RBP && (!PRESERVED.contains(&register) || saved) {
                self.registers[usize::from(register)] = Value::Undefined;
            }
        }
        self.flags = None;
    }
}

// The offset of an argument word from the lowest one.
fn argument_offset(lowering: Lowering, word: usize, words: usize) -> i64 {
    match lowering {
        Lowering::SelfHosted => 16 * (words - 1 - word) as i64,
        Lowering::Bootstrap => 8 * word as i64,
    }
}

impl Machine {
    /// The state at a function's entry, with its argument words above the
    /// return address. The self-hosted lowering leaves the last word nearest
    /// it in operand slots, and the bootstrap's array begins with the first.
    pub(super) fn entry(lowering: Lowering, path: Path, arguments: Vec<Value>) -> Self {
        let mut state = Self {
            registers: [const { Value::Undefined }; 16],
            sp: 0,
            stack: BTreeMap::from([(0, Value::ReturnAddress)]),
            flags: None,
            path,
            calls: Vec::new(),
            lowering,
        };
        state.registers[usize::from(RBP)] = Value::CallerFrame;
        for register in PRESERVED {
            state.registers[usize::from(register)] = Value::Saved(register);
        }
        let words = arguments.len();
        for (index, value) in arguments.into_iter().enumerate() {
            state.stack.insert(8 + argument_offset(lowering, index, words), value);
        }
        state
    }

    /// Whether a return restores the frame and reaches the return address.
    pub(super) fn restores_entry(&self) -> bool {
        self.sp == 0
            && matches!(self.stack.get(&0), Some(Value::ReturnAddress))
            && matches!(self.registers[usize::from(RBP)], Value::CallerFrame)
            && PRESERVED.iter().all(|&register| {
                matches!(self.registers[usize::from(register)], Value::Saved(saved) if saved == register)
            })
    }

    /// The argument word of a call that the frame is about to make.
    pub(super) fn argument(&self, word: usize, words: usize) -> Check<Value> {
        let slot = self.sp + argument_offset(self.lowering, word, words);
        match self.stack.get(&slot) {
            Some(value) if slot < 0 => Ok(value.clone()),
            _ => Err("native call lacks an argument word".into()),
        }
    }

    /// Whether the stack is aligned for a call. The entry stack pointer is
    /// eight bytes past an aligned address.
    pub(super) fn aligned(&self) -> bool {
        (self.sp + 8) % 16 == 0
    }

    /// Discard everything that the private convention does not preserve.
    pub(super) fn finish_call(&mut self) {
        for register in 0..16 {
            if register != RSP && register != RBP && !PRESERVED.contains(&register) {
                self.registers[usize::from(register)] = Value::Undefined;
            }
        }
        self.flags = None;
    }
}

/// What one instruction leaves for the driver of an execution.
pub(super) enum Next {
    States(Vec<(usize, Machine)>),
    Return(Machine),
    Trap(Machine),
    Call(Machine),
}

struct Body<'a> {
    instructions: Vec<(usize, Instruction)>,
    index: BTreeMap<usize, usize>,
    calls: BTreeMap<usize, usize>,
    functions: &'a [Function],
}

/// The instructions of a function with the index of each by its offset.
pub(super) fn decode(
    text: &[u8],
    range: &Range<usize>,
) -> Check<(Vec<(usize, Instruction)>, BTreeMap<usize, usize>)> {
    let instructions = crate::verify_image::amd64::decode_body(text, range)?;
    if instructions.len() > MAX_NATIVE_WORDS {
        return Err("native function exceeds the validation capacity".into());
    }
    let index = instructions
        .iter()
        .enumerate()
        .map(|(index, &(at, _))| (at, index))
        .collect();
    Ok((instructions, index))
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
    lowering: Lowering,
) -> Check<Vec<Execution>> {
    let (instructions, index) = decode(text, range)?;
    let body = Body {
        index,
        calls: calls
            .iter()
            .map(|call| (range.start + call.offset, call.function))
            .collect(),
        instructions,
        functions,
    };
    let input_words = parameters.len();
    let initial = Machine::entry(lowering, path, parameters.into_iter().map(Value::Word).collect());
    let mut active = vec![(0, initial)];
    let mut outcomes = Vec::new();
    let mut budget = Budget(MAX_STEPS);
    while let Some((pc, state)) = active.pop() {
        budget.step()?;
        let &(at, instruction) = body
            .instructions
            .get(pc)
            .ok_or("native execution falls through the function")?;
        match advance(&body.index, pc, at, instruction, state)? {
            Next::States(states) => active.extend(states),
            Next::Return(state) => {
                if !state.restores_entry() {
                    return Err(
                        "native return fails to restore its frame and return address".into(),
                    );
                }
                let value = scalar_bits(result).map(|_| state.read(RAX)).transpose()?;
                outcomes.push(Execution {
                    path: state.path,
                    calls: state.calls,
                    outcome: Outcome::Return(value),
                });
            }
            Next::Trap(state) => outcomes.push(Execution {
                path: state.path,
                calls: state.calls,
                outcome: Outcome::Trap,
            }),
            Next::Call(mut state) => {
                let &id = body
                    .calls
                    .get(&at)
                    .ok_or("native call lacks a checked destination")?;
                let callee = body.functions.get(id).ok_or("unknown native call target")?;
                if !state.aligned()
                    || scalar_bits(callee.result).is_none() && callee.result != Ty::Unit
                {
                    return Err("native call violates the scalar convention".into());
                }
                let arguments = (0..callee.parameters)
                    .map(|word| match state.argument(word, callee.parameters)? {
                        Value::Word(value) => Ok(value),
                        _ => Err(String::from("native call lacks a scalar argument word")),
                    })
                    .collect::<Check<Vec<_>>>()?;
                check_requirements(&state.path, callee, &arguments)?;
                let prefix = state.path.clone();
                let value =
                    call_result(&mut state.path, input_words, state.calls.len(), callee.result)?;
                state.calls.push(CallEvent {
                    function: id,
                    arguments,
                    prefix,
                });
                state.finish_call();
                if let Some(value) = value {
                    state.registers[usize::from(RAX)] = Value::Word(value);
                }
                active.push((pc + 1, state));
            }
        }
        if active.len() + outcomes.len() > MAX_PATHS {
            return Err("native validation path budget exhausted".into());
        }
    }
    Ok(outcomes)
}

/// Execute one instruction that stays within the frame's registers and
/// stack. A call, return, or trap goes back to the driver.
pub(super) fn advance(
    index: &BTreeMap<usize, usize>,
    pc: usize,
    at: usize,
    instruction: Instruction,
    mut state: Machine,
) -> Check<Next> {
    // A fresh quotient is private to this instruction on this path.
    let fresh = 8 + MAX_CALLS + pc;
    let target = |target: usize| {
        index
            .get(&target)
            .copied()
            .ok_or("native branch leaves its function's instructions")
    };
    let mut states = Vec::new();
    match instruction.kind {
        Kind::Return => return Ok(Next::Return(state)),
        Kind::Trap => return Ok(Next::Trap(state)),
        Kind::Call(_) => return Ok(Next::Call(state)),
        Kind::Nop(_) => states.push((pc + 1, state)),
        Kind::Jump(destination) => states.push((target(destination)?, state)),
        Kind::Branch {
            condition: code,
            target: destination,
        } => {
            for truth in [false, true] {
                let to = if truth { target(destination)? } else { pc + 1 };
                for path in condition(&state, code, truth)? {
                    states.push((to, state.with_path(path)));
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
                    states.push((pc + 1, state));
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
            states.push((pc + 1, state));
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
                states.push((pc + 1, state));
            }
        }
        Kind::Move {
            width: 32,
            destination: Place::Register(register),
            source: Source::Immediate(value),
        } => {
            state.write(register, word(i128::from(value as u32)))?;
            states.push((pc + 1, state));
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
                return Ok(Next::States(vec![(pc + 1, state)]));
            }
            let value = state.scalar(source)?;
            for (path, low) in integer::low_word_paths(&state.path, &value, from, fresh)? {
                if !signed {
                    let mut state = state.with_path(path);
                    state.write(destination, Value::Word(low))?;
                    states.push((pc + 1, state));
                    continue;
                }
                for (path, value) in integer::signed_paths(&path, &low, from)? {
                    for (path, extended) in integer::encode_paths(&path, &value, Ty::Signed(WORD))? {
                        let mut state = state.with_path(path);
                        state.write(destination, Value::Word(extended))?;
                        states.push((pc + 1, state));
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
            states.push((pc + 1, state));
        }
        Kind::Pop(Place::Register(register)) => {
            let value = state.pop()?;
            state.write(register, value)?;
            states.push((pc + 1, state));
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
            states.push((pc + 1, state));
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
            states.push((pc + 1, state));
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
            states.push((pc + 1, state));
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
                states.push((pc + 1, state));
            }
        }
        Kind::Binary {
            operation: Binary::Test,
            width: WORD,
            destination,
            source: Source::Place(source),
        } if destination == source => {
            state.flags = Some(Flags::Logic(state.scalar(destination)?));
            states.push((pc + 1, state));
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
                states.push((pc + 1, state));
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
                states.push((pc + 1, state));
            }
            // A left shift and its matching right shift keep the low bits.
            (Shift::Left, Value::Word(value)) => {
                let value = value.clone();
                state.write(register, Value::ShiftedLeft(value, count))?;
                state.flags = None;
                states.push((pc + 1, state));
            }
            (Shift::Right, Value::ShiftedLeft(value, shifted)) if *shifted == count => {
                let value = value.clone();
                for (path, low) in integer::low_word_paths(&state.path, &value, WORD - count, fresh)? {
                    let mut state = state.with_path(path);
                    state.write(register, Value::Word(low))?;
                    state.flags = None;
                    states.push((pc + 1, state));
                }
            }
            _ => return Err("unsupported native shift".into()),
        },
        // A mask of low ones keeps the low bits of a word.
        Kind::Binary {
            operation: Binary::And,
            width: WORD,
            destination: Place::Register(register),
            source,
        } => {
            let mask = state.source(source)?;
            let bits = (mask.constant + 1).trailing_zeros();
            if !mask.terms.is_empty()
                || mask.constant < 1
                || mask.constant + 1 != 1 << bits
                || bits >= u32::from(WORD)
            {
                return Err("native mask is not a constant of low ones".into());
            }
            let value = state.read(register)?;
            for (path, low) in integer::low_word_paths(&state.path, &value, bits as u8, fresh)? {
                let mut state = state.with_path(path);
                state.flags = Some(Flags::Logic(low.clone()));
                state.write(register, Value::Word(low))?;
                states.push((pc + 1, state));
            }
        }
        Kind::Exchange {
            width: WORD,
            left,
            right: Place::Register(right),
        } => {
            if [left, right].iter().any(|&register| register == RSP || register == RBP) {
                return Err("native exchange moves a frame register".into());
            }
            state.registers.swap(usize::from(left), usize::from(right));
            states.push((pc + 1, state));
        }
        Kind::SignExtendAccumulator => {
            let value = state.read(RAX)?;
            for (relation, high) in [(Relation::Lt, 0), (Relation::Ge, modulus(WORD) - 1)] {
                let sign = value.clone().sub(Linear::constant(modulus(WORD - 1)))?;
                for path in restrict(&state.path, &sign, relation)? {
                    let mut state = state.with_path(path);
                    state.write(RDX, word(high))?;
                    states.push((pc + 1, state));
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
                                states.push((pc + 1, state));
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
    Ok(Next::States(states))
}
