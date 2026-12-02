// Copyright Bret Taylor

//! Interpret the exact x86-64 instructions of a self-hosted macOS image
//! while checking the call boundaries of its private convention.
//!
//! Argument words occupy 16-byte operand slots above the return address,
//! with the last word nearest it. At most eight result words return in RAX,
//! RDX, RCX, RSI, RDI, R8, R9, and R10. A wider result returns in operand
//! slots that the caller reserves beneath its arguments and names in R11,
//! with their extent in R10.

use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use crate::{
    macho_amd64::Lowering,
    amd64_decode::{
        Binary, Count, Instruction, Kind, Memory, PRESERVED, Place, RAX, RBP, RCX, RDI, RDX, RSI, RSP, Shift,
        Source, Unary, Vector,
    },
    darwin_amd64::Adapter,
    ir::{ExprKind, Program, Ty},
    native_validate::{Linear, Register, rotate},
};

use super::{
    Argument, Borrow, Call, Check, EMPTY_ALLOCATION, Event, HEAP_OWNER, HostEvent, LinkedCall,
    MAX_STEPS, Outcome, Region, StorageWord,
    machine::{
        Allocation, Events, HEAP_BASE, HEAP_STRIDE, OWNER_PERMISSION, Permission,
        RESULT_ALLOCATION, Stack, contains, overlaps, owner_identity, scalar, scalar_word,
        slice_length,
    },
};

// The stack lowering spends several instructions on each checked operation.
const STEPS: usize = 64 * MAX_STEPS;
const SLOT: i64 = 16;
const STACK_PAGE: i64 = 4096;
const RESULT_REGISTERS: [u8; 8] = [RAX, RDX, RCX, RSI, RDI, 8, 9, 10];
// The bootstrap returns at most this many words in the leading registers. A
// wider result goes through a destination pointer that precedes its argument
// array, and every word of either occupies eight bytes in ascending order.
const BOOTSTRAP_RESULT_WORDS: usize = 5;
// The bootstrap keeps a borrowed literal's bytes in the text. Each is a
// read-only region at its text offset from this base, far beneath the stack.
const LITERAL_BASE: i64 = -(1 << 48);
const LITERAL_ALLOCATION: usize = usize::MAX - 3;
const INDIRECT_DESTINATION: u8 = 11;
const INDIRECT_EXTENT: u8 = 10;

/// The inline arrays of each aggregate, by its type and the tag of the
/// constructor, as the word offset and word extent of each array.
///
/// The typed core lays a value's words out as the self-hosted lowering stores
/// them, first word highest, so an inline array's bytes ascend against its
/// word order. The bootstrap stores the first word lowest, so the words of
/// an inline array are the only ones whose order differs within a value.
#[derive(Default)]
struct InlineArrays {
    spans: BTreeMap<(usize, Option<u64>), BTreeSet<(usize, usize)>>,
    // Each aggregate field of a constructor, which carries its own arrays.
    nested: BTreeMap<(usize, Option<u64>), BTreeSet<(usize, usize)>>,
}

impl InlineArrays {
    fn of(program: &Program) -> Self {
        let mut arrays = Self::default();
        for function in &program.functions {
            crate::verify_image::visit_expressions(&function.body, |expression| {
                let (ExprKind::Pack { tag, fields }, Ty::Aggregate { id, .. }) =
                    (&expression.kind, expression.ty)
                else {
                    return;
                };
                for (offset, field) in fields {
                    match field.ty {
                        Ty::Array { .. } => {
                            if let Some(words) = field.ty.record_field_words() {
                                arrays.spans.entry((id, *tag)).or_default().insert((*offset, words));
                            }
                        }
                        Ty::Aggregate { id: inner, .. } => {
                            arrays.nested.entry((id, *tag)).or_default().insert((*offset, inner));
                        }
                        _ => {}
                    }
                }
            });
        }
        arrays
    }

    fn tagged(&self, id: usize) -> bool {
        self.spans
            .keys()
            .chain(self.nested.keys())
            .any(|&(aggregate, tag)| aggregate == id && tag.is_some())
    }

    // Reverse the words of each inline array of a value in place.
    fn reorder(&self, id: usize, words: &[u64], base: usize, order: &mut [usize], depth: usize) -> Check<()> {
        if depth > 8 {
            return Err("native aggregate nests inline arrays beyond the checker capacity".into());
        }
        let tag = if self.tagged(id) {
            Some(*words.get(base).ok_or("native aggregate lacks its tag word")?)
        } else {
            None
        };
        for &(offset, extent) in self.spans.get(&(id, tag)).into_iter().flatten() {
            order
                .get_mut(base + offset..base + offset + extent)
                .ok_or("native inline array exceeds its aggregate")?
                .reverse();
        }
        for &(offset, inner) in self.nested.get(&(id, tag)).into_iter().flatten() {
            self.reorder(inner, words, base + offset, order, depth + 1)?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Default)]
struct Flags {
    carry: Option<bool>,
    zero: Option<bool>,
    sign: Option<bool>,
    overflow: Option<bool>,
}

impl Flags {
    fn logic(result: u64, width: u8) -> Self {
        Self {
            carry: Some(false),
            zero: Some(result == 0),
            sign: Some(sign(result, width)),
            overflow: Some(false),
        }
    }

    fn holds(&self, condition: u8) -> Check<bool> {
        let flag = |flag: Option<bool>| flag.ok_or("native branch reads an undefined flag");
        let value = match condition >> 1 {
            0 => flag(self.overflow)?,
            1 => flag(self.carry)?,
            2 => flag(self.zero)?,
            3 => flag(self.carry)? || flag(self.zero)?,
            4 => flag(self.sign)?,
            6 => flag(self.sign)? != flag(self.overflow)?,
            7 => flag(self.zero)? || flag(self.sign)? != flag(self.overflow)?,
            _ => return Err("native branch tests the parity flag".into()),
        };
        Ok(value != (condition & 1 == 1))
    }
}

fn mask(width: u8) -> u64 {
    u64::MAX >> (64 - u32::from(width))
}

fn sign(value: u64, width: u8) -> bool {
    value >> (width - 1) & 1 == 1
}

fn signed(value: u64, width: u8) -> i64 {
    let shift = 64 - u32::from(width);
    ((value << shift) as i64) >> shift
}

struct Frame {
    serial: usize,
    // The caller's stack pointer at its call. The return address is beneath.
    base: i64,
    registers: [Register; 16],
    flags: Flags,
    // Whether CLD ran since the frame's last call.
    forward: bool,
    borrows: Vec<Permission>,
    // Each incoming argument word by its address, and their extent.
    incoming: BTreeMap<i64, Register>,
    incoming_range: Range<i64>,
    result: Option<Range<i64>>,
    // XMM0 and XMM1, which only the byte count groups of a leaf use.
    vectors: [Option<[u8; 16]>; 2],
    // The bootstrap packs a byte array local, so its later frame cells need
    // not be aligned. The byte-addressed stack model admits either.
    packed: bool,
}

impl Frame {
    fn new(serial: usize, base: i64, borrows: Vec<Permission>) -> Self {
        let mut registers = [const { Register::Uninitialized }; 16];
        registers[usize::from(RSP)] = Register::Address(-8);
        registers[usize::from(RBP)] = Register::CallerFrame;
        for register in PRESERVED {
            registers[usize::from(register)] = Register::CalleeSaved(register);
        }
        Self {
            serial,
            base,
            registers,
            flags: Flags::default(),
            forward: false,
            borrows,
            incoming: BTreeMap::new(),
            incoming_range: base..base,
            result: None,
            vectors: [None; 2],
            packed: false,
        }
    }

    fn sp(&self) -> Check<i64> {
        match self.registers[usize::from(RSP)] {
            Register::Address(offset) => Ok(offset),
            _ => Err("native stack pointer is not a frame address".into()),
        }
    }

    fn stack_range(&self) -> Check<Range<i64>> {
        Ok(self.base + self.sp()?..self.base)
    }

    fn read(&self, register: u8) -> Check<Register> {
        match &self.registers[usize::from(register)] {
            Register::Uninitialized => Err(format!(
                "native execution reads register {register} before writing it"
            )),
            value => Ok(value.clone()),
        }
    }

    fn number(&self, register: u8) -> Check<u64> {
        scalar_word(self.read(register)?)
    }

    fn narrow(&self, register: u8, width: u8) -> Check<u64> {
        Ok(self.number(register)? & mask(width))
    }

    // An effective address, or the scalar that LEA computes from scalars.
    fn effective(&self, memory: Memory) -> Check<Register> {
        let base = memory.base.map(|base| self.read(base)).transpose()?;
        let index = memory
            .index
            .map(|(index, scale)| Ok::<_, String>((self.read(index)?, i64::from(scale))))
            .transpose()?;
        let number = |value: &Register| match value {
            Register::Scalar(linear) if linear.terms.is_empty() => {
                Some(scalar_word(value.clone()).ok()? as i64)
            }
            _ => None,
        };
        let (pointer, mut offset) = match (base, index) {
            (Some(base), None) => match number(&base) {
                Some(value) => (None, value),
                None => (Some(base), 0),
            },
            (Some(base), Some((index, scale))) => match (number(&base), number(&index)) {
                (Some(base), Some(index)) => (None, base.wrapping_add(index.wrapping_mul(scale))),
                (None, Some(index)) => (Some(base), index.wrapping_mul(scale)),
                (Some(base), None) if scale == 1 => (Some(index), base),
                _ => return Err("native effective address combines two pointers".into()),
            },
            (None, Some((index, scale))) => match number(&index) {
                Some(index) => (None, index.wrapping_mul(scale)),
                None if scale == 1 => (Some(index), 0),
                None => return Err("native effective address scales a pointer".into()),
            },
            (None, None) => return Err("native effective address lacks a register".into()),
        };
        offset = offset.wrapping_add(memory.displacement);
        match pointer {
            Some(pointer) => adjust_pointer(pointer, offset),
            None => Ok(scalar(offset as u64)),
        }
    }

    fn address(
        &self,
        pointer: &Register,
        width: i64,
        write: bool,
        heap: &BTreeMap<usize, Allocation>,
    ) -> Check<i64> {
        let (address, permission) = match *pointer {
            Register::Address(offset) => (self.base.checked_add(offset), None),
            Register::BorrowedPointer {
                address,
                permission,
            } => (Some(address), Some(permission)),
            _ => return Err("native memory access lacks a live pointer".into()),
        };
        let address = address.ok_or("native effective address overflows")?;
        let end = address
            .checked_add(width)
            .ok_or("native access extent overflows")?;
        let range = address..end;
        let allowed = if let Some(permission) = permission {
            if let Some(identity) = owner_identity(permission) {
                heap.get(&identity).is_some_and(|allocation| {
                    allocation.owner == self.serial && contains(&allocation.range, &range)
                })
            } else {
                self.borrows.get(permission).is_some_and(|borrow| {
                    borrow.permits(&range, write)
                        && (address < HEAP_BASE || heap.contains_key(&borrow.allocation))
                })
            }
        } else {
            contains(&self.stack_range()?, &range)
                || !write && width == 8 && self.incoming.contains_key(&address)
        };
        let supported_width = address < HEAP_BASE
            || width == 1
            || heap
                .values()
                .any(|allocation| allocation.typed && contains(&allocation.range, &range));
        let aligned = width > 8
            || address.rem_euclid(width) == 0
            || self.packed && address < HEAP_BASE;
        if !allowed || !aligned || !supported_width {
            return Err("native access exceeds its aligned stack or borrow permissions".into());
        }
        Ok(address)
    }
}

fn adjust_pointer(register: Register, offset: i64) -> Check<Register> {
    match register {
        Register::Address(address) => Ok(Register::Address(
            address
                .checked_add(offset)
                .ok_or("native stack address overflows")?,
        )),
        Register::BorrowedPointer {
            address,
            permission,
        } => Ok(Register::BorrowedPointer {
            address: address
                .checked_add(offset)
                .ok_or("native borrowed address overflows")?,
            permission,
        }),
        _ => Err("native address adjustment lacks a pointer".into()),
    }
}

fn is_pointer(register: &Register) -> bool {
    matches!(
        register,
        Register::Address(_) | Register::BorrowedPointer { .. }
    )
}

#[derive(Clone, Copy)]
enum Target {
    Function(usize),
    Host(&'static Adapter),
    // A call with a literal amount that the lowering replaced with a rotate
    // of the top operand slot.
    Rotate(usize, rotate::Literal),
}

struct Function {
    instructions: Vec<(usize, Instruction)>,
    // The index of each instruction by its offset in the text.
    index: BTreeMap<usize, usize>,
    calls: BTreeMap<usize, Target>,
}

struct Interpreter<'a> {
    text: &'a [u8],
    program: &'a Program,
    functions: BTreeMap<usize, Function>,
    executed: BTreeSet<usize>,
    stack: Stack,
    allocations: BTreeMap<usize, Allocation>,
    heap: BTreeMap<usize, Allocation>,
    budget: usize,
    lowering: Lowering,
    arrays: InlineArrays,
}

pub(super) fn execute(
    text: &[u8],
    program: &Program,
    ranges: &BTreeMap<usize, Range<usize>>,
    calls: &BTreeMap<usize, Vec<LinkedCall>>,
    adapters: &BTreeMap<usize, &'static Adapter>,
    expected: &Call,
    lowering: Lowering,
) -> Check<BTreeSet<usize>> {
    let mut functions = BTreeMap::new();
    for (&id, range) in ranges {
        let sites = calls.get(&id).ok_or("missing checked native call sites")?;
        let name = &program.functions[id].name;
        let instructions = crate::verify_image::amd64::decode_body(text, range)
            .map_err(|error| format!("linked execution of {name}: {error}"))?;
        let index = instructions
            .iter()
            .enumerate()
            .map(|(index, &(at, _))| (at, index))
            .collect();
        let mut targets: BTreeMap<_, _> = sites
            .iter()
            .map(|site| {
                let target = match site.rotate {
                    Some(rotate) => Target::Rotate(site.function, rotate),
                    None => Target::Function(site.function),
                };
                (range.start + site.offset, target)
            })
            .collect();
        targets.extend(
            adapters
                .range(range.clone())
                .map(|(&at, &adapter)| (at, Target::Host(adapter))),
        );
        functions.insert(
            id,
            Function {
                instructions,
                index,
                calls: targets,
            },
        );
    }
    let mut native = Interpreter {
        text,
        program,
        functions,
        executed: BTreeSet::new(),
        stack: Stack::new(),
        allocations: BTreeMap::new(),
        heap: BTreeMap::new(),
        budget: STEPS,
        lowering,
        arrays: match lowering {
            Lowering::SelfHosted => InlineArrays::default(),
            Lowering::Bootstrap => InlineArrays::of(program),
        },
    };
    let root = native.enter(Frame::new(0, 0, vec![]))?;
    native.run_frame(root, expected)?;
    if !native.heap.is_empty() {
        return Err("closed native execution leaves a live mapping".into());
    }
    Ok(native.executed)
}

impl Interpreter<'_> {
    fn enter(&mut self, mut frame: Frame) -> Check<Frame> {
        frame.packed = self.lowering == Lowering::Bootstrap;
        self.stack.write(frame.base - 8, 8, Register::ReturnAddress)?;
        Ok(frame)
    }

    fn step(&mut self) -> Check<()> {
        self.budget = self
            .budget
            .checked_sub(1)
            .ok_or("closed native execution budget exhausted")?;
        Ok(())
    }

    fn run_frame(&mut self, mut frame: Frame, expected: &Call) -> Check<Option<Vec<Register>>> {
        self.executed.insert(expected.function);
        let mut pc = 0;
        let mut events = Events::new(&expected.events);
        let actual = loop {
            self.step()?;
            let function = &self.functions[&expected.function];
            let &(at, instruction) = function
                .instructions
                .get(pc)
                .ok_or("native execution falls through its function")?;
            pc += 1;
            match instruction.kind {
                Kind::Call(_) => match function.calls.get(&at).copied() {
                    Some(Target::Function(id)) => {
                        let call = match events.next_boundary()? {
                            Some(Event::Call(call)) if call.function == id => call,
                            _ => {
                                return Err(
                                    "native call target or order differs from the typed core"
                                        .into(),
                                );
                            }
                        };
                        if !self.call(&mut frame, call)? {
                            break None;
                        }
                    }
                    Some(Target::Host(adapter)) => self.host(&mut frame, adapter, &mut events)?,
                    _ => return Err("native call lacks a checked destination".into()),
                },
                Kind::Shift { operation: Shift::RotateRight, .. }
                    if matches!(function.calls.get(&at), Some(Target::Rotate(..))) =>
                {
                    let Some(&Target::Rotate(id, rotate)) = function.calls.get(&at) else {
                        unreachable!()
                    };
                    let Some(Event::Call(call)) = events.next_boundary()? else {
                        return Err("inline rotate lacks its typed call".into());
                    };
                    if call.function != id {
                        return Err("inline rotate call order differs from the typed core".into());
                    }
                    self.inline_rotate(&mut frame, call, rotate)?;
                }
                Kind::Jump(target) | Kind::Branch { target, .. } => {
                    let taken = match instruction.kind {
                        Kind::Branch { condition, .. } => frame.flags.holds(condition)?,
                        _ => true,
                    };
                    if taken {
                        pc = *function
                            .index
                            .get(&target)
                            .ok_or("native branch leaves its function's instructions")?;
                    }
                }
                Kind::Return => {
                    if frame.sp()? != -8
                        || !matches!(
                            self.stack.read(frame.base - 8, 8)?,
                            Register::ReturnAddress
                        )
                        || !matches!(frame.registers[usize::from(RBP)], Register::CallerFrame)
                        || !PRESERVED.iter().all(|&register| {
                            matches!(frame.registers[usize::from(register)],
                                Register::CalleeSaved(saved) if saved == register)
                        })
                    {
                        return Err(
                            "native return fails to restore its frame and return address".into(),
                        );
                    }
                    let Some(outcome) = &expected.result else {
                        return Err("native return or trap differs from the typed core".into());
                    };
                    let values = match outcome {
                        Outcome::Words(words) => {
                            let result = self.program.functions[expected.function].result;
                            let order = self.word_order(result, words)?;
                            let actual = order
                                .iter()
                                .map(|&word| {
                                    scalar_word(self.result_word(&frame, word, words.len())?)
                                })
                                .collect::<Check<Vec<_>>>()?;
                            if actual != *words {
                                return Err(format!(
                                    "native {} return or trap differs from the typed core",
                                    self.program.functions[expected.function].name,
                                ));
                            }
                            // The caller receives the words in native order.
                            let mut native = vec![Register::Uninitialized; actual.len()];
                            for (value, &at) in actual.into_iter().zip(&order) {
                                native[at] = scalar(value);
                            }
                            native
                        }
                        Outcome::Region(region) => self
                            .region_pair(
                                &frame,
                                self.result_word(&frame, 0, 2)?,
                                scalar_word(self.result_word(&frame, 1, 2)?)?,
                                region,
                            )?
                            .into(),
                        Outcome::Storage(words) => self.storage_words(&frame, words, |word| {
                            self.result_word(&frame, word, words.len())
                        })?,
                    };
                    break Some(values);
                }
                Kind::Trap => break None,
                Kind::Nop(_) => {}
                // The address of a literal, which the next jump passes over.
                Kind::LoadCodeAddress { destination, target }
                    if self.lowering == Lowering::Bootstrap =>
                {
                    let end = match function.instructions.get(pc) {
                        Some(&(jump, Instruction { kind: Kind::Jump(resume), length }))
                            if jump + length == target && resume >= target =>
                        {
                            resume
                        }
                        _ => {
                            return Err(
                                "closed native execution does not admit a callback thunk".into()
                            );
                        }
                    };
                    let address = LITERAL_BASE + target as i64;
                    let bytes = self.text.get(target..end).ok_or("native literal leaves the text")?;
                    for (offset, &byte) in bytes.iter().enumerate() {
                        self.stack.bytes.insert(address + offset as i64, byte);
                    }
                    let permission = frame.borrows.len();
                    frame.borrows.push(Permission {
                        allocation: LITERAL_ALLOCATION,
                        range: address..address + bytes.len() as i64,
                        mutable: false,
                        read: true,
                        write: false,
                    });
                    self.write(&mut frame, destination, Register::BorrowedPointer { address, permission })?;
                }
                _ => self.instruction(&mut frame, instruction, &mut events)?,
            }
        };
        let name = &self.program.functions[expected.function].name;
        if events.next_boundary()?.is_some() {
            return Err(format!(
                "native {name} skips an approved call or typed heap access"
            ));
        }
        if actual.is_some() != expected.result.is_some() {
            return Err(format!(
                "native {name} return or trap differs from the typed core"
            ));
        }
        // A trap can leave the callee's private stack allocated.
        self.stack.discard(frame.base + frame.sp()?, frame.base);
        self.allocations
            .retain(|_, allocation| allocation.owner != frame.serial);
        let returned: BTreeSet<_> = expected
            .result
            .iter()
            .flat_map(Outcome::allocations)
            .collect();
        if self.heap.iter().any(|(&identity, allocation)| {
            allocation.owner == frame.serial && !returned.contains(&identity)
        }) {
            return Err(format!("native {name} leaves an owned heap mapping"));
        }
        Ok(actual)
    }

    // The word is in the top operand slot, which also receives the result.
    fn inline_rotate(
        &mut self,
        frame: &mut Frame,
        expected: &Call,
        rotate: rotate::Literal,
    ) -> Check<()> {
        let [Argument::Words(value), Argument::Words(amount)] = expected.args.as_slice() else {
            return Err("inline rotate lacks two typed argument words".into());
        };
        let slot = frame.base + frame.sp()?;
        if !contains(&frame.stack_range()?, &(slot..slot + 8)) {
            return Err("inline rotate lacks its operand slot".into());
        }
        let actual = scalar_word(self.stack.read(slot, 8)?)?;
        if value.as_slice() != [actual] || amount.as_slice() != [u64::from(rotate.amount)] {
            return Err("inline rotate argument differs from the typed core".into());
        }
        let result = if rotate.width == 32 {
            u64::from((actual as u32).rotate_right(u32::from(rotate.amount)))
        } else {
            actual.rotate_right(u32::from(rotate.amount))
        };
        // A 32-bit rotate keeps the upper half of the slot, which must be zero.
        if (rotate.width == 32 && actual > u64::from(u32::MAX))
            || !expected.events.is_empty()
            || !matches!(&expected.result, Some(Outcome::Words(words)) if words.as_slice() == [result])
        {
            return Err("inline rotate result or effects differ from the typed core".into());
        }
        frame.flags = Flags::default();
        self.stack.write(slot, 8, scalar(result))
    }

    // A result word at a return, in its register or its indirect slot.
    fn result_word(&self, frame: &Frame, word: usize, words: usize) -> Check<Register> {
        match &frame.result {
            Some(result) => self.stack.read(result.start + self.word_offset(word, words), 8),
            None => frame.read(
                *self
                    .result_registers()
                    .get(word)
                    .ok_or("native result exceeds its registers")?,
            ),
        }
    }

    // One instruction of a byte count group. XMM1 holds the marker in every
    // byte and XMM0 the group, whose sixteen reads are typed in order.
    fn vector(&mut self, frame: &mut Frame, vector: Vector, events: &mut Events<'_>) -> Check<()> {
        let defined = |value: Option<[u8; 16]>| value.ok_or("native vector register is undefined");
        match vector {
            Vector::Marker(register) => {
                let mut bytes = [0; 16];
                bytes[..4].copy_from_slice(&(frame.number(register)? as u32).to_le_bytes());
                frame.vectors[1] = Some(bytes);
            }
            Vector::Unpack => {
                let old = defined(frame.vectors[1])?;
                frame.vectors[1] = Some(std::array::from_fn(|at| old[at / 2]));
            }
            Vector::ShuffleLow => {
                let old = defined(frame.vectors[1])?;
                frame.vectors[1] =
                    Some(std::array::from_fn(|at| if at < 8 { old[at % 2] } else { old[at] }));
            }
            Vector::ShuffleAll => {
                let old = defined(frame.vectors[1])?;
                frame.vectors[1] = Some(std::array::from_fn(|at| old[at % 4]));
            }
            Vector::Load { base, index } => {
                let mut bytes = [0; 16];
                for (offset, byte) in bytes.iter_mut().enumerate() {
                    let memory = Memory {
                        base: Some(base),
                        index: Some((index, 1)),
                        displacement: offset as i64,
                    };
                    *byte = scalar_word(self.load(frame, memory, 8, events)?)? as u8;
                }
                frame.vectors[0] = Some(bytes);
            }
            Vector::Compare => {
                let (group, marker) = (defined(frame.vectors[0])?, defined(frame.vectors[1])?);
                frame.vectors[0] =
                    Some(std::array::from_fn(|at| if group[at] == marker[at] { 0xff } else { 0 }));
            }
            Vector::Mask => {
                let group = defined(frame.vectors[0])?;
                let mask = (0..16).fold(0, |mask, at| mask | u64::from(group[at] >> 7) << at);
                self.write(frame, RAX, scalar(mask))?;
            }
            Vector::Count => {
                let count = (frame.number(RAX)? as u32).count_ones();
                frame.flags = Flags::default();
                self.write(frame, RAX, scalar(u64::from(count)))?;
            }
        }
        Ok(())
    }

    // The typed core images a record with its first word highest, as the
    // self-hosted lowering stores it. The bootstrap stores the first lowest,
    // with the words of each inline array ascending.
    fn typed_image(&self, ty: Ty, bytes: Vec<u8>, typed: &[u8]) -> Check<Vec<u8>> {
        if self.lowering != Lowering::Bootstrap || !matches!(ty, Ty::RecordRef { .. }) {
            return Ok(bytes);
        }
        let word = |bytes: &[u8]| u64::from_le_bytes(bytes.try_into().unwrap());
        if bytes.len() % 8 != 0 || typed.len() != bytes.len() {
            return Err("native record image is not word-aligned".into());
        }
        // The typed image holds the last word first.
        let expected: Vec<_> = typed.chunks(8).rev().map(word).collect();
        let native: Vec<_> = bytes.chunks(8).map(word).collect();
        let order = self.word_order(ty, &expected)?;
        Ok(order
            .iter()
            .rev()
            .flat_map(|&at| native[at].to_le_bytes())
            .collect())
    }

    // Where the bootstrap stores each word of a typed value, by its index
    // among the value's words. The self-hosted lowering keeps the typed order.
    fn word_order(&self, ty: Ty, typed: &[u64]) -> Check<Vec<usize>> {
        let mut order: Vec<_> = (0..typed.len()).collect();
        if self.lowering == Lowering::Bootstrap
            && let Ty::Aggregate { id, .. } | Ty::RecordRef { id, .. } = ty
        {
            self.arrays.reorder(id, typed, 0, &mut order, 0)?;
        }
        Ok(order)
    }

    fn result_registers(&self) -> &'static [u8] {
        match self.lowering {
            Lowering::SelfHosted => &RESULT_REGISTERS,
            Lowering::Bootstrap => &RESULT_REGISTERS[..BOOTSTRAP_RESULT_WORDS],
        }
    }

    // The offset of a word of an argument or result array from its start.
    fn word_offset(&self, word: usize, words: usize) -> i64 {
        match self.lowering {
            Lowering::SelfHosted => SLOT * (words - word - 1) as i64,
            Lowering::Bootstrap => 8 * word as i64,
        }
    }

    fn array_extent(&self, words: usize) -> i64 {
        match self.lowering {
            Lowering::SelfHosted => SLOT * words as i64,
            Lowering::Bootstrap => 8 * words as i64,
        }
    }

    // An argument word of the call that the frame is about to make.
    fn call_word(&self, frame: &Frame, word: usize, words: usize, results: i64) -> Check<Register> {
        // The bootstrap's destination pointer precedes its argument array.
        let preceding = match self.lowering {
            Lowering::SelfHosted => results,
            Lowering::Bootstrap => 8 * i64::from(results != 0),
        };
        let at = frame.base + frame.sp()? + preceding + self.word_offset(word, words);
        if !contains(&frame.stack_range()?, &(at..at + 8)) {
            return Err("native stack argument exceeds the caller's live stack".into());
        }
        self.stack.read(at, 8)
    }

    fn call(&mut self, caller: &mut Frame, expected: &Call) -> Check<bool> {
        let callee = &self.program.functions[expected.function];
        if caller.sp()? % 16 != 0 {
            return Err("native call has a misaligned stack".into());
        }
        let words: usize = callee.locals[..callee.parameters]
            .iter()
            .map(|ty| ty.words())
            .sum();
        let result_words = callee.result.words();
        let results = if result_words > self.result_registers().len() {
            self.array_extent(result_words)
        } else {
            0
        };
        let word = |native: &Self, word: usize| {
            if word >= words {
                return Err(String::from(
                    "native call passes fewer words than its typed arguments",
                ));
            }
            native.call_word(caller, word, words, results)
        };
        let mut arguments = Vec::new();
        let mut borrows: Vec<Permission> = Vec::new();
        let storage: BTreeSet<_> = expected
            .args
            .iter()
            .flat_map(|argument| {
                match argument {
                    Argument::Storage(words) => words.as_slice(),
                    _ => &[],
                }
                .iter()
                .filter_map(StorageWord::allocation)
            })
            .collect();
        for (parameter, (argument, &ty)) in expected.args.iter().zip(&callee.locals).enumerate() {
            let first = arguments.len();
            match argument {
                Argument::Words(expected) => {
                    let order = self.word_order(ty, expected)?;
                    let mut native = vec![Register::Uninitialized; expected.len()];
                    for (&expected, &at) in expected.iter().zip(&order) {
                        let actual = scalar_word(word(self, first + at)?)?;
                        if actual != expected {
                            return Err(format!(
                                "native call to {} passes different argument words",
                                callee.name
                            ));
                        }
                        native[at] = scalar(actual);
                    }
                    arguments.extend(native);
                }
                Argument::Borrow(borrow) => {
                    if storage.contains(&borrow.place.allocation) {
                        return Err(
                            "native call both borrows and transfers a typed allocation".into()
                        );
                    }
                    let read = callee.reads.contains(&parameter);
                    let write = callee.proof.writes.contains(&parameter);
                    let length = match ty {
                        Ty::Slice { .. } => Some(scalar_word(word(self, first + 1)?)?),
                        _ => None,
                    };
                    let (pointer, permission) = self
                        .borrow(caller, word(self, first)?, length, ty, borrow, read, write)
                        .map_err(|error| format!("native borrow into {}: {error}", callee.name))?;
                    for existing in &borrows {
                        if (existing.mutable || permission.mutable)
                            && overlaps(&existing.range, &permission.range)
                        {
                            return Err("native call contains overlapping exclusive borrows".into());
                        }
                    }
                    arguments.push(Register::BorrowedPointer {
                        address: pointer,
                        permission: borrows.len(),
                    });
                    arguments.extend(length.map(scalar));
                    borrows.push(permission);
                }
                Argument::Region(region) => {
                    let value = self.region_pair(
                        caller,
                        word(self, first)?,
                        scalar_word(word(self, first + 1)?)?,
                        region,
                    )?;
                    if let Some(place) = &region.place {
                        self.heap
                            .get_mut(&place.allocation)
                            .ok_or("native transfer has no live mapping")?
                            .owner = expected.serial;
                    }
                    arguments.extend(value);
                }
                Argument::Storage(storage) => {
                    let values =
                        self.storage_words(caller, storage, |index| word(self, first + index))?;
                    for identity in storage.iter().filter_map(StorageWord::allocation) {
                        self.heap
                            .get_mut(&identity)
                            .ok_or("native storage transfer has no live mapping")?
                            .owner = expected.serial;
                    }
                    arguments.extend(values);
                }
            }
        }
        if arguments.len() != words {
            return Err(format!(
                "native call to {} passes a different number of argument words",
                callee.name
            ));
        }
        let child = self.enter_call(caller, expected.serial, arguments, borrows.clone(), results)?;
        let indirect = child.result.is_some();
        let result = self.run_frame(child, expected)?;
        for ((borrow, &ty), native) in expected
            .args
            .iter()
            .zip(&callee.locals)
            .filter_map(|(arg, ty)| match arg {
                Argument::Borrow(borrow) => Some((borrow, ty)),
                _ => None,
            })
            .zip(borrows)
        {
            if self.typed_image(ty, self.stack.read_bytes(native.range)?, &borrow.after)?
                != borrow.after
            {
                return Err(format!(
                    "native {} leaves different borrowed memory",
                    callee.name
                ));
            }
        }
        let Some(result) = result else {
            return Ok(false);
        };
        for identity in expected.result.iter().flat_map(Outcome::allocations) {
            self.heap
                .get_mut(&identity)
                .ok_or("native return has no live mapping")?
                .owner = caller.serial;
        }
        finish_call(caller);
        if !indirect {
            for (&register, value) in self.result_registers().iter().zip(result) {
                caller.registers[usize::from(register)] = value;
            }
        }
        Ok(true)
    }

    fn enter_call(
        &mut self,
        caller: &Frame,
        serial: usize,
        arguments: Vec<Register>,
        borrows: Vec<Permission>,
        results: i64,
    ) -> Check<Frame> {
        let base = caller.base + caller.sp()?;
        let mut child = Frame::new(serial, base, borrows);
        // The callee reads its argument words with its own permissions.
        let extent = self.array_extent(arguments.len());
        let first = match self.lowering {
            Lowering::SelfHosted => base + results,
            Lowering::Bootstrap => base + 8 * i64::from(results != 0),
        };
        child.incoming_range = first..first + extent;
        let words = arguments.len();
        for (word, value) in arguments.into_iter().enumerate() {
            child
                .incoming
                .insert(first + self.word_offset(word, words), value);
        }
        if self.overlaps_live_allocation(&child.incoming_range) {
            return Err("native incoming argument words overlap live borrowed storage".into());
        }
        if results != 0 {
            let result = match self.lowering {
                Lowering::SelfHosted => {
                    if !matches!(caller.read(INDIRECT_DESTINATION)?, Register::Address(at) if at == caller.sp()?)
                        || caller.number(INDIRECT_EXTENT)? != results as u64
                    {
                        return Err(
                            "native indirect result lacks its caller stack destination".into()
                        );
                    }
                    base..base + results
                }
                Lowering::Bootstrap => {
                    // The destination is caller stack above the call's words,
                    // or the caller's own destination when it forwards one.
                    let start = match self.stack.read(base, 8)? {
                        Register::Address(at) => caller.base + at,
                        Register::BorrowedPointer { address, permission }
                            if caller.borrows.get(permission).is_some_and(|granted| {
                                granted.allocation == RESULT_ALLOCATION
                                    && granted.range == (address..address + results)
                            }) =>
                        {
                            address
                        }
                        _ => {
                            return Err(
                                "native indirect result lacks its caller stack destination".into()
                            );
                        }
                    };
                    let result = start..start + results;
                    if overlaps(&result, &(base..child.incoming_range.end)) {
                        return Err("native indirect result overlaps its call's words".into());
                    }
                    result
                }
            };
            let forwarded = caller.result.as_ref() == Some(&result);
            if !forwarded
                && (!contains(&caller.stack_range()?, &result)
                    || self.overlaps_live_allocation(&result))
            {
                return Err("native indirect result overlaps live storage".into());
            }
            self.stack.discard(result.start, result.end);
            let pointer = Register::BorrowedPointer {
                address: result.start,
                permission: child.borrows.len(),
            };
            match self.lowering {
                Lowering::SelfHosted => {
                    child.registers[usize::from(INDIRECT_DESTINATION)] = pointer;
                    child.registers[usize::from(INDIRECT_EXTENT)] = scalar(results as u64);
                }
                Lowering::Bootstrap => {
                    child.incoming.insert(base, pointer);
                    child.incoming_range.start = base;
                }
            }
            child.borrows.push(Permission {
                allocation: RESULT_ALLOCATION,
                range: result.clone(),
                mutable: true,
                read: false,
                write: true,
            });
            child.result = Some(result);
        }
        self.enter(child)
    }

    fn overlaps_live_allocation(&self, range: &Range<i64>) -> bool {
        self.allocations
            .values()
            .any(|allocation| overlaps(range, &allocation.range))
    }

    fn storage_words(
        &self,
        frame: &Frame,
        words: &[StorageWord],
        read: impl Fn(usize) -> Check<Register>,
    ) -> Check<Vec<Register>> {
        let mut seen = BTreeSet::new();
        let mut result = Vec::with_capacity(words.len());
        for (index, word) in words.iter().enumerate() {
            let value = read(index)?;
            match word {
                StorageWord::Scalar(expected) => {
                    if scalar_word(value)? != *expected {
                        return Err("native storage value has different scalar words".into());
                    }
                    result.push(scalar(*expected));
                }
                StorageWord::Pointer(region) => {
                    if let Some(place) = &region.place {
                        let allocation = self
                            .heap
                            .get(&place.allocation)
                            .ok_or("native storage descriptor has no live mapping")?;
                        if !allocation.typed
                            || !seen.insert(place.allocation)
                            || allocation.range.end - allocation.range.start != place.width as i64
                        {
                            return Err(
                                "native storage descriptor repeats or changes a typed mapping"
                                    .into(),
                            );
                        }
                    }
                    let [pointer, _] =
                        self.region_pair(frame, value, region.bytes.len() as u64, region)?;
                    result.push(pointer);
                }
            }
        }
        Ok(result)
    }

    fn region_pair(
        &self,
        frame: &Frame,
        pointer: Register,
        size: u64,
        region: &Region,
    ) -> Check<[Register; 2]> {
        let Some(place) = &region.place else {
            if matches!(&pointer, Register::Scalar(value) if *value == Linear::constant(0))
                && size == 0
            {
                return Ok([pointer, scalar(size)]);
            }
            return Err("native empty byte region has a nonempty descriptor".into());
        };
        let allocation = self
            .heap
            .get(&place.allocation)
            .ok_or("native byte region is not live")?;
        if !matches!(pointer, Register::BorrowedPointer { address, permission }
            if owner_identity(permission) == Some(place.allocation) && address == allocation.range.start)
            || allocation.owner != frame.serial
            || size != place.width as u64
            || self.stack.read_bytes(allocation.range.clone())? != region.bytes
        {
            return Err(
                "native byte region identity, extent, or contents differ from the typed core"
                    .into(),
            );
        }
        Ok([pointer, scalar(size)])
    }

    // The audited mapping adapters receive SysV arguments. `memory_map` maps
    // an extent in RDI to a base in RAX and that extent in RDX, or zero in
    // both for an empty, oversized, or declined request. `memory_unmap`
    // releases a base in RDI with a nonzero extent in RSI. Only a request
    // that reaches the OS is a host event of the typed core. The bootstrap
    // reaches `runtime_map` and `runtime_unmap`, which take the same
    // arguments, align the stack themselves, and preserve every register
    // except RAX, RCX, R11, and the extent that a mapping returns in RDX.
    fn host(
        &mut self,
        frame: &mut Frame,
        adapter: &'static Adapter,
        events: &mut Events<'_>,
    ) -> Check<()> {
        let runtime = matches!(adapter.name, "runtime_map" | "runtime_unmap");
        if !runtime && frame.sp()? % 16 != 0 {
            return Err("native heap call has a misaligned stack".into());
        }
        let mut event = |required: bool| -> Check<Option<&HostEvent>> {
            if !required {
                return Ok(None);
            }
            match events.next_boundary()? {
                Some(Event::Host(host)) => Ok(Some(host)),
                _ => Err("native host call order differs from the typed core".into()),
            }
        };
        let results = match adapter.name {
            "memory_map" | "runtime_map" => {
                let size = frame.number(RDI)?;
                match event(size != 0 && size <= i64::MAX as u64)? {
                    None => vec![scalar(0), scalar(0)],
                    Some(HostEvent::Map {
                        size: expected,
                        result,
                        typed,
                    }) => {
                        if size != *expected {
                            return Err(
                                "native mapping ABI argument differs from the typed core".into()
                            );
                        }
                        if let Some(place) = &result.place {
                            let identity = place.allocation;
                            let address = HEAP_BASE + HEAP_STRIDE * identity as i64;
                            let range = address..address + size as i64;
                            if self.heap.contains_key(&identity) {
                                return Err(
                                    "native mapping reuses a live allocation identity".into()
                                );
                            }
                            for at in range.clone() {
                                self.stack.bytes.insert(at, 0);
                            }
                            self.heap.insert(
                                identity,
                                Allocation {
                                    owner: frame.serial,
                                    range,
                                    typed: *typed,
                                },
                            );
                            vec![
                                Register::BorrowedPointer {
                                    address,
                                    permission: OWNER_PERMISSION + identity,
                                },
                                scalar(size),
                            ]
                        } else {
                            vec![scalar(0), scalar(0)]
                        }
                    }
                    Some(_) => {
                        return Err(
                            "native heap adapter differs from the typed core host event".into()
                        );
                    }
                }
            }
            "memory_unmap" | "runtime_unmap" => {
                let size = frame.number(RSI)?;
                match event(size != 0)? {
                    None => {}
                    Some(HostEvent::Unmap(region)) => {
                        self.region_pair(frame, frame.read(RDI)?, size, region)?;
                        let identity = region
                            .place
                            .as_ref()
                            .ok_or("native released an empty region")?
                            .allocation;
                        let allocation = self
                            .heap
                            .remove(&identity)
                            .ok_or("native released a dead region")?;
                        self.stack
                            .discard(allocation.range.start, allocation.range.end);
                    }
                    Some(_) => {
                        return Err(
                            "native heap adapter differs from the typed core host event".into()
                        );
                    }
                }
                if runtime { vec![scalar(0)] } else { vec![] }
            }
            _ => return Err("closed heap verification admits the mapping adapters".into()),
        };
        if runtime {
            for register in [RAX, RCX, 11] {
                frame.registers[usize::from(register)] = Register::Uninitialized;
            }
            frame.flags = Flags::default();
            frame.forward = false;
        } else {
            finish_call(frame);
        }
        for (&register, value) in self.result_registers().iter().zip(results) {
            frame.registers[usize::from(register)] = value;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn borrow(
        &mut self,
        caller: &Frame,
        pointer: Register,
        length: Option<u64>,
        ty: Ty,
        borrow: &Borrow,
        read: bool,
        write: bool,
    ) -> Check<(i64, Permission)> {
        let (pointer, parent_permission, owned) = match pointer {
            Register::Address(offset) => (
                caller
                    .base
                    .checked_add(offset)
                    .ok_or("native borrow pointer overflows")?,
                None,
                None,
            ),
            Register::BorrowedPointer {
                address,
                permission,
            } => match owner_identity(permission) {
                Some(identity) => (address, None, Some(identity)),
                None => (address, Some(permission), None),
            },
            Register::Scalar(value)
                if borrow.place.allocation == EMPTY_ALLOCATION && value == Linear::constant(0) =>
            {
                (0, None, None)
            }
            _ => return Err("native borrow argument is not a pointer".into()),
        };
        let width = borrow.place.width as i64;
        let start = match ty {
            Ty::Slice { element, .. } => {
                if length != Some(slice_length(element, borrow.place.width)?) {
                    return Err("native slice length differs from the source view".into());
                }
                pointer
            }
            Ty::RecordRef { words, .. } => {
                // Only the self-hosted lowering aligns every stack record.
                let aligned = pointer.rem_euclid(8) == 0
                    || self.lowering == Lowering::Bootstrap && pointer < HEAP_BASE;
                if width != i64::from(words) * 8 || width < 8 || !aligned {
                    return Err("native record pointer differs from its aligned C1 layout".into());
                }
                // A self-hosted record reference names its first word, which
                // is its highest. The bootstrap's names its lowest.
                match self.lowering {
                    Lowering::SelfHosted => pointer
                        .checked_sub(width - 8)
                        .ok_or("native record extent overflows")?,
                    Lowering::Bootstrap => pointer,
                }
            }
            _ => return Err("native borrow layout is outside the checked C1 ABI".into()),
        };
        let end = start
            .checked_add(width)
            .ok_or("native borrow extent overflows")?;
        let range = start..end;
        let stack_range = caller.stack_range()?;
        // A literal in the text is its caller's own read-only source storage.
        let literal = parent_permission
            .and_then(|parent| caller.borrows.get(parent))
            .filter(|parent| parent.allocation == LITERAL_ALLOCATION)
            .map(|parent| parent.range.clone());
        if let Some(parent_permission) = parent_permission {
            let allowed = caller.borrows.get(parent_permission).is_some_and(|parent| {
                (parent.allocation == borrow.place.allocation
                    || literal.is_some() && borrow.place.owner == caller.serial)
                    && contains(&parent.range, &range)
                    && (!borrow.place.mutable || parent.mutable)
                    && (!read || parent.read)
                    && (!write || parent.write)
            });
            if !allowed {
                return Err("native reborrow exceeds its parent permission".into());
            }
        } else if borrow.place.owner != HEAP_OWNER
            && (borrow.place.owner != caller.serial || !contains(&stack_range, &range))
        {
            return Err("native borrow does not refer to its caller's live storage".into());
        }
        let origin = start
            .checked_sub(borrow.place.start as i64)
            .ok_or("native allocation origin overflows")?;
        let extent = origin
            .checked_add(borrow.place.allocation_width as i64)
            .ok_or("native allocation extent overflows")?;
        let storage = origin..extent;
        if borrow.place.allocation == EMPTY_ALLOCATION {
            if storage != (0..0) {
                return Err("native empty region borrow has a nonempty descriptor".into());
            }
        } else if borrow.place.owner == HEAP_OWNER {
            let allocation = self
                .heap
                .get(&borrow.place.allocation)
                .ok_or("native borrowed mapping is not live")?;
            if allocation.range != storage
                || (parent_permission.is_none()
                    && (allocation.owner != caller.serial
                        || owned != Some(borrow.place.allocation)))
            {
                return Err("native borrow changed the identity of its mapped allocation".into());
            }
        } else if let Some(allocation) = self.allocations.get(&borrow.place.allocation) {
            if allocation.owner != borrow.place.owner || allocation.range != storage {
                return Err("native borrow changed the identity of its source allocation".into());
            }
        } else {
            let within = match &literal {
                Some(literal) => contains(literal, &storage),
                None => parent_permission.is_none() && contains(&stack_range, &storage),
            };
            if !within
                || self
                    .allocations
                    .values()
                    .any(|live| overlaps(&live.range, &storage))
            {
                return Err("native borrow aliases a different live source allocation".into());
            }
            self.allocations.insert(
                borrow.place.allocation,
                Allocation {
                    owner: borrow.place.owner,
                    range: storage,
                    typed: false,
                },
            );
        }
        if self.typed_image(ty, self.stack.read_bytes(range.clone())?, &borrow.before)?
            != borrow.before
        {
            return Err("native borrowed bytes differ from the typed core at call entry".into());
        }
        if write && !borrow.place.mutable {
            return Err("native call declares a write through an immutable borrow".into());
        }
        Ok((
            pointer,
            Permission {
                allocation: borrow.place.allocation,
                range,
                mutable: borrow.place.mutable,
                read,
                write,
            },
        ))
    }

    fn set_sp(&mut self, frame: &mut Frame, new: i64) -> Check<()> {
        let old = frame.sp()?;
        if new > 0 {
            return Err("native stack pointer leaves its frame".into());
        }
        // The lowering probes each page of a large frame as it reserves it.
        if old - new > STACK_PAGE {
            return Err("native stack growth skips a guard page".into());
        }
        if old != new {
            self.stack
                .discard(frame.base + old.min(new), frame.base + old.max(new));
        }
        frame.registers[usize::from(RSP)] = Register::Address(new);
        Ok(())
    }

    // Write a whole register. A narrower write goes through `write_scalar`.
    fn write(&mut self, frame: &mut Frame, register: u8, value: Register) -> Check<()> {
        if register == RSP {
            let Register::Address(offset) = value else {
                return Err("native stack pointer receives a value outside its frame".into());
            };
            return self.set_sp(frame, offset);
        }
        frame.registers[usize::from(register)] = value;
        Ok(())
    }

    fn write_scalar(
        &mut self,
        frame: &mut Frame,
        register: u8,
        width: u8,
        value: u64,
    ) -> Check<()> {
        let value = match width {
            // A 32-bit write clears the upper half.
            32 | 64 => value & mask(width),
            _ => frame.number(register)? & !mask(width) | value & mask(width),
        };
        self.write(frame, register, scalar(value))
    }

    fn record_typed_access(
        &self,
        at: i64,
        width: i64,
        write: bool,
        events: &mut Events<'_>,
    ) -> Check<()> {
        let span = at..at + width;
        if let Some((&identity, allocation)) = self
            .heap
            .iter()
            .find(|(_, allocation)| allocation.typed && contains(&allocation.range, &span))
        {
            events.access(
                identity,
                (at - allocation.range.start) as usize,
                &self.stack.read_bytes(span)?,
                write,
            )?;
        }
        Ok(())
    }

    fn load(
        &mut self,
        frame: &Frame,
        memory: Memory,
        width: u8,
        events: &mut Events<'_>,
    ) -> Check<Register> {
        let pointer = frame.effective(memory)?;
        let bytes = i64::from(width / 8);
        let at = frame.address(&pointer, bytes, false, &self.heap)?;
        self.record_typed_access(at, bytes, false, events)?;
        if let Some(value) = frame.incoming.get(&at) {
            return Ok(value.clone());
        }
        let value = self.stack.read(at, bytes)?;
        // A frame address is relative to the frame that formed it.
        if matches!(value, Register::Address(_)) && !contains(&frame.stack_range()?, &(at..at + 8))
        {
            return Err("native load obtains another frame's stack address".into());
        }
        Ok(value)
    }

    fn store(
        &mut self,
        frame: &Frame,
        memory: Memory,
        width: u8,
        value: Register,
        events: &mut Events<'_>,
    ) -> Check<()> {
        let pointer = frame.effective(memory)?;
        let bytes = i64::from(width / 8);
        let at = frame.address(&pointer, bytes, true, &self.heap)?;
        if matches!(value, Register::Address(_)) && !contains(&frame.stack_range()?, &(at..at + 8))
        {
            return Err("native store leaks a frame address outside its frame".into());
        }
        self.stack.write(at, bytes, value)?;
        self.record_typed_access(at, bytes, true, events)
    }

    fn read_place(
        &mut self,
        frame: &Frame,
        place: Place,
        width: u8,
        events: &mut Events<'_>,
    ) -> Check<Register> {
        match place {
            Place::Register(register) if width == 64 => frame.read(register),
            Place::Register(register) => Ok(scalar(frame.narrow(register, width)?)),
            Place::Memory(memory) => self.load(frame, memory, width, events),
        }
    }

    fn read_number(
        &mut self,
        frame: &Frame,
        place: Place,
        width: u8,
        events: &mut Events<'_>,
    ) -> Check<u64> {
        Ok(scalar_word(self.read_place(frame, place, width, events)?)? & mask(width))
    }

    fn read_source(
        &mut self,
        frame: &Frame,
        source: Source,
        width: u8,
        events: &mut Events<'_>,
    ) -> Check<Register> {
        match source {
            Source::Place(place) => self.read_place(frame, place, width, events),
            Source::Immediate(value) => Ok(scalar(value as u64 & mask(width))),
        }
    }

    fn write_place(
        &mut self,
        frame: &mut Frame,
        place: Place,
        width: u8,
        value: Register,
        events: &mut Events<'_>,
    ) -> Check<()> {
        match place {
            Place::Register(register) if width == 64 => self.write(frame, register, value),
            Place::Register(register) => {
                let value = scalar_word(value)?;
                self.write_scalar(frame, register, width, value)
            }
            Place::Memory(memory) => self.store(frame, memory, width, value, events),
        }
    }

    fn push(&mut self, frame: &mut Frame, value: Register) -> Check<()> {
        let sp = frame.sp()? - 8;
        self.set_sp(frame, sp)?;
        self.stack.write(frame.base + sp, 8, value)
    }

    fn pop(&mut self, frame: &mut Frame) -> Check<Register> {
        let sp = frame.sp()?;
        if sp > -8 {
            return Err("native pop leaves its frame".into());
        }
        let value = self.stack.read(frame.base + sp, 8)?;
        self.set_sp(frame, sp + 8)?;
        Ok(value)
    }

    fn instruction(
        &mut self,
        frame: &mut Frame,
        instruction: Instruction,
        events: &mut Events<'_>,
    ) -> Check<()> {
        match instruction.kind {
            Kind::Move {
                width,
                destination,
                source,
            } => {
                let value = self.read_source(frame, source, width, events)?;
                self.write_place(frame, destination, width, value, events)
            }
            Kind::Extend {
                width,
                from,
                signed: extend,
                destination,
                source,
            } => {
                let value = self.read_number(frame, source, from, events)?;
                let value = if extend {
                    signed(value, from) as u64
                } else {
                    value
                };
                self.write_scalar(frame, destination, width, value & mask(width))
            }
            Kind::LoadAddress {
                destination,
                address,
            } => {
                let value = frame.effective(address)?;
                self.write(frame, destination, value)
            }
            Kind::Binary {
                operation,
                width,
                destination,
                source,
            } => self.binary(frame, operation, width, destination, source, events),
            Kind::Unary {
                operation,
                width,
                operand,
            } => {
                let value = self.read_number(frame, operand, width, events)?;
                let result = match operation {
                    Unary::Not => !value,
                    Unary::Negate => value.wrapping_neg(),
                    Unary::Increment => value.wrapping_add(1),
                    Unary::Decrement => value.wrapping_sub(1),
                } & mask(width);
                let carry = frame.flags.carry;
                let top = 1 << (width - 1);
                match operation {
                    Unary::Not => {}
                    Unary::Negate => {
                        frame.flags = Flags {
                            carry: Some(value != 0),
                            overflow: Some(value == top),
                            ..Flags::logic(result, width)
                        }
                    }
                    Unary::Increment => {
                        frame.flags = Flags {
                            carry,
                            overflow: Some(result == top),
                            ..Flags::logic(result, width)
                        }
                    }
                    Unary::Decrement => {
                        frame.flags = Flags {
                            carry,
                            overflow: Some(value == top),
                            ..Flags::logic(result, width)
                        }
                    }
                }
                self.write_place(frame, operand, width, scalar(result), events)
            }
            Kind::Multiply { width, operand } => {
                let right = self.read_number(frame, operand, width, events)?;
                let product = u128::from(frame.narrow(RAX, width)?) * u128::from(right);
                let (low, high) = (
                    product as u64 & mask(width),
                    (product >> width) as u64 & mask(width),
                );
                if !matches!(width, 32 | 64) {
                    return Err("native multiplication has an unsupported width".into());
                }
                self.write_scalar(frame, RAX, width, low)?;
                self.write_scalar(frame, RDX, width, high)?;
                frame.flags = Flags {
                    carry: Some(high != 0),
                    overflow: Some(high != 0),
                    zero: None,
                    sign: None,
                };
                Ok(())
            }
            Kind::SignedMultiply {
                width,
                destination,
                source,
                immediate,
            } => {
                let left = self.read_number(frame, source, width, events)?;
                let right = match immediate {
                    Some(immediate) => immediate as u64 & mask(width),
                    None => frame.narrow(destination, width)?,
                };
                let product = i128::from(signed(left, width)) * i128::from(signed(right, width));
                let result = product as u64 & mask(width);
                let overflow = i128::from(signed(result, width)) != product;
                frame.flags = Flags {
                    carry: Some(overflow),
                    overflow: Some(overflow),
                    zero: None,
                    sign: None,
                };
                self.write_scalar(frame, destination, width, result)
            }
            Kind::Divide {
                width,
                operand,
                signed: signed_division,
            } => {
                if !matches!(width, 32 | 64) {
                    return Err("native division has an unsupported width".into());
                }
                let divisor = self.read_number(frame, operand, width, events)?;
                let (low, high) = (frame.narrow(RAX, width)?, frame.narrow(RDX, width)?);
                let fault = || String::from("native division faults");
                let (quotient, remainder) = if signed_division {
                    let dividend =
                        (i128::from(signed(high, width)) << width) | i128::from(low);
                    let divisor = i128::from(signed(divisor, width));
                    if divisor == 0 {
                        return Err(fault());
                    }
                    let quotient = dividend / divisor;
                    if quotient != i128::from(signed(quotient as u64 & mask(width), width)) {
                        return Err(fault());
                    }
                    (quotient as u64, (dividend % divisor) as u64)
                } else {
                    let dividend = (u128::from(high) << width) | u128::from(low);
                    if divisor == 0 || dividend / u128::from(divisor) > u128::from(mask(width)) {
                        return Err(fault());
                    }
                    (
                        (dividend / u128::from(divisor)) as u64,
                        (dividend % u128::from(divisor)) as u64,
                    )
                };
                frame.flags = Flags::default();
                self.write_scalar(frame, RAX, width, quotient)?;
                self.write_scalar(frame, RDX, width, remainder)
            }
            Kind::SignExtendAccumulator => {
                let value = if sign(frame.number(RAX)?, 64) {
                    u64::MAX
                } else {
                    0
                };
                self.write(frame, RDX, scalar(value))
            }
            Kind::Shift {
                operation,
                width,
                operand,
                count,
            } => {
                let count = match count {
                    Count::Immediate(count) => count,
                    Count::Cl => frame.narrow(RCX, 8)? as u8,
                } & if width == 64 { 63 } else { 31 };
                let value = self.read_number(frame, operand, width, events)?;
                if count == 0 {
                    return self.write_place(frame, operand, width, scalar(value), events);
                }
                if count >= width {
                    return Err("native shift exceeds its operand width".into());
                }
                let (result, carry) = match operation {
                    Shift::Left => (value << count, value >> (width - count) & 1 == 1),
                    Shift::Right => (value >> count, value >> (count - 1) & 1 == 1),
                    Shift::ArithmeticRight => (
                        (signed(value, width) >> count) as u64,
                        value >> (count - 1) & 1 == 1,
                    ),
                    Shift::RotateRight => {
                        let result = value >> count | value << (width - count);
                        (result, sign(result & mask(width), width))
                    }
                };
                let result = result & mask(width);
                let overflow = (count == 1).then(|| match operation {
                    Shift::Left => sign(result, width) != carry,
                    Shift::Right => sign(value, width),
                    Shift::ArithmeticRight => false,
                    Shift::RotateRight => carry != (result >> (width - 2) & 1 == 1),
                });
                // A rotate changes only the carry and overflow flags.
                frame.flags = if operation == Shift::RotateRight {
                    Flags { carry: Some(carry), overflow, ..Flags::default() }
                } else {
                    Flags {
                        carry: Some(carry),
                        overflow,
                        ..Flags::logic(result, width)
                    }
                };
                self.write_place(frame, operand, width, scalar(result), events)
            }
            Kind::Exchange { width, left, right } => {
                let first = self.read_place(frame, Place::Register(left), width, events)?;
                let second = self.read_place(frame, right, width, events)?;
                self.write_place(frame, right, width, first, events)?;
                self.write_place(frame, Place::Register(left), width, second, events)
            }
            Kind::Push(source) => {
                let value = self.read_source(frame, source, 64, events)?;
                self.push(frame, value)
            }
            Kind::Pop(place) => {
                let value = self.pop(frame)?;
                self.write_place(frame, place, 64, value, events)
            }
            Kind::Set {
                condition,
                destination,
            } => {
                let value = u64::from(frame.flags.holds(condition)?);
                self.write_place(frame, destination, 8, scalar(value), events)
            }
            Kind::Leave => {
                let Register::Address(base) = frame.read(RBP)? else {
                    return Err("native frame pointer is not a frame address".into());
                };
                if base < frame.sp()? {
                    return Err("native frame pointer is beneath its stack".into());
                }
                self.set_sp(frame, base)?;
                let saved = self.pop(frame)?;
                self.write(frame, RBP, saved)
            }
            Kind::ClearDirection => {
                frame.forward = true;
                Ok(())
            }
            Kind::Vector(vector) => self.vector(frame, vector, events),
            Kind::RepeatStore { width } => {
                if !frame.forward {
                    return Err("native string operation lacks a cleared direction flag".into());
                }
                let value = scalar(frame.narrow(RAX, width)?);
                for _ in 0..frame.number(RCX)? {
                    self.step()?;
                    self.store(frame, through(RDI), width, value.clone(), events)?;
                    let next = adjust_pointer(frame.read(RDI)?, i64::from(width / 8))?;
                    self.write(frame, RDI, next)?;
                }
                self.write(frame, RCX, scalar(0))
            }
            Kind::RepeatMove { width } => {
                if !frame.forward {
                    return Err("native string operation lacks a cleared direction flag".into());
                }
                let bytes = i64::from(width / 8);
                let mut remaining = frame.number(RCX)?;
                while remaining != 0 {
                    // The typed core reads one lane of a typed element and
                    // then writes it. The two extents are disjoint, so the
                    // elementwise copy of a lane is that read and write.
                    let lane = events
                        .access_bytes()
                        .map_or(1, |lane| (lane as u64 / bytes as u64).max(1))
                        .min(remaining);
                    let extent = lane as i64 * bytes;
                    let (source, destination) = (frame.read(RSI)?, frame.read(RDI)?);
                    let from = frame.address(&source, bytes, false, &self.heap)?;
                    let to = frame.address(&destination, bytes, true, &self.heap)?;
                    if lane != 1 && overlaps(&(from..from + extent), &(to..to + extent)) {
                        return Err("native copy overlaps within a typed element".into());
                    }
                    let mut values = Vec::new();
                    for index in 0..lane as i64 {
                        self.step()?;
                        let element = Memory {
                            displacement: index * bytes,
                            ..through(RSI)
                        };
                        values.push(self.load(frame, element, width, events)?);
                    }
                    for (index, value) in values.into_iter().enumerate() {
                        let element = Memory {
                            displacement: index as i64 * bytes,
                            ..through(RDI)
                        };
                        self.store(frame, element, width, value, events)?;
                    }
                    self.write(frame, RSI, adjust_pointer(source, extent)?)?;
                    self.write(frame, RDI, adjust_pointer(destination, extent)?)?;
                    remaining -= lane;
                }
                self.write(frame, RCX, scalar(0))
            }
            Kind::LoadCodeAddress { .. } | Kind::CallRegister(_) | Kind::CallMemory(_) => {
                Err("closed native execution does not admit a callback thunk".into())
            }
            Kind::Call(_)
            | Kind::Jump(_)
            | Kind::Branch { .. }
            | Kind::Return
            | Kind::Trap
            | Kind::Nop(_) => Err("native control transfer reached the data path".into()),
        }
    }

    fn binary(
        &mut self,
        frame: &mut Frame,
        operation: Binary,
        width: u8,
        destination: Place,
        source: Source,
        events: &mut Events<'_>,
    ) -> Check<()> {
        // The zeroing idiom does not read its register.
        if operation == Binary::Xor && source == Source::Place(destination) {
            if let Place::Register(register) = destination {
                frame.flags = Flags::logic(0, width);
                return self.write_scalar(frame, register, width, 0);
            }
        }
        let left = self.read_place(frame, destination, width, events)?;
        let right = self.read_source(frame, source, width, events)?;
        if is_pointer(&left) || is_pointer(&right) {
            // A live pointer is nonzero and below the sign bit.
            let zero = matches!(&right, Register::Scalar(value) if *value == Linear::constant(0));
            if operation == Binary::Test && source == Source::Place(destination)
                || operation == Binary::Compare && zero
            {
                frame.flags = Flags::logic(1, width);
                return Ok(());
            }
            let value = match (operation, &left, &right) {
                (Binary::Add, _, Register::Scalar(_)) => {
                    adjust_pointer(left, scalar_word(right)? as i64)?
                }
                (Binary::Add, Register::Scalar(_), _) => {
                    adjust_pointer(right, scalar_word(left)? as i64)?
                }
                (Binary::Subtract, _, Register::Scalar(_)) => {
                    adjust_pointer(left, (scalar_word(right)? as i64).wrapping_neg())?
                }
                _ => return Err("native arithmetic combines a pointer outside an offset".into()),
            };
            frame.flags = Flags::default();
            return self.write_place(frame, destination, width, value, events);
        }
        let (left, right) = (scalar_word(left)? & mask(width), scalar_word(right)? & mask(width));
        let result = match operation {
            Binary::Add => left.wrapping_add(right),
            Binary::Subtract | Binary::Compare => left.wrapping_sub(right),
            Binary::And | Binary::Test => left & right,
            Binary::Or => left | right,
            Binary::Xor => left ^ right,
        } & mask(width);
        frame.flags = match operation {
            Binary::Add => Flags {
                carry: Some(result < left),
                overflow: Some(
                    sign(left, width) == sign(right, width)
                        && sign(result, width) != sign(left, width),
                ),
                ..Flags::logic(result, width)
            },
            Binary::Subtract | Binary::Compare => Flags {
                carry: Some(left < right),
                overflow: Some(
                    sign(left, width) != sign(right, width)
                        && sign(result, width) != sign(left, width),
                ),
                ..Flags::logic(result, width)
            },
            _ => Flags::logic(result, width),
        };
        if matches!(operation, Binary::Compare | Binary::Test) {
            return Ok(());
        }
        self.write_place(frame, destination, width, scalar(result), events)
    }
}

// The operand of a string operation through RSI or RDI.
fn through(register: u8) -> Memory {
    Memory {
        base: Some(register),
        index: None,
        displacement: 0,
    }
}

// The private convention preserves only the stack and frame pointers.
fn finish_call(frame: &mut Frame) {
    for (register, value) in frame.registers.iter_mut().enumerate() {
        if register != usize::from(RSP)
            && register != usize::from(RBP)
            && !PRESERVED.iter().any(|&preserved| usize::from(preserved) == register)
        {
            *value = Register::Uninitialized;
        }
    }
    frame.flags = Flags::default();
    frame.forward = false;
}
