// Copyright Bret Taylor

//! Interpret the exact ARM64 instructions while checking the call boundaries.

use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use crate::{
    host::Import,
    ir::{CALL_WORD_LIMIT, Element, Program, Ty},
    native_validate::{
        BranchTest, Instruction, Linear, Machine, Operand, Register, decode_linked, flag_condition,
        machine_arithmetic, machine_branch, machine_data, machine_select, rotate,
    },
};

use super::super::{
    byte_count::{self, ByteCount},
    record_probe,
};

use super::{
    Argument, Borrow, Call, Check, EMPTY_ALLOCATION, Event, HEAP_OWNER, HeapAccess, HostEvent,
    LinkedCall, MAX_STEPS, Outcome, Region, StorageWord,
};

pub(super) const HEAP_BASE: i64 = 65_536;
pub(super) const HEAP_STRIDE: i64 = 4096;
// Low permission IDs index a frame's loans. The upper half represents
// owning descriptors and carries a stable allocation identity.
pub(super) const OWNER_PERMISSION: usize = usize::MAX / 2;
pub(super) const RESULT_ALLOCATION: usize = usize::MAX - 2;

pub(super) fn owner_identity(permission: usize) -> Option<usize> {
    permission.checked_sub(OWNER_PERMISSION)
}

pub(super) struct Stack {
    pub(super) bytes: BTreeMap<i64, u8>,
    // Pointers and saved ABI registers are opaque. Byte accesses cannot
    // turn them into integers or manufacture them from a numeric pattern.
    words: BTreeMap<i64, Register>,
}

impl Stack {
    pub(super) fn new() -> Self {
        Self {
            bytes: BTreeMap::new(),
            words: BTreeMap::new(),
        }
    }

    pub(super) fn discard(&mut self, start: i64, end: i64) {
        if start >= end {
            return;
        }
        self.bytes.retain(|&at, _| at < start || at >= end);
        self.words.retain(|&at, _| at + 8 <= start || at >= end);
    }

    pub(super) fn read_bytes(&self, span: Range<i64>) -> Check<Vec<u8>> {
        span.map(|at| {
            self.bytes.get(&at).copied().ok_or_else(|| {
                format!("native memory byte at stack offset {at} is uninitialized or opaque")
            })
        })
        .collect()
    }

    pub(super) fn read(&self, at: i64, width: i64) -> Check<Register> {
        if width == 8
            && let Some(value) = self.words.get(&at)
        {
            return Ok(value.clone());
        }
        let mut word = [0; 8];
        word[..width as usize].copy_from_slice(&self.read_bytes(at..at + width)?);
        Ok(scalar(u64::from_le_bytes(word)))
    }

    pub(super) fn write(&mut self, at: i64, width: i64, value: Register) -> Check<()> {
        self.discard(at, at + width);
        match value {
            Register::Scalar(value) if value.terms.is_empty() => {
                let bytes = (value.constant as u64).to_le_bytes();
                for (offset, byte) in bytes.into_iter().take(width as usize).enumerate() {
                    self.bytes.insert(at + offset as i64, byte);
                }
            }
            value @ (Register::Address(_)
            | Register::BorrowedPointer { .. }
            | Register::CallerFrame
            | Register::ReturnAddress
            | Register::CalleeSaved(_))
                if width == 8 =>
            {
                self.words.insert(at, value);
            }
            _ => return Err("native store cannot represent its register value".into()),
        }
        Ok(())
    }
}

#[derive(Clone)]
pub(super) struct Permission {
    pub(super) allocation: usize,
    pub(super) range: Range<i64>,
    pub(super) mutable: bool,
    pub(super) read: bool,
    pub(super) write: bool,
}

impl Permission {
    pub(super) fn permits(&self, range: &Range<i64>, write: bool) -> bool {
        contains(&self.range, range) && if write { self.write } else { self.read }
    }
}

pub(super) struct Allocation {
    pub(super) owner: usize,
    pub(super) range: Range<i64>,
    pub(super) typed: bool,
}

struct Frame {
    serial: usize,
    base: i64,
    core: Machine,
    borrows: Vec<Permission>,
    incoming: Vec<Register>,
    result: Option<Range<i64>>,
}

impl Frame {
    fn new(serial: usize, base: i64, arguments: Vec<Register>, borrows: Vec<Permission>) -> Self {
        let mut registers = Machine::entry_registers();
        for (slot, value) in registers.iter_mut().zip(arguments) {
            *slot = value;
        }
        Self {
            serial,
            base,
            borrows,
            incoming: Vec::new(),
            result: None,
            core: Machine {
                registers,
                sp: 0,
                stack: BTreeMap::new(),
                flags: None,
                path: vec![],
                calls: vec![],
            },
        }
    }

    fn number(&self, register: u8) -> Check<u64> {
        let value = self.core.scalar(register, 64)?;
        if !value.terms.is_empty() {
            return Err("native closed execution obtained a symbolic register".into());
        }
        u64::try_from(value.constant).map_err(|_| "native register exceeds its word width".into())
    }

    fn stack_range(&self) -> Range<i64> {
        self.base + self.core.sp..self.base
    }

    fn incoming_range(&self) -> Range<i64> {
        self.base..self.base + word_bytes(self.incoming.len())
    }

    fn address(
        &self,
        base: Register,
        offset: i64,
        width: i64,
        write: bool,
        heap: &BTreeMap<usize, Allocation>,
    ) -> Check<i64> {
        let (address, permission) = match base {
            Register::Address(offset) => (self.base.checked_add(offset), None),
            Register::BorrowedPointer {
                address,
                permission,
            } => (Some(address), Some(permission)),
            _ => return Err("native memory access lacks a live pointer".into()),
        };
        let address = address
            .and_then(|base| base.checked_add(offset))
            .ok_or("native effective address overflows")?;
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
            contains(&self.stack_range(), &range)
                || !write && width == 8 && self.incoming_range().contains(&address)
        };
        let supported_width = address < HEAP_BASE
            || width == 1
            || heap
                .values()
                .any(|allocation| allocation.typed && contains(&allocation.range, &range));
        let aligned = width > 8 || address % width == 0;
        if !allowed || !aligned || !supported_width {
            return Err("native access exceeds its aligned stack or borrow permissions".into());
        }
        Ok(address)
    }

    fn base_register(&self, base: u8) -> Check<Register> {
        if base == 31 {
            Ok(Register::Address(self.core.sp))
        } else {
            self.core.read(base)
        }
    }

    fn adjust_pointer(&self, register: Register, offset: i64) -> Check<Register> {
        match register {
            Register::Address(address) => {
                let adjusted = address
                    .checked_add(offset)
                    .ok_or("native stack address overflows")?;
                Ok(Register::Address(adjusted))
            }
            Register::BorrowedPointer {
                address,
                permission,
            } => {
                let address = address
                    .checked_add(offset)
                    .ok_or("native borrowed address overflows")?;
                Ok(Register::BorrowedPointer {
                    address,
                    permission,
                })
            }
            _ => Err("native address adjustment lacks a pointer".into()),
        }
    }
}

pub(super) fn scalar_word(register: Register) -> Check<u64> {
    match register {
        Register::Scalar(value) if value.terms.is_empty() => {
            u64::try_from(value.constant).map_err(|_| "native value exceeds its word width".into())
        }
        _ => Err("native word is not a concrete scalar".into()),
    }
}

fn word_bytes(words: usize) -> i64 {
    words as i64 * 8
}

#[derive(Clone, Copy)]
enum Decoded {
    Core(Instruction),
    ByteCount(ByteCount),
    ByteCountInterior,
    FramePair {
        first: u8,
        second: u8,
        extent: i64,
        load: bool,
    },
    Branch {
        target: usize,
        test: BranchTest,
    },
    Call(usize),
    InlineRotate(usize, rotate::Literal),
    InlineProbe(usize, record_probe::Inline),
    InlineProbeInterior,
    Host(Import),
    MapStatus,
    Memory {
        register: u8,
        base: u8,
        offset: MemoryOffset,
        width: i64,
        load: bool,
    },
    ShiftAdd {
        dst: u8,
        left: u8,
        right: u8,
        shift: u32,
    },
    Multiply {
        dst: u8,
        left: u8,
        right: u8,
        high: bool,
    },
    MultiplyAdd {
        dst: u8,
        left: u8,
        right: u8,
        addend: u8,
    },
    UnsignedDivide {
        dst: u8,
        left: u8,
        right: u8,
    },
    Bitwise {
        operation: Bitwise,
        dst: u8,
        left: u8,
        right: u8,
    },
    LoadPair {
        first: u8,
        second: u8,
        base: u8,
        displacement: i64,
    },
}

#[derive(Clone, Copy)]
enum Bitwise {
    And,
    AndNot { width: u8 },
    Or,
    Xor,
    ShiftLeft,
    ShiftRight,
    RotateRight32,
    RotateRight64,
    XorShiftRight { width: u8, amount: u8 },
}

#[derive(Clone, Copy)]
enum MemoryOffset {
    Register(u8, bool),
    Immediate(i64),
    Pre(i64),
    Post(i64),
}

fn decode(
    text: &[u8],
    range: &Range<usize>,
    sites: &[LinkedCall],
    imports: &BTreeMap<usize, Import>,
) -> Check<Vec<Decoded>> {
    let trap = text
        .len()
        .checked_sub(4)
        .ok_or("missing native shared trap")?;
    if !range.start.is_multiple_of(4)
        || !range.end.is_multiple_of(4)
        || range.end > trap
        || trap % 4 != 0
        || text[trap..] != 0xd420_0000u32.to_le_bytes()
    {
        return Err("invalid closed native function range".into());
    }
    let words = text
        .get(range.clone())
        .ok_or("invalid closed native function range")?
        .as_chunks::<4>()
        .0;
    if words.is_empty() || words.len() > crate::native_validate::MAX_NATIVE_WORDS {
        return Err("closed native function exceeds checker capacity".into());
    }
    let trap = (trap - range.start) / 4;
    let mut probes = sites
        .iter()
        .filter(|call| call.record_probe.is_some())
        .peekable();
    let mut inline_end = 0;
    words
        .iter()
        .zip(byte_count::slots(words))
        .enumerate()
        .map(|(pc, (word, slot))| {
            if pc < inline_end {
                return Ok(Decoded::InlineProbeInterior);
            }
            if probes.peek().is_some_and(|call| call.offset == pc * 4) {
                let call = probes.next().unwrap();
                inline_end = pc + record_probe::INLINE_WORDS;
                return Ok(Decoded::InlineProbe(
                    call.function,
                    call.record_probe.unwrap(),
                ));
            }
            match slot {
                byte_count::Slot::Count(count) => return Ok(Decoded::ByteCount(count)),
                byte_count::Slot::Interior => return Ok(Decoded::ByteCountInterior),
                byte_count::Slot::Scalar => {}
            }
            let word = u32::from_le_bytes(*word);
            let dst = (word & 31) as u8;
            let left = ((word >> 5) & 31) as u8;
            let right = ((word >> 16) & 31) as u8;
            let target = |shift, bits| {
                let delta = (((word << (32 - shift - bits)) as i32) >> (32 - bits)) as isize;
                pc.checked_add_signed(delta)
                    .ok_or("native branch displacement overflows")
            };
            let branch = |target, test| -> Check<Decoded> {
                if target < words.len() {
                    Ok(Decoded::Branch { target, test })
                } else {
                    Err("native branch escapes its validated function".into())
                }
            };
            let load = word & 0x0040_0000 != 0;
            let absolute = range.start + pc * 4;
            let decoded = if let Some(&import) = imports.get(&absolute) {
                Decoded::Host(import)
            } else if word == 0xeb09_001f
                && absolute.checked_sub(24).and_then(|at| imports.get(&at)) == Some(&Import::Mmap)
            {
                // The validated adapter compares a returned address with MAP_FAILED.
                Decoded::MapStatus
            } else if word & 0xfc00_0000 == 0x9400_0000 {
                let call = sites
                    .iter()
                    .find(|site| site.offset == pc * 4)
                    .ok_or("native call is not bound to approved source")?;
                Decoded::Call(call.function)
            } else if let Some(rotate) = rotate::decode(word) {
                let call = sites
                    .iter()
                    .find(|site| site.offset == pc * 4 && site.rotate == Some(rotate))
                    .ok_or("inline rotate is not bound to approved source")?;
                Decoded::InlineRotate(call.function, rotate)
            } else if word & 0xfc00_0000 == 0x1400_0000 {
                let to = target(0, 26)?;
                if to == trap {
                    Decoded::Core(Instruction::Trap)
                } else {
                    branch(to, BranchTest::Always)?
                }
            } else if word & 0xff00_0010 == 0x5400_0000 {
                branch(target(5, 19)?, BranchTest::Flags((word & 15) as u8))?
            } else if word & 0x7e00_0000 == 0x3400_0000 {
                let width = if word >> 31 == 1 { 64 } else { 32 };
                let nonzero = word & 0x0100_0000 != 0;
                branch(
                    target(5, 19)?,
                    BranchTest::Zero {
                        register: dst,
                        width,
                        nonzero,
                    },
                )?
            } else if matches!(word, 0xa9be_7bfd | 0xa8c2_7bfd) {
                Decoded::FramePair {
                    first: 29,
                    second: 30,
                    extent: 32,
                    load,
                }
            } else if word & 0xffc0_0000 == 0xa940_0000 {
                let second = ((word >> 10) & 31) as u8;
                if dst == second {
                    return Err("paired native load targets the same register twice".into());
                }
                let displacement = i64::from((word << 10) as i32 >> 25) * 8;
                Decoded::LoadPair {
                    first: dst,
                    second,
                    base: left,
                    displacement,
                }
            } else if matches!(word & 0x3fe0_ec00, 0x3860_6800 | 0x3820_6800) {
                Decoded::Memory {
                    register: dst,
                    base: left,
                    offset: MemoryOffset::Register(right, word & 0x1000 != 0),
                    width: 1_i64 << (word >> 30),
                    load,
                }
            } else if matches!(word & 0x3fc0_0000, 0x3900_0000 | 0x3940_0000) && word >> 30 < 3 {
                let width = 1_i64 << (word >> 30);
                Decoded::Memory {
                    register: dst,
                    base: left,
                    offset: MemoryOffset::Immediate(i64::from((word >> 10) & 0xfff) * width),
                    width,
                    load,
                }
            } else if matches!(word & 0x3fa0_0c00, 0x3800_0400 | 0x3800_0c00)
                && !matches!(word & !31, 0xf81f_0fe0 | 0xf841_07e0)
            {
                if left == 31 || left == dst {
                    return Err("native memory writeback uses an unsupported base".into());
                }
                let delta = i64::from(((word << 11) as i32) >> 23);
                let offset = if word & 0x0800 == 0 {
                    MemoryOffset::Post(delta)
                } else {
                    MemoryOffset::Pre(delta)
                };
                Decoded::Memory {
                    register: dst,
                    base: left,
                    offset,
                    width: 1_i64 << (word >> 30),
                    load,
                }
            } else if word & 0xffe0_0000 == 0x8b00_0000 && word & 0xfc00 != 0 {
                Decoded::ShiftAdd {
                    dst,
                    left,
                    right,
                    shift: (word >> 10) & 63,
                }
            } else if matches!(word & 0xffe0_fc00, 0x9b00_7c00 | 0x9bc0_7c00) {
                Decoded::Multiply {
                    dst,
                    left,
                    right,
                    high: word & 0xffe0_fc00 == 0x9bc0_7c00,
                }
            } else if word & 0xffe0_8000 == 0x9b00_0000 {
                Decoded::MultiplyAdd {
                    dst,
                    left,
                    right,
                    addend: ((word >> 10) & 31) as u8,
                }
            } else if word & 0xffe0_fc00 == 0x9ac0_0800 {
                Decoded::UnsignedDivide { dst, left, right }
            } else if matches!(word & 0xffe0_0000, 0x4a40_0000 | 0xca40_0000) {
                let width = if word >> 31 == 1 { 64 } else { 32 };
                let amount = ((word >> 10) & 63) as u8;
                if amount >= width {
                    return Err("native XOR shift exceeds its register width".into());
                }
                Decoded::Bitwise {
                    operation: Bitwise::XorShiftRight { width, amount },
                    dst,
                    left,
                    right,
                }
            } else if let Some(operation) = match word & 0xffe0_fc00 {
                0x8a00_0000 => Some(Bitwise::And),
                0x0a20_0000 => Some(Bitwise::AndNot { width: 32 }),
                0x8a20_0000 => Some(Bitwise::AndNot { width: 64 }),
                0xaa00_0000 if left != 31 => Some(Bitwise::Or),
                0xca00_0000 => Some(Bitwise::Xor),
                0x9ac0_2000 => Some(Bitwise::ShiftLeft),
                0x9ac0_2400 => Some(Bitwise::ShiftRight),
                0x1ac0_2c00 => Some(Bitwise::RotateRight32),
                0x9ac0_2c00 => Some(Bitwise::RotateRight64),
                _ => None,
            } {
                Decoded::Bitwise {
                    operation,
                    dst,
                    left,
                    right,
                }
            } else {
                let core = decode_linked(word, pc, words.len(), Some(trap)).map_err(|error| {
                    format!(
                        "native offset {:#x}, instruction {word:#010x}: {error}",
                        pc * 4
                    )
                })?;
                match core {
                    Instruction::StackPair {
                        first,
                        second,
                        load,
                    } => Decoded::FramePair {
                        first,
                        second,
                        extent: 16,
                        load,
                    },
                    _ => Decoded::Core(core),
                }
            };
            Ok(decoded)
        })
        .collect()
}

pub(super) struct Events<'a> {
    remaining: std::slice::Iter<'a, Event>,
    access: Option<(&'a HeapAccess, u64)>,
}

impl<'a> Events<'a> {
    /// The extent of the typed heap access that execution must make next.
    pub(super) fn access_bytes(&self) -> Option<usize> {
        match (self.access, self.remaining.as_slice().first()) {
            (Some((access, _)), _) | (None, Some(Event::Access(access))) => {
                Some(access.bytes.len())
            }
            _ => None,
        }
    }
}

impl<'a> Events<'a> {
    pub(super) fn new(events: &'a [Event]) -> Self {
        Self {
            remaining: events.iter(),
            access: None,
        }
    }

    pub(super) fn next_boundary(&mut self) -> Check<Option<&'a Event>> {
        if self.access.is_some() {
            return Err("native execution skips part of an approved typed heap access".into());
        }
        Ok(self.remaining.next())
    }

    pub(super) fn access(&mut self, allocation: usize, offset: usize, bytes: &[u8], write: bool) -> Check<()> {
        let (expected, touched) = match self.access.take() {
            Some(current) => current,
            None => {
                let Some(Event::Access(expected)) = self.remaining.next() else {
                    return Err("native execution makes an unexpected typed heap access".into());
                };
                (expected, 0)
            }
        };
        let Some(start) = offset.checked_sub(expected.offset) else {
            return Err("native typed heap access precedes the approved element".into());
        };
        if expected.allocation != allocation
            || expected.write != write
            || expected.bytes.get(start..start + bytes.len()) != Some(bytes)
        {
            return Err(
                "native typed heap access differs from the approved initialized element".into(),
            );
        }
        let mask = byte_mask(bytes.len()) << start;
        if touched & mask != 0 {
            return Err("native typed heap access repeats part of the approved element".into());
        }
        let touched = touched | mask;
        if touched != byte_mask(expected.bytes.len()) {
            self.access = Some((expected, touched));
        }
        Ok(())
    }
}

fn byte_mask(width: usize) -> u64 {
    u64::MAX >> (64 - width)
}

struct Interpreter<'a> {
    program: &'a Program,
    functions: BTreeMap<usize, Vec<Decoded>>,
    executed: BTreeSet<usize>,
    stack: Stack,
    allocations: BTreeMap<usize, Allocation>,
    heap: BTreeMap<usize, Allocation>,
    budget: usize,
}

pub(super) fn execute(
    text: &[u8],
    program: &Program,
    ranges: &BTreeMap<usize, Range<usize>>,
    calls: &BTreeMap<usize, Vec<LinkedCall>>,
    imports: &BTreeMap<usize, Import>,
    expected: &Call,
) -> Check<BTreeSet<usize>> {
    let mut functions = BTreeMap::new();
    for (&id, range) in ranges {
        let sites = calls.get(&id).ok_or("missing checked native call sites")?;
        let name = &program.functions[id].name;
        let instructions = decode(text, range, sites, imports)
            .map_err(|error| format!("linked borrowed execution of {name}: {error}"))?;
        functions.insert(id, instructions);
    }
    let mut native = Interpreter {
        program,
        functions,
        executed: BTreeSet::new(),
        stack: Stack::new(),
        allocations: BTreeMap::new(),
        heap: BTreeMap::new(),
        budget: MAX_STEPS,
    };
    native.run_frame(Frame::new(0, 0, vec![], vec![]), expected)?;
    if !native.heap.is_empty() {
        return Err("closed native execution leaves a live mapping".into());
    }
    Ok(native.executed)
}

impl Interpreter<'_> {
    fn run_frame(&mut self, mut frame: Frame, expected: &Call) -> Check<Option<Vec<Register>>> {
        self.executed.insert(expected.function);
        let mut pc = 0;
        let mut events = Events::new(&expected.events);
        let actual = loop {
            self.budget = self
                .budget
                .checked_sub(1)
                .ok_or("closed native execution budget exhausted")?;
            let instruction = *self
                .functions
                .get(&expected.function)
                .and_then(|function| function.get(pc))
                .ok_or("native execution falls through its function")?;
            pc += 1;
            match instruction {
                Decoded::ByteCount(operation) => {
                    self.count_bytes(&mut frame, operation, &mut events)?;
                    pc += operation.words - 1;
                }
                Decoded::ByteCountInterior => {
                    return Err("native branch enters a SIMD byte-count bundle".into());
                }
                Decoded::Call(id) => {
                    let call = match events.next_boundary()? {
                        Some(Event::Call(call)) if call.function == id => call,
                        _ => {
                            return Err(
                                "native call target or order differs from the typed core".into()
                            );
                        }
                    };
                    if !self.call(&mut frame, call)? {
                        break None;
                    }
                }
                Decoded::InlineProbe(id, probe) => {
                    let Some(Event::Call(call)) = events.next_boundary()? else {
                        return Err("inline cyclic record probe lacks its typed call".into());
                    };
                    if call.function != id {
                        return Err(
                            "inline cyclic record probe call order differs from the typed core"
                                .into(),
                        );
                    }
                    // The exact bundle differs from the checked native leaf
                    // only in its saved input registers and local return
                    // paths. Reuse the leaf's borrow/argument/event checks.
                    for (destination, register) in probe.registers.into_iter().enumerate() {
                        frame
                            .core
                            .write(destination as u8, frame.core.read(register)?)?;
                    }
                    if !self.call(&mut frame, call)? {
                        break None;
                    }
                    if let Some([absent, found]) = probe.decisions {
                        pc = match frame.number(0)? {
                            0 => absent,
                            1 => found,
                            _ => {
                                return Err(
                                    "inline cyclic record probe returned a non-Boolean".into()
                                );
                            }
                        };
                        // The bundle uses the result to select its successor.
                        // The actual instruction sequence never writes X0.
                        frame.core.write(0, Register::Uninitialized)?;
                    } else {
                        pc += record_probe::INLINE_WORDS - 1;
                    }
                }
                Decoded::InlineProbeInterior => {
                    return Err(
                        "native branch enters an inline cyclic record probe's interior".into(),
                    );
                }
                Decoded::InlineRotate(id, rotate) => {
                    let Some(Event::Call(call)) = events.next_boundary()? else {
                        return Err("inline rotate lacks its typed call".into());
                    };
                    if call.function != id {
                        return Err("inline rotate call order differs from the typed core".into());
                    }
                    self.inline_rotate(&mut frame, call, rotate)?;
                }
                Decoded::Host(import) => {
                    let Some(Event::Host(host)) = events.next_boundary()? else {
                        return Err("native host call order differs from the typed core".into());
                    };
                    self.host(&mut frame, import, host)?;
                }
                Decoded::Branch { target, test } => {
                    if !machine_branch(&frame.core, test, true)?.is_empty() {
                        pc = target;
                    }
                }
                Decoded::Core(Instruction::Return) => {
                    if !frame.core.restores_entry() {
                        return Err("native return fails to restore the ABI frame and callee-saved registers".into());
                    }
                    let Some(outcome) = &expected.result else {
                        return Err("native return or trap differs from the typed core".into());
                    };
                    let values = match outcome {
                        Outcome::Words(words) => {
                            let actual = (0..words.len())
                                .map(|word| {
                                    if let Some(result) = &frame.result {
                                        scalar_word(
                                            self.stack.read(result.start + word_bytes(word), 8)?,
                                        )
                                    } else {
                                        frame.number(word as u8)
                                    }
                                })
                                .collect::<Check<Vec<_>>>()?;
                            if actual != *words {
                                return Err(format!(
                                    "native {} return or trap differs from the typed core",
                                    self.program.functions[expected.function].name,
                                ));
                            }
                            actual.into_iter().map(scalar).collect()
                        }
                        Outcome::Region(region) => self.region(&frame, 0, region)?.into(),
                        Outcome::Storage(words) => self.storage_words(&frame, words, |word| {
                            if let Some(result) = &frame.result {
                                self.stack.read(result.start + word_bytes(word), 8)
                            } else {
                                self.call_word(&frame, word)
                            }
                        })?,
                    };
                    break Some(values);
                }
                Decoded::Core(Instruction::Trap) => break None,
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
        self.stack.discard(frame.base + frame.core.sp, frame.base);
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

    fn inline_rotate(
        &self,
        frame: &mut Frame,
        expected: &Call,
        rotate: rotate::Literal,
    ) -> Check<()> {
        let [Argument::Words(value), Argument::Words(amount)] = expected.args.as_slice() else {
            return Err("inline rotate lacks two typed argument words".into());
        };
        let actual = frame.number(rotate.source)?;
        if value.as_slice() != [actual] || amount.as_slice() != [u64::from(rotate.amount)] {
            return Err("inline rotate argument differs from the typed core".into());
        }
        let result = if rotate.width == 32 {
            u64::from((actual as u32).rotate_right(u32::from(rotate.amount)))
        } else {
            actual.rotate_right(u32::from(rotate.amount))
        };
        if !expected.events.is_empty()
            || !matches!(&expected.result, Some(Outcome::Words(words)) if words.as_slice() == [result])
        {
            return Err("inline rotate result or effects differ from the typed core".into());
        }
        let result = if let Some(register) = rotate.xor_with {
            let left = frame.number(register)?;
            let left = if rotate.width == 32 {
                u64::from(left as u32)
            } else {
                left
            };
            left ^ result
        } else {
            result
        };
        frame.core.write(rotate.destination, scalar(result))
    }

    fn call(&mut self, caller: &mut Frame, expected: &Call) -> Check<bool> {
        let callee = &self.program.functions[expected.function];
        if caller.core.sp % 16 != 0 {
            return Err("native call has a misaligned stack".into());
        }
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
                Argument::Words(words) => {
                    for &word in words {
                        let actual = scalar_word(self.call_word(caller, arguments.len())?)?;
                        if actual != word {
                            return Err(format!(
                                "native call to {} passes different argument words",
                                callee.name
                            ));
                        }
                        arguments.push(scalar(actual));
                    }
                }
                Argument::Borrow(borrow) => {
                    if storage.contains(&borrow.place.allocation) {
                        return Err(
                            "native call both borrows and transfers a typed allocation".into()
                        );
                    }
                    let read = callee.reads.contains(&parameter);
                    let write = callee.proof.writes.contains(&parameter);
                    let (pointer, permission) = self
                        .borrow(caller, first, ty, borrow, read, write)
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
                    if let Ty::Slice { element, .. } = ty {
                        arguments.push(scalar(slice_length(element, borrow.place.width)?));
                    }
                    borrows.push(permission);
                }
                Argument::Region(region) => {
                    let value = self.region_pair(
                        caller,
                        self.call_word(caller, first)?,
                        scalar_word(self.call_word(caller, first + 1)?)?,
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
                Argument::Storage(words) => {
                    let values = self.storage_words(caller, words, |word| {
                        self.call_word(caller, first + word)
                    })?;
                    for identity in words.iter().filter_map(StorageWord::allocation) {
                        self.heap
                            .get_mut(&identity)
                            .ok_or("native storage transfer has no live mapping")?
                            .owner = expected.serial;
                    }
                    arguments.extend(values);
                }
            }
        }
        let child = self.enter_call(
            caller,
            expected.serial,
            arguments,
            &borrows,
            callee.result.words(),
        )?;
        let indirect = child.result.is_some();
        let result = self.run_frame(child, expected)?;
        for (borrow, native) in expected
            .args
            .iter()
            .filter_map(|arg| match arg {
                Argument::Borrow(borrow) => Some(borrow),
                _ => None,
            })
            .zip(borrows)
        {
            if self.stack.read_bytes(native.range)? != borrow.after {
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
        caller.core.finish_call(None);
        if !indirect {
            for (id, value) in result.into_iter().enumerate() {
                caller.core.write(id as u8, value)?;
            }
        }
        Ok(true)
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

    fn call_word(&self, frame: &Frame, word: usize) -> Check<Register> {
        if word < CALL_WORD_LIMIT {
            let register = word as u8;
            return match frame.core.read(register)? {
                Register::Shifted(..) => Ok(scalar(frame.number(register)?)),
                value => Ok(value),
            };
        }
        let at = frame.base + frame.core.sp + word_bytes(word - CALL_WORD_LIMIT);
        if !contains(&frame.stack_range(), &(at..at + 8)) {
            return Err("native stack argument exceeds the caller's live stack".into());
        }
        self.stack.read(at, 8)
    }

    fn enter_call(
        &mut self,
        caller: &Frame,
        serial: usize,
        mut arguments: Vec<Register>,
        borrows: &[Permission],
        result_words: usize,
    ) -> Check<Frame> {
        let base = caller.base + caller.core.sp;
        // Both register and stack pointers use the callee's permissions after the transfer.
        let incoming = arguments.split_off(arguments.len().min(CALL_WORD_LIMIT));
        let mut child = Frame::new(serial, base, arguments, borrows.to_vec());
        child.incoming = incoming;
        let incoming_range = child.incoming_range();
        if self.overlaps_live_allocation(&incoming_range) {
            return Err("native incoming argument words overlap live borrowed storage".into());
        }
        if result_words > CALL_WORD_LIMIT {
            let pointer = caller.core.read(8)?;
            if !matches!(pointer, Register::Address(_)) {
                return Err("native indirect result lacks a caller stack destination".into());
            }
            let start = caller.address(pointer, 0, word_bytes(result_words), true, &self.heap)?;
            let result = start..start + word_bytes(result_words);
            if start % 8 != 0
                || overlaps(&incoming_range, &result)
                || self.overlaps_live_allocation(&result)
            {
                return Err("native indirect result overlaps live storage or is misaligned".into());
            }
            self.stack.discard(result.start, result.end);
            child.core.write(
                8,
                Register::BorrowedPointer {
                    address: start,
                    permission: child.borrows.len(),
                },
            )?;
            child.borrows.push(Permission {
                allocation: RESULT_ALLOCATION,
                range: result.clone(),
                mutable: true,
                read: false,
                write: true,
            });
            child.result = Some(result);
        }
        Ok(child)
    }

    fn overlaps_live_allocation(&self, range: &Range<i64>) -> bool {
        self.allocations
            .values()
            .any(|allocation| overlaps(range, &allocation.range))
    }

    fn region(&self, frame: &Frame, register: u8, region: &Region) -> Check<[Register; 2]> {
        let pointer = frame.core.read(register)?;
        let size = frame.number(register + 1)?;
        self.region_pair(frame, pointer, size, region)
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

    fn host(&mut self, frame: &mut Frame, import: Import, expected: &HostEvent) -> Check<()> {
        if frame.core.sp % 16 != 0 {
            return Err("native heap call has a misaligned stack".into());
        }
        let result = match (import, expected) {
            (
                Import::Mmap,
                HostEvent::Map {
                    size,
                    result,
                    typed,
                },
            ) => {
                let arguments = [0, *size, 3, 4098, u64::MAX, 0];
                for (register, expected) in arguments.into_iter().enumerate() {
                    if frame.number(register as u8)? != expected {
                        return Err(
                            "native mapping ABI argument differs from the typed core".into()
                        );
                    }
                }
                if let Some(place) = &result.place {
                    let identity = place.allocation;
                    let address = HEAP_BASE + HEAP_STRIDE * identity as i64;
                    let range = address..address + *size as i64;
                    if self.heap.contains_key(&identity) {
                        return Err("native mapping reuses a live allocation identity".into());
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
                    Register::BorrowedPointer {
                        address,
                        permission: OWNER_PERMISSION + identity,
                    }
                } else {
                    scalar(u64::MAX)
                }
            }
            (Import::MemoryUnmap, HostEvent::Unmap(region)) => {
                self.region(frame, 0, region)?;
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
                scalar(0)
            }
            _ => return Err("native heap import differs from the typed core host event".into()),
        };
        frame.core.finish_call(None);
        frame.core.write(0, result)
    }

    fn borrow(
        &mut self,
        caller: &Frame,
        argument: usize,
        ty: Ty,
        borrow: &Borrow,
        read: bool,
        write: bool,
    ) -> Check<(i64, Permission)> {
        let (pointer, parent_permission, owned) = match self.call_word(caller, argument)? {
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
                if scalar_word(self.call_word(caller, argument + 1)?)?
                    != slice_length(element, borrow.place.width)?
                {
                    return Err("native slice length differs from the source view".into());
                }
                pointer
            }
            Ty::RecordRef { words, .. } => {
                if width != i64::from(words) * 8 || width < 8 || pointer % 8 != 0 {
                    return Err("native record pointer differs from its aligned C1 layout".into());
                }
                pointer
                    .checked_sub(width - 8)
                    .ok_or("native record extent overflows")?
            }
            _ => return Err("native borrow layout is outside the checked C1 ABI".into()),
        };
        let end = start
            .checked_add(width)
            .ok_or("native borrow extent overflows")?;
        let range = start..end;
        if let Some(parent_permission) = parent_permission {
            let allowed = caller.borrows.get(parent_permission).is_some_and(|parent| {
                parent.allocation == borrow.place.allocation
                    && contains(&parent.range, &range)
                    && (!borrow.place.mutable || parent.mutable)
                    && (!read || parent.read)
                    && (!write || parent.write)
            });
            if !allowed {
                return Err("native reborrow exceeds its parent permission".into());
            }
        } else if borrow.place.owner != HEAP_OWNER
            && (borrow.place.owner != caller.serial || !contains(&caller.stack_range(), &range))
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
            if parent_permission.is_some()
                || !contains(&caller.stack_range(), &storage)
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
        if self.stack.read_bytes(range.clone())? != borrow.before {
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

    fn move_sp(&mut self, frame: &mut Frame, old: i64) {
        let new = frame.core.sp;
        if old != new {
            self.stack
                .discard(frame.base + old.min(new), frame.base + old.max(new));
        }
    }

    fn count_bytes(
        &self,
        frame: &mut Frame,
        operation: ByteCount,
        events: &mut Events<'_>,
    ) -> Check<()> {
        let marker = frame.number(operation.marker)? as u8;
        let base = frame.core.read(operation.base)?;
        let index = i64::try_from(frame.number(operation.index)?)
            .map_err(|_| "native SIMD byte index is out of range")?;
        let mut count = 0;
        for lane in 0..operation.lanes {
            let offset = index
                .checked_add(lane as i64)
                .ok_or("native SIMD byte offset overflows")?;
            let at = frame.address(base.clone(), offset, 1, false, &self.heap)?;
            let bytes = self.stack.read_bytes(at..at + 1)?;
            self.record_typed_access(at, 1, false, events)?;
            count += u64::from(bytes[0] == marker);
        }
        frame.core.write(0, scalar(count))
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

    fn access(
        &mut self,
        frame: &mut Frame,
        at: i64,
        width: i64,
        register: u8,
        load: bool,
        events: &mut Events<'_>,
    ) -> Check<()> {
        if !load {
            let value = match frame.core.read(register)? {
                Register::Shifted(_, _) => scalar(frame.number(register)?),
                value => value,
            };
            self.stack.write(at, width, value)?;
        }
        self.record_typed_access(at, width, !load, events)?;
        if load {
            let value = if frame.incoming_range().contains(&at) {
                frame.incoming[((at - frame.base) / 8) as usize].clone()
            } else {
                self.stack.read(at, width)?
            };
            frame.core.write(register, value)?;
        }
        Ok(())
    }

    fn instruction(
        &mut self,
        frame: &mut Frame,
        instruction: Decoded,
        events: &mut Events<'_>,
    ) -> Check<()> {
        match instruction {
            Decoded::FramePair {
                first,
                second,
                extent,
                load: false,
            } => {
                let old = frame.core.sp;
                frame.core.set_sp(old - extent)?;
                self.move_sp(frame, old);
                let at = frame.base + frame.core.sp;
                self.access(frame, at, 8, first, false, events)?;
                self.access(frame, at + 8, 8, second, false, events)
            }
            Decoded::FramePair {
                first,
                second,
                extent,
                load: true,
            } => {
                let old = frame.core.sp;
                let at = frame.address(Register::Address(old), 0, extent, false, &self.heap)?;
                self.access(frame, at, 8, first, true, events)?;
                self.access(frame, at + 8, 8, second, true, events)?;
                frame.core.set_sp(old + extent)?;
                self.move_sp(frame, old);
                Ok(())
            }
            Decoded::Core(Instruction::StackOperand { register, load }) => {
                let old = frame.core.sp;
                if load {
                    let at = frame.address(Register::Address(old), 0, 8, false, &self.heap)?;
                    self.access(frame, at, 8, register, true, events)?;
                    frame.core.set_sp(old + 16)?;
                    self.move_sp(frame, old);
                } else {
                    frame.core.set_sp(old - 16)?;
                    self.move_sp(frame, old);
                    let at = frame.base + frame.core.sp;
                    self.access(frame, at, 8, register, false, events)?;
                }
                Ok(())
            }
            Decoded::Core(Instruction::Stack {
                register,
                base,
                offset,
                load,
            }) => {
                let at = frame.address(frame.base_register(base)?, offset, 8, !load, &self.heap)?;
                self.access(frame, at, 8, register, load, events)
            }
            Decoded::Core(Instruction::Select {
                dst,
                yes,
                no,
                width,
                condition,
            }) => {
                let [selection]: [Machine; 1] =
                    machine_select(&frame.core, dst, yes, no, width, condition)?
                        .try_into()
                        .map_err(|_| "closed native conditional selection is not concrete")?;
                frame.core = selection;
                Ok(())
            }
            Decoded::Core(Instruction::Arithmetic {
                dst,
                left,
                right,
                width,
                sub,
                flags,
            }) => {
                let source = frame.base_register(left)?;
                if let Register::BorrowedPointer { .. } = source {
                    if width != 64 || flags || (dst == 31 && matches!(right, Operand::Immediate(_)))
                    {
                        return Err("unsupported native borrowed-address arithmetic".into());
                    }
                    let amount = match right {
                        Operand::Immediate(value) => value,
                        Operand::Register(register) => i128::from(frame.number(register)?),
                    };
                    let offset = i64::try_from(if sub { -amount } else { amount }).map_err(
                        |_| "native borrowed-address adjustment exceeds checker capacity",
                    )?;
                    frame.core.write(dst, frame.adjust_pointer(source, offset)?)
                } else {
                    let old = frame.core.sp;
                    let core = machine_arithmetic(
                        frame.core.clone(),
                        dst,
                        left,
                        right,
                        width,
                        sub,
                        flags,
                    )?;
                    let [next] = core.as_slice() else {
                        return Err("closed native arithmetic did not produce one state".into());
                    };
                    frame.core = next.clone();
                    self.move_sp(frame, old);
                    Ok(())
                }
            }
            Decoded::Core(Instruction::Set { dst, condition }) => {
                let truth = !flag_condition(&frame.core, condition, true)?.is_empty();
                frame.core.write(dst, scalar(u64::from(truth)))
            }
            Decoded::Core(Instruction::AndLow(mask)) => {
                let value = frame.number(mask.src)? & ((1_u64 << mask.bits) - 1);
                frame.core.write(mask.dst, scalar(value << mask.shift))
            }
            Decoded::MapStatus => {
                let returned = frame.core.read(0)?;
                let bits = match &returned {
                    Register::BorrowedPointer {
                        address,
                        permission,
                    } if owner_identity(*permission).is_some() => *address as u64,
                    Register::Scalar(_) => frame.number(0)?,
                    _ => return Err("native mapping status does not have a host result".into()),
                };
                if frame.number(9)? != u64::MAX {
                    return Err(
                        "native mapping compares against a different failure sentinel".into(),
                    );
                }
                let mut core = frame.core.clone();
                core.write(0, scalar(bits))?;
                let next = machine_arithmetic(core, 31, 0, Operand::Register(9), 64, true, true)?;
                let [next] = next.as_slice() else {
                    return Err("closed mapping status comparison did not produce one state".into());
                };
                frame.core = next.clone();
                frame.core.write(0, returned)
            }
            Decoded::Memory {
                register,
                base,
                offset,
                width,
                load,
            } => {
                let pointer = frame.base_register(base)?;
                let (displacement, writeback) = match offset {
                    MemoryOffset::Register(index, scaled) => {
                        let offset = frame.number(index)?;
                        let multiplier = if scaled { width as u64 } else { 1 };
                        let displacement = offset
                            .checked_mul(multiplier)
                            .and_then(|value| i64::try_from(value).ok())
                            .ok_or("native element offset exceeds checker capacity")?;
                        (displacement, None)
                    }
                    MemoryOffset::Immediate(delta) => (delta, None),
                    MemoryOffset::Pre(delta) => (delta, Some(delta)),
                    MemoryOffset::Post(delta) => (0, Some(delta)),
                };
                let at = frame.address(pointer.clone(), displacement, width, !load, &self.heap)?;
                self.access(frame, at, width, register, load, events)?;
                if let Some(delta) = writeback {
                    frame
                        .core
                        .write(base, frame.adjust_pointer(pointer, delta)?)?;
                }
                Ok(())
            }
            Decoded::LoadPair {
                first,
                second,
                base,
                displacement,
            } => {
                let pointer = frame.base_register(base)?;
                let first_address =
                    frame.address(pointer.clone(), displacement, 8, false, &self.heap)?;
                let second_address =
                    frame.address(pointer, displacement + 8, 8, false, &self.heap)?;
                self.access(frame, first_address, 8, first, true, events)?;
                self.access(frame, second_address, 8, second, true, events)
            }
            Decoded::ShiftAdd {
                dst,
                left,
                right,
                shift,
            } => {
                let delta = frame.number(right)?.wrapping_shl(shift);
                let lhs = frame.core.read(left)?;
                let result =
                    if matches!(lhs, Register::Address(_) | Register::BorrowedPointer { .. }) {
                        let delta = i64::try_from(delta)
                            .map_err(|_| "native shifted pointer offset is too large")?;
                        frame.adjust_pointer(lhs, delta)?
                    } else {
                        scalar(frame.number(left)?.wrapping_add(delta))
                    };
                frame.core.write(dst, result)
            }
            Decoded::Multiply {
                dst,
                left,
                right,
                high,
            } => {
                let product = u128::from(frame.number(left)?) * u128::from(frame.number(right)?);
                let word = if high { product >> 64 } else { product };
                frame.core.write(dst, scalar(word as u64))
            }
            Decoded::UnsignedDivide { dst, left, right } => {
                let quotient = frame
                    .number(left)?
                    .checked_div(frame.number(right)?)
                    .unwrap_or(0);
                frame.core.write(dst, scalar(quotient))
            }
            Decoded::MultiplyAdd {
                dst,
                left,
                right,
                addend,
            } => {
                let product = frame.number(left)?.wrapping_mul(frame.number(right)?);
                let sum = product.wrapping_add(frame.number(addend)?);
                frame.core.write(dst, scalar(sum))
            }
            Decoded::Core(Instruction::MultiplySubtract {
                dst,
                left,
                right,
                addend,
            }) => {
                let product = frame.number(left)?.wrapping_mul(frame.number(right)?);
                let difference = frame.number(addend)?.wrapping_sub(product);
                frame.core.write(dst, scalar(difference))
            }
            Decoded::Bitwise {
                operation,
                dst,
                left,
                right,
            } => {
                let left = frame.number(left)?;
                let right = frame.number(right)?;
                let result = match operation {
                    Bitwise::And => left & right,
                    Bitwise::AndNot { width: 32 } => u64::from(left as u32 & !(right as u32)),
                    Bitwise::AndNot { width: _ } => left & !right,
                    Bitwise::Or => left | right,
                    Bitwise::Xor => left ^ right,
                    Bitwise::ShiftLeft => left.wrapping_shl((right & 63) as u32),
                    Bitwise::ShiftRight => left.wrapping_shr((right & 63) as u32),
                    Bitwise::RotateRight32 => {
                        u64::from((left as u32).rotate_right((right & 31) as u32))
                    }
                    Bitwise::RotateRight64 => left.rotate_right((right & 63) as u32),
                    Bitwise::XorShiftRight { width: 32, amount } => {
                        u64::from(left as u32 ^ ((right as u32) >> amount))
                    }
                    Bitwise::XorShiftRight { width: _, amount } => left ^ (right >> amount),
                };
                frame.core.write(dst, scalar(result))
            }
            Decoded::Core(instruction) => machine_data(instruction, &mut frame.core),
            _ => Err("invalid closed native data instruction".into()),
        }
    }
}

pub(super) fn slice_length(element: Element, width: usize) -> Check<u64> {
    let stride = element
        .bytes()
        .filter(|_| !element.owned())
        .ok_or("native slice element has no copyable layout")?;
    if !width.is_multiple_of(stride) {
        return Err("native slice has a partial element".into());
    }
    Ok((width / stride) as u64)
}

pub(super) fn scalar(value: u64) -> Register {
    Register::Scalar(Linear::constant(i128::from(value)))
}

pub(super) fn contains(outer: &Range<i64>, inner: &Range<i64>) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

pub(super) fn overlaps(a: &Range<i64>, b: &Range<i64>) -> bool {
    !a.is_empty() && !b.is_empty() && a.start < b.end && b.start < a.end
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interprets_both_words_of_a_concrete_product() {
        let text: Vec<_> = [
            0x9b01_7c02_u32, // MUL X2, X0, X1
            0x9bc1_7c03,     // UMULH X3, X0, X1
            0xd420_0000,     // BRK #0
        ]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
        let program = Program {
            functions: vec![],
            entry: Some(0),
            opaque_types: BTreeMap::new(),
            resource_types: Default::default(),
            owned_aggregates: BTreeMap::new(),
            scalar_value_aggregates: Default::default(),
            flat_scalar_records: Default::default(),
            flat_scalar_variants: Default::default(),
            direct_record_fields: Default::default(),
            payload_free_enums: Default::default(),
            checked_integers: BTreeMap::new(),
            buffer_models: Vec::new(),
            proof_lemmas: Vec::new(),
            task_results: Default::default(),
            cancellation_token: None,
            mutex_states: Default::default(),
            mutex_error: None,
            mutex_update: None,
        };
        let mut machine = Interpreter {
            program: &program,
            functions: BTreeMap::new(),
            executed: BTreeSet::new(),
            stack: Stack::new(),
            allocations: BTreeMap::new(),
            heap: BTreeMap::new(),
            budget: MAX_STEPS,
        };
        let mut frame = Frame::new(0, 0, vec![scalar(u64::MAX), scalar(2)], vec![]);
        for instruction in decode(&text, &(0..8), &[], &BTreeMap::new()).unwrap() {
            machine
                .instruction(&mut frame, instruction, &mut Events::new(&[]))
                .unwrap();
        }
        assert_eq!(frame.number(2).unwrap(), u64::MAX - 1);
        assert_eq!(frame.number(3).unwrap(), 1);
    }
}
