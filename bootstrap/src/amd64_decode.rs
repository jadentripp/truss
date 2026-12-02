// Copyright Bret Taylor

//! Decode the x86-64 instructions that the checked amd64 lowering emits.
//!
//! The decoder admits only the forms of the two Truss compilers. An
//! instruction outside that vocabulary is an error, so a verifier never
//! reasons about code it cannot decode exactly.

type Check<T> = Result<T, String>;

pub(crate) const RAX: u8 = 0;
pub(crate) const RCX: u8 = 1;
pub(crate) const RDX: u8 = 2;
pub(crate) const RSP: u8 = 4;
pub(crate) const RBP: u8 = 5;
pub(crate) const RSI: u8 = 6;
pub(crate) const RDI: u8 = 7;

/// A memory operand: `[base + index * scale + displacement]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Memory {
    pub(crate) base: Option<u8>,
    pub(crate) index: Option<(u8, u8)>,
    pub(crate) displacement: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Place {
    Register(u8),
    Memory(Memory),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Source {
    Place(Place),
    Immediate(i64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Binary {
    Add,
    Or,
    And,
    Subtract,
    Xor,
    Compare,
    Test,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Unary {
    Not,
    Negate,
    Increment,
    Decrement,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Shift {
    Left,
    Right,
    ArithmeticRight,
    RotateRight,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Count {
    Immediate(u8),
    Cl,
}

/// One decoded instruction. A `width` is the operand size in bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Move { width: u8, destination: Place, source: Source },
    /// Zero or sign extension from `from` bits into a register of `width` bits.
    Extend { width: u8, from: u8, signed: bool, destination: u8, source: Place },
    LoadAddress { destination: u8, address: Memory },
    /// The address of a text offset, formed relative to the next instruction.
    LoadCodeAddress { destination: u8, target: usize },
    Binary { operation: Binary, width: u8, destination: Place, source: Source },
    Unary { operation: Unary, width: u8, operand: Place },
    /// Unsigned RDX:RAX = RAX * operand.
    Multiply { width: u8, operand: Place },
    /// Truncating signed product into a register.
    SignedMultiply { width: u8, destination: u8, source: Place, immediate: Option<i64> },
    /// RDX:RAX divided by the operand, quotient in RAX and remainder in RDX.
    Divide { width: u8, operand: Place, signed: bool },
    /// CQO: sign-extend RAX into RDX.
    SignExtendAccumulator,
    Shift { operation: Shift, width: u8, operand: Place, count: Count },
    Exchange { width: u8, left: u8, right: Place },
    Push(Source),
    Pop(Place),
    Call(usize),
    /// A call through a register, which reaches a mutex predicate thunk.
    CallRegister(u8),
    /// A call through a code address in memory.
    CallMemory(Memory),
    Jump(usize),
    /// A conditional branch on the low four bits of its opcode.
    Branch { condition: u8, target: usize },
    Set { condition: u8, destination: Place },
    Return,
    Leave,
    Trap,
    /// A no-operation, with the displacement of the long form.
    Nop(i64),
    ClearDirection,
    /// An instruction of the byte count groups of a register leaf.
    Vector(Vector),
    /// REP STOS with elements of `width` bits.
    RepeatStore { width: u8 },
    /// REP MOVS with elements of `width` bits.
    RepeatMove { width: u8 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// The SSE2 instructions that count the bytes of a group equal to a marker.
/// XMM1 holds the marker in every byte and XMM0 the group.
pub(crate) enum Vector {
    /// movd xmm1, r32
    Marker(u8),
    /// punpcklbw xmm1, xmm1
    Unpack,
    /// pshuflw xmm1, xmm1, 0
    ShuffleLow,
    /// pshufd xmm1, xmm1, 0
    ShuffleAll,
    /// movdqu xmm0, [base + index]
    Load { base: u8, index: u8 },
    /// pcmpeqb xmm0, xmm1
    Compare,
    /// pmovmskb eax, xmm0
    Mask,
    /// popcnt eax, eax
    Count,
}

fn decode_vector(bytes: &[u8]) -> Option<(Vector, usize)> {
    Some(match *bytes {
        [0x66, 0x0f, 0x6e, modrm @ 0xc8..=0xcf, ..] => (Vector::Marker(modrm & 7), 4),
        [0x66, 0x41, 0x0f, 0x6e, modrm @ 0xc8..=0xcf, ..] => (Vector::Marker(8 | modrm & 7), 5),
        [0x66, 0x0f, 0x60, 0xc9, ..] => (Vector::Unpack, 4),
        [0xf2, 0x0f, 0x70, 0xc9, 0, ..] => (Vector::ShuffleLow, 5),
        [0x66, 0x0f, 0x70, 0xc9, 0, ..] => (Vector::ShuffleAll, 5),
        [0xf3, 0x0f, 0x6f, 0x04, sib @ 0x00..=0x3f, ..] if sib & 7 != 5 && sib >> 3 != 4 => {
            (Vector::Load { base: sib & 7, index: sib >> 3 }, 5)
        }
        [0xf3, rex @ 0x41..=0x43, 0x0f, 0x6f, 0x04, sib @ 0x00..=0x3f, ..]
            if (sib & 7 != 5 || rex & 1 == 0) && (sib >> 3 != 4 || rex & 2 != 0) && sib & 7 != 5 =>
        {
            (Vector::Load { base: (rex & 1) << 3 | sib & 7, index: (rex & 2) << 2 | sib >> 3 }, 6)
        }
        [0x66, 0x0f, 0x74, 0xc1, ..] => (Vector::Compare, 4),
        [0x66, 0x0f, 0xd7, 0xc0, ..] => (Vector::Mask, 4),
        [0xf3, 0x0f, 0xb8, 0xc0, ..] => (Vector::Count, 4),
        _ => return None,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Instruction {
    pub(crate) kind: Kind,
    pub(crate) length: usize,
}

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Cursor<'_> {
    fn byte(&mut self) -> Check<u8> {
        let byte = *self.bytes.get(self.at).ok_or("truncated amd64 instruction")?;
        self.at += 1;
        Ok(byte)
    }

    fn signed(&mut self, bytes: usize) -> Check<i64> {
        let slice = self
            .bytes
            .get(self.at..self.at + bytes)
            .ok_or("truncated amd64 immediate")?;
        self.at += bytes;
        let mut value = [0; 8];
        value[..bytes].copy_from_slice(slice);
        let shift = 64 - 8 * bytes as u32;
        Ok((i64::from_le_bytes(value) << shift) >> shift)
    }
}

#[derive(Clone, Copy, Default)]
struct Prefix {
    operand16: bool,
    repeat: bool,
    wide: bool,
    register: u8,
    index: u8,
    base: u8,
}

// Decode ModRM and any SIB and displacement. Return the register field and
// the register-or-memory operand.
fn modrm(cursor: &mut Cursor<'_>, prefix: Prefix) -> Check<(u8, Place)> {
    let byte = cursor.byte()?;
    let (mode, register, low) = (byte >> 6, (byte >> 3) & 7, byte & 7);
    let register = register | prefix.register;
    if mode == 3 {
        return Ok((register, Place::Register(low | prefix.base)));
    }
    let (mut base, mut index) = (Some(low | prefix.base), None);
    if low == 4 {
        let sib = cursor.byte()?;
        let (scale, slot, root) = (sib >> 6, ((sib >> 3) & 7) | prefix.index, (sib & 7) | prefix.base);
        if slot != RSP {
            index = Some((slot, 1 << scale));
        }
        base = Some(root);
        if sib & 7 == 5 && mode == 0 {
            return Err("unsupported amd64 absolute address".into());
        }
    } else if low == 5 && mode == 0 {
        return Err("unsupported amd64 RIP-relative operand".into());
    }
    let displacement = match mode {
        0 => 0,
        1 => cursor.signed(1)?,
        _ => cursor.signed(4)?,
    };
    if base.is_none() && index.is_none() {
        return Err("unsupported amd64 absolute address".into());
    }
    Ok((register, Place::Memory(Memory { base, index, displacement })))
}

fn memory(place: Place) -> Check<Memory> {
    match place {
        Place::Memory(memory) => Ok(memory),
        Place::Register(_) => Err("amd64 instruction requires a memory operand".into()),
    }
}

fn target(pc: usize, length: usize, displacement: i64, limit: usize) -> Check<usize> {
    let next = i64::try_from(pc + length).map_err(|_| "amd64 text exceeds its address range")?;
    usize::try_from(next + displacement)
        .ok()
        .filter(|&target| target <= limit)
        .ok_or_else(|| "amd64 branch leaves the linked text".into())
}

const GROUP_ONE: [Binary; 8] = [
    Binary::Add,
    Binary::Or,
    Binary::Add, // ADC is outside the vocabulary.
    Binary::Subtract,
    Binary::And,
    Binary::Subtract,
    Binary::Xor,
    Binary::Compare,
];

/// Decode the instruction at `pc` in `text`. Branch targets are text offsets.
pub(crate) fn decode(text: &[u8], pc: usize) -> Check<Instruction> {
    let mut cursor = Cursor { bytes: text.get(pc..).ok_or("amd64 pc leaves the text")?, at: 0 };
    if let Some((vector, length)) = decode_vector(cursor.bytes) {
        return Ok(Instruction { kind: Kind::Vector(vector), length });
    }
    let mut prefix = Prefix::default();
    let mut opcode = cursor.byte()?;
    loop {
        match opcode {
            0x66 => prefix.operand16 = true,
            0xf3 => prefix.repeat = true,
            _ => break,
        }
        opcode = cursor.byte()?;
    }
    if opcode & 0xf0 == 0x40 {
        prefix.wide = opcode & 8 != 0;
        prefix.register = (opcode & 4) << 1;
        prefix.index = (opcode & 2) << 2;
        prefix.base = (opcode & 1) << 3;
        opcode = cursor.byte()?;
    }
    let width = if prefix.wide {
        64
    } else if prefix.operand16 {
        16
    } else {
        32
    };
    let immediate_bytes = if width == 16 { 2 } else { 4 };
    let unsupported = || format!("unsupported amd64 opcode {opcode:#04x} at text offset {pc:#x}");

    let kind = match opcode {
        // Binary operations between a register and a register or memory operand.
        0x00..=0x3b if opcode & 7 <= 3 && !matches!(opcode >> 3, 2 | 3) => {
            let operation = GROUP_ONE[usize::from(opcode >> 3)];
            let width = if opcode & 1 == 0 { 8 } else { width };
            let (register, place) = modrm(&mut cursor, prefix)?;
            let (destination, source) = if opcode & 2 == 0 {
                (place, Source::Place(Place::Register(register)))
            } else {
                (Place::Register(register), Source::Place(place))
            };
            Kind::Binary { operation, width, destination, source }
        }
        // The short forms with the accumulator and an immediate.
        0x00..=0x3d if matches!(opcode & 7, 4 | 5) && !matches!(opcode >> 3, 2 | 3) => {
            let width = if opcode & 1 == 0 { 8 } else { width };
            let immediate = cursor.signed(if opcode & 1 == 0 { 1 } else { immediate_bytes })?;
            Kind::Binary {
                operation: GROUP_ONE[usize::from(opcode >> 3)],
                width,
                destination: Place::Register(RAX),
                source: Source::Immediate(immediate),
            }
        }
        0xa8 | 0xa9 => {
            let width = if opcode == 0xa8 { 8 } else { width };
            let immediate = cursor.signed(if opcode == 0xa8 { 1 } else { immediate_bytes })?;
            Kind::Binary {
                operation: Binary::Test,
                width,
                destination: Place::Register(RAX),
                source: Source::Immediate(immediate),
            }
        }
        0x50..=0x57 => Kind::Push(Source::Place(Place::Register((opcode & 7) | prefix.base))),
        0x58..=0x5f => Kind::Pop(Place::Register((opcode & 7) | prefix.base)),
        0x63 if prefix.wide => {
            let (register, source) = modrm(&mut cursor, prefix)?;
            Kind::Extend { width: 64, from: 32, signed: true, destination: register, source }
        }
        0x69 | 0x6b => {
            let (register, source) = modrm(&mut cursor, prefix)?;
            let immediate = cursor.signed(if opcode == 0x6b { 1 } else { immediate_bytes })?;
            Kind::SignedMultiply { width, destination: register, source, immediate: Some(immediate) }
        }
        0x70..=0x7f => {
            let displacement = cursor.signed(1)?;
            Kind::Branch { condition: opcode & 15, target: target(pc, cursor.at, displacement, text.len())? }
        }
        0x80 | 0x81 | 0x83 => {
            let width = if opcode == 0x80 { 8 } else { width };
            let (register, destination) = modrm(&mut cursor, prefix)?;
            if matches!(register & 7, 2 | 3) {
                return Err(unsupported());
            }
            let immediate = cursor.signed(if opcode == 0x81 { immediate_bytes } else { 1 })?;
            Kind::Binary {
                operation: GROUP_ONE[usize::from(register & 7)],
                width,
                destination,
                source: Source::Immediate(immediate),
            }
        }
        0x84 | 0x85 => {
            let (register, destination) = modrm(&mut cursor, prefix)?;
            Kind::Binary {
                operation: Binary::Test,
                width: if opcode == 0x84 { 8 } else { width },
                destination,
                source: Source::Place(Place::Register(register)),
            }
        }
        0x86 | 0x87 => {
            let (register, right) = modrm(&mut cursor, prefix)?;
            Kind::Exchange { width: if opcode == 0x86 { 8 } else { width }, left: register, right }
        }
        0x88 | 0x89 => {
            let (register, destination) = modrm(&mut cursor, prefix)?;
            Kind::Move {
                width: if opcode == 0x88 { 8 } else { width },
                destination,
                source: Source::Place(Place::Register(register)),
            }
        }
        0x8a | 0x8b => {
            let (register, source) = modrm(&mut cursor, prefix)?;
            Kind::Move {
                width: if opcode == 0x8a { 8 } else { width },
                destination: Place::Register(register),
                source: Source::Place(source),
            }
        }
        // lea register, [rip + rel32] names the private thunk of a callback.
        0x8d if cursor.bytes.get(cursor.at).is_some_and(|byte| byte & 0xc7 == 0x05) => {
            let destination = ((cursor.byte()? >> 3) & 7) | prefix.register;
            let displacement = cursor.signed(4)?;
            Kind::LoadCodeAddress {
                destination,
                target: target(pc, cursor.at, displacement, text.len())?,
            }
        }
        0x8d => {
            let (register, place) = modrm(&mut cursor, prefix)?;
            Kind::LoadAddress { destination: register, address: memory(place)? }
        }
        0x90 => Kind::Nop(0),
        0x91..=0x97 => Kind::Exchange {
            width,
            left: RAX,
            right: Place::Register((opcode & 7) | prefix.base),
        },
        0x99 if prefix.wide => Kind::SignExtendAccumulator,
        0xa4 | 0xa5 if prefix.repeat => {
            Kind::RepeatMove { width: if opcode == 0xa4 { 8 } else { width } }
        }
        0xaa | 0xab if prefix.repeat => {
            Kind::RepeatStore { width: if opcode == 0xaa { 8 } else { width } }
        }
        0xb8..=0xbf => {
            let value = cursor.signed(if prefix.wide { 8 } else { immediate_bytes })?;
            // A 32-bit move zero-extends its immediate.
            let value = if prefix.wide { value } else { value & 0xffff_ffff };
            Kind::Move {
                width,
                destination: Place::Register((opcode & 7) | prefix.base),
                source: Source::Immediate(value),
            }
        }
        0xc0 | 0xc1 | 0xd1 | 0xd3 => {
            let (register, operand) = modrm(&mut cursor, prefix)?;
            let operation = match register & 7 {
                1 => Shift::RotateRight,
                4 => Shift::Left,
                5 => Shift::Right,
                7 => Shift::ArithmeticRight,
                _ => return Err(unsupported()),
            };
            let count = match opcode {
                0xd1 => Count::Immediate(1),
                0xd3 => Count::Cl,
                _ => Count::Immediate(cursor.byte()?),
            };
            Kind::Shift { operation, width: if opcode == 0xc0 { 8 } else { width }, operand, count }
        }
        0xc3 => Kind::Return,
        0xc6 | 0xc7 => {
            let (register, destination) = modrm(&mut cursor, prefix)?;
            if register & 7 != 0 {
                return Err(unsupported());
            }
            let (width, bytes) = if opcode == 0xc6 { (8, 1) } else { (width, immediate_bytes) };
            Kind::Move { width, destination, source: Source::Immediate(cursor.signed(bytes)?) }
        }
        0xc9 => Kind::Leave,
        0xe8 => {
            let displacement = cursor.signed(4)?;
            Kind::Call(target(pc, cursor.at, displacement, text.len())?)
        }
        0xe9 | 0xeb => {
            let displacement = cursor.signed(if opcode == 0xe9 { 4 } else { 1 })?;
            Kind::Jump(target(pc, cursor.at, displacement, text.len())?)
        }
        0xf6 | 0xf7 => {
            let width = if opcode == 0xf6 { 8 } else { width };
            let (register, operand) = modrm(&mut cursor, prefix)?;
            match register & 7 {
                0 => Kind::Binary {
                    operation: Binary::Test,
                    width,
                    destination: operand,
                    source: Source::Immediate(
                        cursor.signed(if opcode == 0xf6 { 1 } else { immediate_bytes })?,
                    ),
                },
                2 => Kind::Unary { operation: Unary::Not, width, operand },
                3 => Kind::Unary { operation: Unary::Negate, width, operand },
                4 => Kind::Multiply { width, operand },
                6 => Kind::Divide { width, operand, signed: false },
                7 => Kind::Divide { width, operand, signed: true },
                _ => return Err(unsupported()),
            }
        }
        0xfc => Kind::ClearDirection,
        0xfe | 0xff => {
            let (register, operand) = modrm(&mut cursor, prefix)?;
            let width = if opcode == 0xfe { 8 } else { width };
            match register & 7 {
                0 => Kind::Unary { operation: Unary::Increment, width, operand },
                1 => Kind::Unary { operation: Unary::Decrement, width, operand },
                2 if opcode == 0xff => match operand {
                    Place::Register(register) => Kind::CallRegister(register),
                    Place::Memory(memory) => Kind::CallMemory(memory),
                },
                6 if opcode == 0xff => Kind::Push(Source::Place(operand)),
                _ => return Err(unsupported()),
            }
        }
        0x0f => {
            let second = cursor.byte()?;
            match second {
                0x0b => Kind::Trap,
                0x1f => {
                    let (_, place) = modrm(&mut cursor, prefix)?;
                    Kind::Nop(match place {
                        Place::Memory(memory) => memory.displacement,
                        Place::Register(_) => 0,
                    })
                }
                0x80..=0x8f => {
                    let displacement = cursor.signed(4)?;
                    Kind::Branch {
                        condition: second & 15,
                        target: target(pc, cursor.at, displacement, text.len())?,
                    }
                }
                0x90..=0x9f => {
                    let (_, destination) = modrm(&mut cursor, prefix)?;
                    Kind::Set { condition: second & 15, destination }
                }
                0xaf => {
                    let (register, source) = modrm(&mut cursor, prefix)?;
                    Kind::SignedMultiply { width, destination: register, source, immediate: None }
                }
                0xb6 | 0xb7 | 0xbe | 0xbf => {
                    let (register, source) = modrm(&mut cursor, prefix)?;
                    Kind::Extend {
                        width,
                        from: if second & 1 == 0 { 8 } else { 16 },
                        signed: second & 8 != 0,
                        destination: register,
                        source,
                    }
                }
                _ => return Err(format!("unsupported amd64 opcode 0x0f {second:#04x} at text offset {pc:#x}")),
            }
        }
        _ => return Err(unsupported()),
    };
    Ok(Instruction { kind, length: cursor.at })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn one(bytes: &[u8]) -> Kind {
        let instruction = decode(bytes, 0).unwrap();
        assert_eq!(instruction.length, bytes.len(), "{bytes:02x?}");
        instruction.kind
    }

    fn frame(displacement: i64) -> Place {
        Place::Memory(Memory { base: Some(RBP), index: None, displacement })
    }

    #[test]
    fn decodes_the_stack_machine_templates() {
        assert_eq!(
            one(&[0x48, 0x83, 0xec, 8]),
            Kind::Binary {
                operation: Binary::Subtract,
                width: 64,
                destination: Place::Register(RSP),
                source: Source::Immediate(8),
            }
        );
        assert_eq!(one(&[0x50]), Kind::Push(Source::Place(Place::Register(RAX))));
        assert_eq!(one(&[0x41, 0x58]), Kind::Pop(Place::Register(8)));
        assert_eq!(
            one(&[0x48, 0x8b, 0x85, 0xf8, 0xff, 0xff, 0xff]),
            Kind::Move { width: 64, destination: Place::Register(RAX), source: Source::Place(frame(-8)) }
        );
        assert_eq!(
            one(&[0x48, 0xb8, 1, 2, 3, 4, 5, 6, 7, 8]),
            Kind::Move {
                width: 64,
                destination: Place::Register(RAX),
                source: Source::Immediate(0x0807_0605_0403_0201),
            }
        );
        assert_eq!(
            one(&[0x48, 0x8b, 0x04, 0xc8]),
            Kind::Move {
                width: 64,
                destination: Place::Register(RAX),
                source: Source::Place(Place::Memory(Memory {
                    base: Some(RAX),
                    index: Some((RCX, 8)),
                    displacement: 0,
                })),
            }
        );
        assert_eq!(
            one(&[0x48, 0x8b, 0x84, 0x24, 0x10, 0, 0, 0]),
            Kind::Move {
                width: 64,
                destination: Place::Register(RAX),
                source: Source::Place(Place::Memory(Memory {
                    base: Some(RSP),
                    index: None,
                    displacement: 16,
                })),
            }
        );
        assert_eq!(
            one(&[0x0f, 0xb6, 0xc0]),
            Kind::Extend { width: 32, from: 8, signed: false, destination: RAX, source: Place::Register(RAX) }
        );
        assert_eq!(one(&[0x0f, 0x94, 0xc0]), Kind::Set { condition: 4, destination: Place::Register(RAX) });
        assert_eq!(one(&[0x48, 0xf7, 0xe1]), Kind::Multiply { width: 64, operand: Place::Register(RCX) });
        assert_eq!(one(&[0xf3, 0x48, 0xab]), Kind::RepeatStore { width: 64 });
        assert_eq!(one(&[0xf3, 0xa4]), Kind::RepeatMove { width: 8 });
        assert_eq!(one(&[0x0f, 0x1f, 0x80, 0x52, 0x54, 0, 0]), Kind::Nop(0x5452));
        assert_eq!(one(&[0xc9]), Kind::Leave);
        assert_eq!(one(&[0x0f, 0x0b]), Kind::Trap);
    }

    #[test]
    fn resolves_branch_targets_and_rejects_other_code() {
        let text = [0x73, 0x02, 0x0f, 0x0b, 0xe8, 0xf7, 0xff, 0xff, 0xff, 0xc3];
        assert_eq!(decode(&text, 0).unwrap().kind, Kind::Branch { condition: 3, target: 4 });
        assert_eq!(decode(&text, 4).unwrap().kind, Kind::Call(0));
        assert!(decode(&[0xe9, 0x10, 0, 0, 0], 0).is_err()); // Leaves the text.
        assert!(decode(&[0x0f, 0x05], 0).is_err()); // syscall
        assert!(decode(&[0x48, 0x8b, 0x05, 0, 0, 0, 0], 0).is_err()); // RIP-relative
        assert!(decode(&[0x48], 0).is_err());
    }

    // Sweep the text of a self-hosted image and print each instruction start.
    // Compare the output with the system disassembler:
    //
    //   TRUSS_AMD64_SWEEP=image cargo test --bin truss sweep -- --ignored --nocapture
    #[test]
    #[ignore = "needs TRUSS_AMD64_SWEEP to name a self-hosted x86-64 image"]
    fn sweep_prints_every_instruction_start() {
        let path = std::env::var("TRUSS_AMD64_SWEEP").unwrap();
        let image = std::fs::read(path).unwrap();
        let size = u64::from_le_bytes(image[216..224].try_into().unwrap()) as usize;
        let text = &image[4096..4096 + size];
        let end = std::env::var("TRUSS_AMD64_SWEEP_END")
            .map(|end| end.parse().unwrap())
            .unwrap_or(size);
        let mut pc = 0;
        while pc < end {
            println!("{pc:#x}");
            pc += decode(text, pc).unwrap_or_else(|error| panic!("{error}")).length;
        }
    }
}

/// Whether control that reaches this offset traps at once. Text is immutable,
/// so a branch to such an offset traps wherever the offset lies.
/// RBX and R12 through R15, which every convention of the image preserves.
pub(crate) const PRESERVED: [u8; 5] = [3, 12, 13, 14, 15];

pub(crate) fn traps_at(text: &[u8], at: usize) -> bool {
    text.get(at..at.saturating_add(2)) == Some(&[0x0f, 0x0b])
}
