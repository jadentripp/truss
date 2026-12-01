// Copyright Bret Taylor

//! A narrow, independent frame analysis for native stdout scopes of the
//! x86-64 stack lowering.
//!
//! A checked local body restores the incoming RBP and RSP on every returning
//! path, returns through its incoming return address, and writes only below
//! its saved frame pointer. Direct callees must likewise preserve that
//! boundary and their caller's RBP and RSP. The analysis assumes sufficient
//! aligned, nonwrapping writable stack and terminating traps.

use std::ops::Range;

use super::Check;
use crate::amd64_decode::{
    Binary, Instruction, Kind, Memory, Place, RAX, RBP, RCX, RDI, RSI, RSP, Source, Vector,
};

// Offsets are relative to the stack pointer at entry, where the return
// address occupies the eight bytes at zero.
const SAVED_FRAME: i64 = -8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Frame {
    sp: i64,
    // Whether the incoming frame pointer is saved beneath the return address.
    saved: bool,
    frame_pointer: Option<i64>,
    // Registers that hold an address in the local frame.
    aliases: [Option<i64>; 16],
    // A constant element count in RCX for a repeated store.
    count: Option<i64>,
}

impl Frame {
    const ENTRY: Self = Self {
        sp: 0,
        saved: false,
        frame_pointer: None,
        aliases: [None; 16],
        count: None,
    };

    fn address(&self, register: u8) -> Option<i64> {
        match register {
            RSP => Some(self.sp),
            RBP => self.frame_pointer,
            _ => self.aliases[usize::from(register)],
        }
    }

    fn set_register(&mut self, register: u8, alias: Option<i64>) -> Check<()> {
        if matches!(register, RSP | RBP) {
            return Err("unrecognized write to the stack or frame pointer".into());
        }
        self.aliases[usize::from(register)] = alias;
        if register == RCX {
            self.count = None;
        }
        Ok(())
    }

    fn set_sp(&mut self, sp: i64) -> Check<()> {
        let limit = if self.saved { SAVED_FRAME } else { 0 };
        if sp > limit || sp % 8 != 0 {
            return Err("stack adjustment crosses the local frame or breaks alignment".into());
        }
        self.sp = sp;
        Ok(())
    }

    // The frame offset of a memory operand with a known local base.
    fn local(&self, memory: Memory) -> Option<i64> {
        if memory.index.is_some() {
            return None;
        }
        self.address(memory.base?)?.checked_add(memory.displacement)
    }

    fn store(&self, first: Option<i64>, size: i64) -> Check<()> {
        let first = first.ok_or("store base is outside the local stack model")?;
        let last = first.checked_add(size).ok_or("stack access overflows")?;
        let limit = if self.saved { SAVED_FRAME } else { 0 };
        if first < self.sp || last > limit {
            return Err("store crosses the current local frame or its saved frame pointer".into());
        }
        Ok(())
    }

    fn load(&self, memory: Memory) -> Check<()> {
        // A load through the frame pointer must stay in the model. Any other
        // load cannot change the frame.
        if memory.base == Some(RBP) && self.frame_pointer.is_none() {
            return Err("frame-pointer base is outside the local stack model".into());
        }
        Ok(())
    }

    fn join(&mut self, other: Self) -> Check<bool> {
        if self.sp != other.sp
            || self.saved != other.saved
            || self.frame_pointer != other.frame_pointer
        {
            return Err("incompatible stack shapes at a native branch join".into());
        }
        let mut changed = false;
        for (known, incoming) in self.aliases.iter_mut().zip(other.aliases) {
            if known.is_some() && *known != incoming {
                *known = None;
                changed = true;
            }
        }
        if self.count.is_some() && self.count != other.count {
            self.count = None;
            changed = true;
        }
        Ok(changed)
    }
}

/// Check one function's frame discipline and return the offsets of its calls.
pub(crate) fn check(text: &[u8], range: Range<usize>) -> Check<Vec<usize>> {
    let instructions = crate::verify_image::amd64::decode_function(text, &range)?;
    let index: std::collections::BTreeMap<_, _> = instructions
        .iter()
        .enumerate()
        .map(|(index, &(at, _))| (at, index))
        .collect();
    let target = |target: usize| {
        index
            .get(&target)
            .copied()
            .ok_or("branch leaves its return-frame body")
    };
    let mut pending = vec![(0, Frame::ENTRY)];
    let mut seen = vec![None::<Frame>; instructions.len()];
    let mut calls = Vec::new();
    while let Some((pc, mut frame)) = pending.pop() {
        let slot = seen
            .get_mut(pc)
            .ok_or("execution leaves its return-frame body")?;
        if let Some(prior) = slot {
            if !prior.join(frame)? {
                continue;
            }
            frame = *prior;
        } else {
            *slot = Some(frame);
        }
        let (at, Instruction { kind, .. }) = instructions[pc];
        let mut next = true;
        match kind {
            Kind::Return => {
                if frame.sp != 0 || frame.saved || frame.frame_pointer.is_some() {
                    return Err("return does not restore the entry RSP and frame pointer".into());
                }
                next = false;
            }
            Kind::Trap => next = false,
            Kind::Nop(_) | Kind::ClearDirection => {}
            // A group reads a borrowed slice and writes XMM registers or RAX.
            Kind::Vector(Vector::Mask | Vector::Count) => frame.set_register(RAX, None)?,
            Kind::Vector(_) => {}
            Kind::Jump(destination) => {
                pending.push((target(destination)?, frame));
                next = false;
            }
            Kind::Branch { target: destination, .. } => pending.push((target(destination)?, frame)),
            Kind::Call(_) => {
                if (frame.sp + 8) % 16 != 0 {
                    return Err("misaligned direct-call frame boundary".into());
                }
                frame.aliases = [None; 16];
                frame.count = None;
                calls.push(at);
            }
            Kind::CallRegister(_) | Kind::CallMemory(_) | Kind::LoadCodeAddress { .. } => {
                return Err("indirect transfer is outside the local stack model".into());
            }
            // The canonical save and frame pointer.
            Kind::Push(Source::Place(Place::Register(RBP))) => {
                if frame.sp != 0 || frame.saved {
                    return Err("canonical save is not at the incoming frame state".into());
                }
                frame.saved = true;
                frame.sp = SAVED_FRAME;
            }
            Kind::Move {
                width: 64,
                destination: Place::Register(RBP),
                source: Source::Place(Place::Register(RSP)),
            } => {
                if !frame.saved || frame.sp != SAVED_FRAME || frame.frame_pointer.is_some() {
                    return Err("frame pointer is not established at its saved slot".into());
                }
                frame.frame_pointer = Some(SAVED_FRAME);
            }
            Kind::Leave => {
                if !frame.saved || frame.frame_pointer != Some(SAVED_FRAME) {
                    return Err("canonical restore does not use the incoming saved frame".into());
                }
                frame = Frame {
                    aliases: frame.aliases,
                    count: frame.count,
                    ..Frame::ENTRY
                };
            }
            Kind::Push(source) => {
                if let Source::Place(Place::Memory(memory)) = source {
                    frame.load(memory)?;
                }
                frame.set_sp(frame.sp - 8)?;
            }
            Kind::Pop(place) => {
                if frame.sp >= if frame.saved { SAVED_FRAME } else { 0 } {
                    return Err("pop crosses the local frame".into());
                }
                match place {
                    Place::Register(register) => frame.set_register(register, None)?,
                    Place::Memory(memory) => frame.store(frame.local(memory), 8)?,
                }
                frame.set_sp(frame.sp + 8)?;
            }
            Kind::Binary {
                operation: operation @ (Binary::Add | Binary::Subtract),
                width: 64,
                destination: Place::Register(RSP),
                source: Source::Immediate(amount),
            } => {
                let amount = if operation == Binary::Add { amount } else { -amount };
                frame.set_sp(frame.sp.checked_add(amount).ok_or("stack adjustment overflows")?)?;
            }
            Kind::LoadAddress { destination, address } => {
                let alias = frame.local(address);
                frame.set_register(destination, alias)?;
            }
            Kind::Move { width, destination, source } => {
                if let Source::Place(Place::Memory(memory)) = source {
                    frame.load(memory)?;
                }
                match destination {
                    Place::Register(register) => {
                        let alias = match source {
                            Source::Place(Place::Register(from)) if width == 64 && from != RSP => {
                                frame.address(from)
                            }
                            _ => None,
                        };
                        frame.set_register(register, alias)?;
                        if let (RCX, Source::Immediate(count)) = (register, source) {
                            frame.count = Some(count);
                        }
                    }
                    Place::Memory(memory) => frame.store(frame.local(memory), i64::from(width / 8))?,
                }
            }
            Kind::RepeatStore { width } | Kind::RepeatMove { width } => {
                let count = frame.count.ok_or("repeated store has an unknown extent")?;
                let extent = count
                    .checked_mul(i64::from(width / 8))
                    .filter(|extent| *extent >= 0)
                    .ok_or("repeated store extent overflows")?;
                if extent != 0 {
                    frame.store(frame.address(RDI), extent)?;
                }
                frame.set_register(RDI, None)?;
                frame.set_register(RCX, None)?;
                if matches!(kind, Kind::RepeatMove { .. }) {
                    frame.set_register(RSI, None)?;
                }
            }
            Kind::Binary { operation, width, destination: place, source } => {
                if let Source::Place(Place::Memory(memory)) = source {
                    frame.load(memory)?;
                }
                let writes = !matches!(operation, Binary::Compare | Binary::Test);
                match place {
                    Place::Register(register) if writes => {
                        // A constant adjustment keeps a local address local.
                        let alias = match (operation, source, frame.address(register)) {
                            (Binary::Add, Source::Immediate(amount), Some(address)) if width == 64 => {
                                address.checked_add(amount)
                            }
                            (Binary::Subtract, Source::Immediate(amount), Some(address)) if width == 64 => {
                                address.checked_sub(amount)
                            }
                            _ => None,
                        };
                        frame.set_register(register, alias)?;
                    }
                    Place::Memory(memory) if writes => {
                        frame.store(frame.local(memory), i64::from(width / 8))?
                    }
                    Place::Memory(memory) => frame.load(memory)?,
                    Place::Register(_) => {}
                }
            }
            Kind::Unary { width, operand, .. } | Kind::Shift { width, operand, .. } => match operand {
                Place::Register(register) => frame.set_register(register, None)?,
                Place::Memory(memory) => frame.store(frame.local(memory), i64::from(width / 8))?,
            },
            Kind::Set { destination: place, .. } => match place {
                Place::Register(register) => frame.set_register(register, None)?,
                Place::Memory(memory) => frame.store(frame.local(memory), 1)?,
            },
            Kind::Extend { destination, source, .. } => {
                if let Place::Memory(memory) = source {
                    frame.load(memory)?;
                }
                frame.set_register(destination, None)?;
            }
            Kind::SignedMultiply { destination, source, .. } => {
                if let Place::Memory(memory) = source {
                    frame.load(memory)?;
                }
                frame.set_register(destination, None)?;
            }
            Kind::Multiply { operand, .. } | Kind::Divide { operand, .. } => {
                if let Place::Memory(memory) = operand {
                    frame.load(memory)?;
                }
                frame.set_register(crate::amd64_decode::RAX, None)?;
                frame.set_register(crate::amd64_decode::RDX, None)?;
            }
            Kind::SignExtendAccumulator => frame.set_register(crate::amd64_decode::RDX, None)?,
            Kind::Exchange { width, left, right } => {
                frame.set_register(left, None)?;
                match right {
                    Place::Register(register) => frame.set_register(register, None)?,
                    Place::Memory(memory) => frame.store(frame.local(memory), i64::from(width / 8))?,
                }
            }
        }
        if next {
            pending.push((pc + 1, frame));
        }
    }
    Ok(calls)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frame_checks_reject_stores_at_or_above_the_saved_frame_pointer() {
        // push rbp; mov rbp, rsp; sub rsp, 16; <store>; leave; ret
        let body = |store: &[u8]| {
            [&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x10][..], store, &[0xc9, 0xc3]].concat()
        };
        for (store, valid) in [
            (&[0x48, 0x89, 0x45, 0xf8][..], true),  // mov [rbp - 8], rax
            (&[0x48, 0x89, 0x04, 0x24][..], true),  // mov [rsp], rax
            (&[0x48, 0x89, 0x45, 0x00][..], false), // mov [rbp], rax
            (&[0x48, 0x89, 0x45, 0x08][..], false), // mov [rbp + 8], rax
            (&[0x48, 0x89, 0x01][..], false),       // mov [rcx], rax
            (&[0x48, 0x83, 0xc4, 0x20][..], false), // add rsp, 32
        ] {
            let text = body(store);
            assert_eq!(check(&text, 0..text.len()).is_ok(), valid, "{store:02x?}");
        }
        // A return that skips the restore leaves the frame pointer saved.
        let text = [0x55, 0x48, 0x89, 0xe5, 0xc3];
        assert!(check(&text, 0..text.len()).is_err());
    }

    #[test]
    fn frame_checks_report_aligned_direct_calls() {
        // push rbp; mov rbp, rsp; call +0; leave; ret
        let text = [0x55, 0x48, 0x89, 0xe5, 0xe8, 0, 0, 0, 0, 0xc9, 0xc3];
        assert_eq!(check(&text, 0..text.len()), Ok(vec![4]));
        // sub rsp, 8 before the call misaligns it.
        let text = [0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x08, 0xe8, 0, 0, 0, 0, 0xc9, 0xc3];
        assert!(check(&text, 0..text.len()).is_err());
    }
}
