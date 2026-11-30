// Copyright Bret Taylor

//! Host ABI projection for x86-64 macOS.
//!
//! A host operation is a SysV call to its adapter, which receives the
//! flattened Truss argument words and performs the checks that the ARM64
//! macOS lowering emits inline.

use super::{CallTarget, Expr, Import, Ty, VALUE_REGISTERS, Writer};
use crate::darwin_amd64;

// RDI, RSI, RDX, RCX, R8, R9.
const REGISTERS: [u8; 6] = [7, 6, 2, 1, 8, 9];

impl Writer<'_> {
    // mov between a register and the 64-bit word at [rsp + 8 * word].
    fn staged_word(&mut self, opcode: u8, register: u8, word: usize) {
        self.emit(&[
            0x48 | ((register >> 3) << 2),
            opcode,
            0x84 | ((register & 7) << 3),
            0x24,
        ]);
        self.emit(&(8 * word as u32).to_le_bytes());
    }

    pub(super) fn darwin_external_call(
        &mut self,
        import: Import,
        args: &[Expr],
        depth: usize,
    ) -> Result<(), String> {
        let abi = import
            .external_abi()
            .ok_or("invalid native external import")?;
        if !darwin_amd64::supported(import) {
            return Err(format!(
                "host operation {} has no x86-64 macOS binding",
                import.name()
            ));
        }
        let words: usize = abi.params.iter().map(|ty| ty.words()).sum();
        if args.len() != abi.params.len()
            || args
                .iter()
                .zip(abi.params)
                .any(|(arg, ty)| arg.ty.words() != ty.words())
            || abi.result.words() > 2
        {
            return Err(format!("unsupported x86-64 macOS ABI for {}", import.name()));
        }

        // The frame holds outgoing stack arguments below the staged words, so
        // nested argument evaluation can use the call registers freely.
        let outgoing = words.saturating_sub(REGISTERS.len());
        let base = outgoing.next_multiple_of(2);
        let frame = 8 * (base + words).next_multiple_of(2);
        self.adjust_stack(0xec, frame);
        let mut word = base;
        for arg in args {
            self.value(arg, depth)?;
            for &register in &VALUE_REGISTERS[..arg.ty.words()] {
                self.staged_word(0x89, register, word);
                word += 1;
            }
        }
        for slot in REGISTERS.len()..words {
            self.staged_word(0x8b, 0, base + slot);
            self.staged_word(0x89, 0, slot - REGISTERS.len());
        }
        for (slot, &register) in REGISTERS.iter().enumerate().take(words) {
            self.staged_word(0x8b, register, base + slot);
        }
        self.linked_call(CallTarget::Foreign(import));
        // The SysV ABI leaves the bits above a narrow result undefined.
        match abi.result {
            Ty::Unsigned(bits) => self.truncate(bits),
            Ty::Signed(bits) => self.sign_extend(0, 0, bits),
            Ty::Bool => self.truncate(8),
            _ => (),
        }
        self.adjust_stack(0xc4, frame);
        Ok(())
    }
}
