// Copyright Bret Taylor

//! Host ABI projection for x86-64 macOS.
//!
//! A host operation is a SysV call. Its checked ABI flattens each Truss
//! argument into C argument words exactly as the ARM64 macOS lowering does,
//! so one audited description serves both Apple architectures.

use super::{CallTarget, Expr, Import, Ty, VALUE_REGISTERS, Writer};
use crate::{darwin_amd64, host::Projection};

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
        let checked_path = import.checked_path();
        let operation = checked_path.map_or(import, |(operation, _)| operation);
        if !darwin_amd64::supported(operation) {
            return Err(format!(
                "host operation {} has no x86-64 macOS binding",
                import.name()
            ));
        }
        if args.len() != abi.params.len()
            || args
                .iter()
                .zip(abi.params)
                .any(|(arg, ty)| arg.ty.words() != ty.words())
            || abi.result.words() > 2
        {
            return Err(format!("unsupported x86-64 macOS ABI for {}", import.name()));
        }

        // Plan the C argument words. Each entry names a staged Truss word.
        enum Check {
            CString,
            Extent(usize),
        }
        let mut c_words = Vec::new();
        let mut checks = Vec::new();
        let mut staged = 0;
        for (index, arg) in args.iter().enumerate() {
            let words = arg.ty.words();
            let projection = abi
                .projections
                .iter()
                .find_map(|&(parameter, projection)| (index == parameter).then_some(projection));
            match projection {
                Some(Projection::CString) if words == 2 => {
                    checks.push((staged, Check::CString));
                    c_words.push(staged);
                }
                Some(Projection::FixedSlice(count)) if words == 2 => {
                    checks.push((staged, Check::Extent(count)));
                    c_words.push(staged);
                }
                Some(Projection::ExactSliceExtent(count)) if words == 2 => {
                    checks.push((staged, Check::Extent(count)));
                    c_words.extend([staged, staged + 1]);
                }
                // A variadic word follows the named arguments. SysV passes it
                // in the next integer register, where ARM64 macOS uses the stack.
                Some(Projection::VariadicWord) if words == 1 && index + 1 == args.len() => {
                    c_words.push(staged);
                }
                None => c_words.extend(staged..staged + words),
                Some(_) => {
                    return Err(format!("unsupported x86-64 macOS ABI for {}", import.name()));
                }
            }
            staged += words;
        }

        // The frame holds outgoing stack arguments below the staged words.
        let outgoing = c_words.len().saturating_sub(REGISTERS.len());
        let base = outgoing.next_multiple_of(2);
        let frame = 8 * (base + staged).next_multiple_of(2);
        self.adjust_stack(0xec, frame);
        let mut word = base;
        for arg in args {
            self.value(arg, depth)?;
            for &register in &VALUE_REGISTERS[..arg.ty.words()] {
                self.staged_word(0x89, register, word);
                word += 1;
            }
        }

        let mut invalid = Vec::new();
        let mut reject = |writer: &mut Self, code: u8| {
            if checked_path.is_some() {
                invalid.push(writer.branch(&[0x0f, code]));
            } else {
                writer.trap_if(code);
            }
        };
        for (word, check) in checks {
            self.staged_word(0x8b, 0, base + word + 1); // rax = extent
            match check {
                Check::CString => {
                    self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
                    reject(self, 0x84); // An empty slice has no terminator.
                    self.staged_word(0x8b, 1, base + word); // rcx = bytes
                    self.emit(&[0x80, 0x7c, 0x01, 0xff, 0x00]); // cmp byte [rcx + rax - 1], 0
                    reject(self, 0x85);
                }
                Check::Extent(count) => {
                    let count = i32::try_from(count).map_err(|_| "invalid host ABI extent")?;
                    self.emit(&[0x48, 0x3d]); // cmp rax, imm32
                    self.emit(&count.to_le_bytes());
                    self.trap_if(0x85);
                }
            }
        }
        for (slot, &word) in c_words.iter().enumerate().skip(REGISTERS.len()) {
            self.staged_word(0x8b, 0, base + word);
            self.staged_word(0x89, 0, slot - REGISTERS.len());
        }
        for (&register, &word) in REGISTERS.iter().zip(&c_words) {
            self.staged_word(0x8b, register, base + word);
        }
        self.emit(&[0x31, 0xc0]); // xor eax, eax (no vector arguments)
        self.linked_call(CallTarget::Foreign(operation));
        match abi.result {
            Ty::Unsigned(bits) => self.truncate(bits),
            Ty::Signed(bits) => self.sign_extend(0, 0, bits),
            Ty::Bool => self.truncate(8),
            _ => (),
        }
        if let Some((_, status)) = checked_path {
            let done = self.branch(&[0xe9]);
            for site in invalid {
                self.here(site)?;
            }
            self.number(status);
            self.here(done)?;
        }
        self.adjust_stack(0xc4, frame);
        Ok(())
    }
}
