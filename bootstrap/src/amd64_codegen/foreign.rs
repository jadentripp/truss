// Copyright Bret Taylor

//! Checked host ABI projection for scoped amd64 native profiles.

use super::{CallTarget, Expr, Import, Linkage, Profile, Ty, VALUE_REGISTERS, Writer};

impl Linkage {
    pub(super) fn allows_foreign(self, binding: Import) -> bool {
        use Import::*;
        match self {
            Self::Sqlite(profile) => match binding {
                SqliteOpenMemory | SqlitePrepareOne | SqliteFinalize | SqliteClose => true,
                SqliteStep | SqliteParameterCount | SqliteBindNull | SqliteBindInteger
                | SqliteBindText | SqliteBindBlob | SqliteColumnCount | SqliteColumnType
                | SqliteColumnInteger | SqliteColumnLength | SqliteColumnByte | SqliteOpenFile => {
                    matches!(profile, Profile::Query | Profile::Shared | Profile::Tool)
                }
                SqliteAutocommit => profile == Profile::Shared,
                _ => false,
            },
            Self::Tls => {
                matches!(binding, TlsEngineOpen | TlsEngineCall | TlsEngineClose)
            }
            Self::Static | Self::SqliteVersion | Self::Darwin => false,
        }
    }
}

impl Writer<'_> {
    pub(super) fn scoped_foreign_call(
        &mut self,
        binding: Import,
        args: &[Expr],
        depth: usize,
    ) -> Result<(), String> {
        const REGISTERS: [u8; 6] = [7, 6, 2, 1, 8, 9]; // RDI, RSI, RDX, RCX, R8, R9.
        let abi = binding
            .external_abi()
            .ok_or("native binding has no checked host ABI")?;
        let words = abi.params.iter().map(|ty| ty.words()).sum::<usize>();
        if !abi.projections.is_empty()
            || words > REGISTERS.len()
            || args.len() != abi.params.len()
            || args
                .iter()
                .zip(abi.params)
                .any(|(arg, ty)| arg.ty.words() != ty.words())
            || !matches!(
                abi.result,
                Ty::Unit | Ty::Unsigned(8 | 16 | 32 | 64) | Ty::Signed(8 | 16 | 32 | 64)
            )
        {
            return Err(format!("unsupported amd64 native ABI for {binding:?}"));
        }

        // Stage each complete value before filling the call registers so nested
        // argument evaluation can use the same caller-saved registers.
        let frame = 16 * words.div_ceil(2);
        self.adjust_stack(0xec, frame);
        let mut word = 0;
        for arg in args {
            self.value(arg, depth)?;
            for &register in &VALUE_REGISTERS[..arg.ty.words()] {
                self.stack_word(0x89, register, word);
                word += 1;
            }
        }
        for (word, &register) in REGISTERS[..words].iter().enumerate() {
            self.stack_word(0x8b, register, word);
        }
        self.linked_call(CallTarget::Foreign(binding));
        self.adjust_stack(0xc4, frame);
        match abi.result {
            Ty::Unsigned(bits) => self.truncate(bits),
            Ty::Signed(bits) => self.sign_extend(0, 0, bits),
            _ => (),
        }
        Ok(())
    }
}
