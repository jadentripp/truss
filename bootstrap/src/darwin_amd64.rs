// Copyright Bret Taylor

//! Host bindings for x86-64 macOS.
//!
//! A host operation reaches libSystem either directly, when its Truss ABI is
//! already the C prototype, or through an adapter that mirrors the ARM64
//! macOS adapter of the same operation. `darwin_amd64/adapters.c` holds the
//! adapter sources and `tools/generate-darwin-amd64-adapters.py` assembles
//! them into the embedded table.

use crate::{elf_amd64::Syscall, host::Import};

#[path = "darwin_amd64/adapters.rs"]
mod adapters;

pub(crate) struct Adapter {
    pub(crate) name: &'static str,
    pub(crate) code: &'static [u8],
    /// The offset of each rel32 call field and the loader symbol it reaches.
    pub(crate) calls: &'static [(u32, &'static str)],
}

/// An adapter by name, including the byte built-ins.
pub(crate) fn named(name: &str) -> Option<&'static Adapter> {
    adapters::ADAPTERS
        .binary_search_by(|adapter| adapter.name.cmp(name))
        .ok()
        .map(|index| &adapters::ADAPTERS[index])
}

/// The adapter for a host operation, when its ABI needs a projection.
pub(crate) fn adapter(import: Import) -> Option<&'static Adapter> {
    named(import.name())
}

/// The adapter for a runtime operation that the amd64 lowering calls with its
/// private register convention.
pub(crate) fn runtime(host: Syscall) -> Option<&'static Adapter> {
    named(match host {
        Syscall::Map => "runtime_map",
        Syscall::Unmap => "runtime_unmap",
        _ => return None,
    })
}

/// Whether a program for x86-64 macOS can call the operation.
pub(crate) fn supported(import: Import) -> bool {
    adapter(import).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn adapters_are_sorted_and_name_host_operations() {
        for pair in adapters::ADAPTERS.windows(2) {
            assert!(pair[0].name < pair[1].name);
        }
        for adapter in &adapters::ADAPTERS {
            assert!(
                adapter.name.starts_with("runtime_")
                    || adapter.name.starts_with("byte_")
                    || Import::ALL.iter().any(|import| import.name() == adapter.name),
                "{} names no host operation",
                adapter.name
            );
            for &(offset, symbol) in adapter.calls {
                let offset = offset as usize;
                assert_eq!(&adapter.code[offset..offset + 4], &[0; 4]);
                // A call, a tail call, or a conditional tail call.
                assert!(
                    matches!(adapter.code[offset - 1], 0xe8 | 0xe9)
                        || adapter.code[offset - 2] == 0x0f
                            && (0x80..=0x8f).contains(&adapter.code[offset - 1])
                );
                assert!(symbol.starts_with('_'));
            }
        }
    }

    #[test]
    fn every_darwin_operation_has_an_adapter() {
        let missing: Vec<_> = Import::ALL
            .into_iter()
            .filter(|import| import.external_abi().is_some() && !supported(*import))
            .map(Import::name)
            .filter(|name| !name.starts_with("linux_") && !name.contains("_linux_"))
            .collect();
        assert_eq!(missing, Vec::<&str>::new());
    }
}
