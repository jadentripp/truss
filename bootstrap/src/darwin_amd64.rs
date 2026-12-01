// Copyright Bret Taylor

//! Host bindings for x86-64 macOS.
//!
//! Every host operation reaches libSystem through an audited adapter that
//! mirrors the ARM64 macOS lowering of the same operation. The adapters are
//! assembled from `verification/darwin-amd64/amd64.S` by `generate-amd64.py`
//! in that directory, which renders the same bytes for both compilers.

use crate::{elf_amd64::Syscall, host::Import};

#[path = "darwin_amd64_adapters.rs"]
mod adapters;

pub(crate) struct Adapter {
    pub(crate) name: &'static str,
    pub(crate) code: &'static [u8],
    /// The offset of each rel32 branch field and the loader symbol it reaches.
    pub(crate) calls: &'static [(u32, &'static str)],
    /// The SHA-256 of the unlinked code, which the link verifier checks.
    pub(crate) digest: [u8; 32],
}

/// Every audited adapter.
pub(crate) fn all() -> &'static [Adapter] {
    &adapters::ADAPTERS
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
        Syscall::ThreadSpawn => "runtime_thread_spawn",
        Syscall::ThreadJoin => "runtime_thread_join",
        Syscall::MutexTryLock => "runtime_mutex_try_lock",
        Syscall::MutexLock => "runtime_mutex_lock",
        Syscall::MutexUnlock => "runtime_mutex_unlock",
        Syscall::ChannelCreate => "runtime_channel_create",
        Syscall::ChannelSend => "runtime_channel_send",
        Syscall::ChannelReceive => "runtime_channel_receive",
        Syscall::ChannelReclaim => "runtime_channel_reclaim",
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
            assert_eq!(
                truss::digest::sha256(adapter.code).as_bytes(),
                &adapter.digest,
                "{}",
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
