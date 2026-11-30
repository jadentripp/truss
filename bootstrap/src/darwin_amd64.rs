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

fn named(name: &str) -> Option<&'static Adapter> {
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

/// Whether the operation's Truss ABI is exactly its libSystem prototype.
pub(crate) fn direct(import: Import) -> bool {
    use Import::*;
    // Each of these reaches the ARM64 lowering's plain `bl symbol`.
    matches!(
        import,
        Write
            | Read
            | Close
            | Open
            | Mkstemp
            | Rename
            | Unlink
            | Mkdir
            | Fchmod
            | FileReadAt
            | FileWriteAt
            | FileSync
            | FileResize
            | Getattrlistbulk
            | Socket
            | BindIpv4
            | BindIpv6
            | BindUnix
            | Listen
            | SocketConnect
            | SocketConnectIpv6
            | SocketConnectUnix
            | ClockMonotonic
            | ProcessFork
            | ProcessIdentity
            | ProcessParent
            | Entropy
            | StoreEffectiveUser
            | CfRelease
            | SslSetCertificate
            | TlsSocketRelease
            | SqliteFinalize
            | SqliteClose
            | SqliteStep
            | SqliteParameterCount
            | SqliteBindNull
            | SqliteBindInteger
            | SqliteColumnCount
            | SqliteColumnType
            | SqliteColumnInteger
            | SqliteAutocommit
            | TlsEngineOpen
            | TlsEngineCall
            | TlsEngineClose
    )
}

/// Whether a program for x86-64 macOS can call the operation.
pub(crate) fn supported(import: Import) -> bool {
    adapter(import).is_some() || direct(import) && import.symbol().is_some()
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
    fn an_operation_has_one_binding() {
        for import in Import::ALL {
            assert!(!(adapter(import).is_some() && direct(import)), "{}", import.name());
        }
    }
}
