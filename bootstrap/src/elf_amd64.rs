// Copyright Bret Taylor

//! Static x86-64 Linux ELF emission for the checked amd64 object.

use std::ops::Range;

use crate::host::Import;
use crate::linux_amd64_concurrency as concurrency;

use truss::digest::sha256;

#[path = "linux_amd64_argv.rs"]
mod argv;
#[path = "linux_amd64_daemon_io.rs"]
mod daemon_io;
#[path = "linux_amd64_env.rs"]
mod environment;
#[path = "linux_amd64_files.rs"]
mod files;
#[path = "linux_amd64_identity.rs"]
mod identity;
#[path = "linux_amd64_process.rs"]
mod process;
#[path = "linux_amd64_publication.rs"]
mod publication;
#[path = "linux_amd64_readiness.rs"]
mod readiness;
#[path = "linux_amd64_sockets.rs"]
mod sockets;
#[path = "linux_amd64_store.rs"]
mod store;
#[path = "linux_amd64_subprocess.rs"]
mod subprocess;

// Use the same text budget as the ARM64 near-call range. Allow room for
// compiler-sized objects while keeping every rel32 edge in range.
pub(crate) const MAX_TEXT: usize = 128 * 1024 * 1024;
pub(crate) const IMAGE_IDENTITY_BYTES: usize = 16;
pub(crate) const PROCESS_STACK_PREFIX: &[u8] = argv::ENTRY_STACK;
pub(crate) const SQLITE_VERSION_REQUIRES_DYNAMIC: &str =
    "amd64 SQLite version call requires a checked dynamic image";
const BASE: u64 = 0x400000;
const ENTRY: usize = 64 + 2 * 56;
const ENTRY_SIZE: usize = 18;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Syscall {
    Read,
    Write,
    Map,
    Unmap,
    OpenRead,
    RegularLength,
    ReadAt,
    Close,
    OpenFile,
    ReadDescriptor,
    WriteDescriptor,
    WriteAt,
    FileSync,
    FileResize,
    FileMode,
    MakeDirectory,
    RenamePath,
    UnlinkPath,
    OpenProfile,
    DirectoryBatch,
    StableReadAt,
    ArgumentCount,
    CopyArgument,
    RunProcess,
    StoreDescriptorPath,
    OpenLockedDirectory,
    ClockMonotonic,
    ClockRealtime,
    SignalMask,
    SignalTakePending,
    TerminationPending,
    BlockTermination,
    ProcessPause,
    PollBatch,
    PipeCreate,
    PipeWrite,
    ProcessFork,
    ProcessWait,
    ProcessTerminate,
    ProcessIdentity,
    ProcessParent,
    RootedOpen,
    RootedRename,
    RootedUnlink,
    SubprocessReplace,
    SubprocessSpawnStdio,
    Entropy,
    EnvFind,
    EnvValueByte,
    TcpSocket,
    UdpSocket,
    UnixSocket,
    SocketBind,
    SocketConnect,
    SocketName,
    SocketListen,
    SocketAccept,
    SocketReceive,
    SocketSend,
    SocketReuse,
    SocketError,
    SocketShutdown,
    SocketPoll,
    UdpSendTo,
    UdpReceive,
    SocketIpv6Only,
    ImageIdentity,
    ThreadSpawn,
    ThreadJoin,
    MutexTryLock,
    MutexLock,
    MutexUnlock,
    ChannelCreate,
    ChannelSend,
    ChannelReceive,
    ChannelReclaim,
}

impl Syscall {
    pub(crate) const COUNT: usize = 76;
    pub(crate) const ORDER: [Self; Self::COUNT] = [
        Self::Read,
        Self::Write,
        Self::Map,
        Self::Unmap,
        Self::OpenRead,
        Self::RegularLength,
        Self::ReadAt,
        Self::Close,
        Self::OpenFile,
        Self::ReadDescriptor,
        Self::WriteDescriptor,
        Self::WriteAt,
        Self::FileSync,
        Self::FileResize,
        Self::FileMode,
        Self::MakeDirectory,
        Self::RenamePath,
        Self::UnlinkPath,
        Self::OpenProfile,
        Self::DirectoryBatch,
        Self::StableReadAt,
        Self::ArgumentCount,
        Self::CopyArgument,
        Self::RunProcess,
        Self::StoreDescriptorPath,
        Self::OpenLockedDirectory,
        Self::ClockMonotonic,
        Self::ClockRealtime,
        Self::SignalMask,
        Self::SignalTakePending,
        Self::TerminationPending,
        Self::BlockTermination,
        Self::ProcessPause,
        Self::PollBatch,
        Self::PipeCreate,
        Self::PipeWrite,
        Self::ProcessFork,
        Self::ProcessWait,
        Self::ProcessTerminate,
        Self::ProcessIdentity,
        Self::ProcessParent,
        Self::RootedOpen,
        Self::RootedRename,
        Self::RootedUnlink,
        Self::SubprocessReplace,
        Self::SubprocessSpawnStdio,
        Self::Entropy,
        Self::EnvFind,
        Self::EnvValueByte,
        Self::TcpSocket,
        Self::UdpSocket,
        Self::UnixSocket,
        Self::SocketBind,
        Self::SocketConnect,
        Self::SocketName,
        Self::SocketListen,
        Self::SocketAccept,
        Self::SocketReceive,
        Self::SocketSend,
        Self::SocketReuse,
        Self::SocketError,
        Self::SocketShutdown,
        Self::SocketPoll,
        Self::UdpSendTo,
        Self::UdpReceive,
        Self::SocketIpv6Only,
        Self::ThreadSpawn,
        Self::ThreadJoin,
        Self::MutexTryLock,
        Self::MutexLock,
        Self::MutexUnlock,
        Self::ChannelCreate,
        Self::ChannelSend,
        Self::ChannelReceive,
        Self::ChannelReclaim,
        Self::ImageIdentity, // Its RIP-relative loads address the final digest.
    ];

    pub(crate) fn thunk(self) -> &'static [u8] {
        match self {
            Self::Read => &[
                0x85, 0xff, // test edi, edi
                0x75, 5, // Reject descriptors other than stdin.
                0x31, 0xc0, // Linux read = 0.
                0x0f, 0x05, 0xc3, 0x48, 0xc7, 0xc0, 0xf7, 0xff, 0xff, 0xff,
                0xc3, // Return -EBADF.
            ],
            Self::Write => &[
                0x8d, 0x47, 0xff, // lea eax, [rdi - 1]
                0x83, 0xf8, 1, // Only stdout and stderr.
                0x77, 8, 0xb8, 1, 0, 0, 0, // Linux write = 1.
                0x0f, 0x05, 0xc3, 0x48, 0xc7, 0xc0, 0xf7, 0xff, 0xff, 0xff, 0xc3,
            ],
            Self::Map => &[
                0x48, 0x85, 0xff, // test rdi, rdi (requested extent)
                0x7e, 0x2d, // jle empty (zero or above i64::MAX)
                0x48, 0x89, 0xfe, // mov rsi, rdi (length)
                0x31, 0xff, // xor edi, edi (OS-selected address)
                0xba, 3, 0, 0, 0, // mov edx, PROT_READ | PROT_WRITE
                0x41, 0xba, 0x22, 0, 0, 0, // mov r10d, MAP_PRIVATE | MAP_ANONYMOUS
                0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, // mov r8, -1 (no descriptor)
                0x45, 0x31, 0xc9, // xor r9d, r9d (offset)
                0xb8, 9, 0, 0, 0, // mov eax, SYS_mmap
                0x0f, 0x05, // syscall
                0x48, 0x3d, 0x01, 0xf0, 0xff, 0xff, // cmp rax, -4095
                0x73, 4, // jae empty (raw Linux error)
                0x48, 0x89, 0xf2, // mov rdx, rsi (exact extent)
                0xc3, // ret (RAX base, RDX extent)
                0x31, 0xc0, // empty: xor eax, eax
                0x31, 0xd2, // xor edx, edx
                0xc3, // ret
            ],
            Self::Unmap => &[
                0x48, 0x85, 0xf6, // test rsi, rsi (owned extent)
                0x74, 0x0c, // je released (empty owner)
                0xb8, 11, 0, 0, 0, // mov eax, SYS_munmap
                0x0f, 0x05, // syscall
                0x48, 0x85, 0xc0, // test rax, rax (must release live mapped extent)
                0x75, 3, // jne release_error
                0x31, 0xc0, // released: xor eax, eax
                0xc3, // ret
                0x0f, 0x0b, // release_error: ud2
            ],
            Self::OpenRead => files::OPEN_READ,
            Self::RegularLength => files::REGULAR_LENGTH,
            Self::ReadAt => files::READ_AT,
            Self::Close => files::CLOSE,
            Self::OpenFile => publication::OPEN_FILE,
            Self::ReadDescriptor => publication::READ_DESCRIPTOR,
            Self::WriteDescriptor => publication::WRITE_DESCRIPTOR,
            Self::WriteAt => publication::WRITE_AT,
            Self::FileSync => publication::FILE_SYNC,
            Self::FileResize => publication::FILE_RESIZE,
            Self::FileMode => publication::FILE_MODE,
            Self::MakeDirectory => publication::MAKE_DIRECTORY,
            Self::RenamePath => publication::RENAME_PATH,
            Self::UnlinkPath => publication::UNLINK_PATH,
            Self::OpenProfile => files::OPEN_PROFILE,
            Self::DirectoryBatch => files::DIRECTORY_BATCH,
            Self::StableReadAt => files::STABLE_READ_AT,
            Self::ArgumentCount => argv::COUNT,
            Self::CopyArgument => argv::COPY,
            Self::RunProcess => process::RUN,
            Self::StoreDescriptorPath => store::DESCRIPTOR_PATH,
            Self::OpenLockedDirectory => publication::OPEN_LOCKED_DIRECTORY,
            Self::ClockMonotonic => readiness::MONOTONIC,
            Self::ClockRealtime => readiness::REALTIME,
            Self::SignalMask => readiness::SIGNAL_MASK,
            Self::SignalTakePending => readiness::SIGNAL_TAKE,
            Self::TerminationPending => readiness::TERMINATION_PENDING,
            Self::BlockTermination => readiness::BLOCK_TERMINATION,
            Self::ProcessPause => readiness::PAUSE,
            Self::PollBatch => readiness::POLL_BATCH,
            Self::PipeCreate => daemon_io::PIPE_OPEN,
            Self::PipeWrite => daemon_io::PIPE_WRITE,
            Self::ProcessFork => daemon_io::PROCESS_FORK,
            Self::ProcessWait => daemon_io::PROCESS_WAIT,
            Self::ProcessTerminate => daemon_io::PROCESS_TERMINATE,
            Self::ProcessIdentity => daemon_io::PROCESS_IDENTITY,
            Self::ProcessParent => daemon_io::PROCESS_PARENT,
            Self::RootedOpen => daemon_io::ROOTED_OPEN,
            Self::RootedRename => daemon_io::ROOTED_RENAME,
            Self::RootedUnlink => daemon_io::ROOTED_UNLINK,
            Self::SubprocessReplace => subprocess::SUBPROCESS_REPLACE,
            Self::SubprocessSpawnStdio => subprocess::SUBPROCESS_SPAWN_STDIO,
            Self::Entropy => &[
                0x48, 0x81, 0xfe, 0, 1, 0, 0, // cmp rsi, 256
                0x77, 0x16, // ja rejected (outside getentropy's extent)
                0x48, 0x85, 0xf6, // test rsi, rsi
                0x74, 0x0e, // je filled (empty span)
                0x31, 0xd2, // xor edx, edx (getrandom flags zero)
                0xb8, 0x3e, 1, 0, 0, // mov eax, SYS_getrandom
                0x0f, 0x05, // syscall
                0x48, 0x39, 0xf0, // cmp rax, rsi
                0x75, 3, // jne rejected (short count or error)
                0x31, 0xc0, 0xc3, // filled: xor eax, eax; ret
                0xb8, 0xff, 0xff, 0xff, 0xff, 0xc3, // rejected: return UInt32::MAX
            ],
            Self::EnvFind => environment::FIND,
            Self::EnvValueByte => environment::VALUE_BYTE,
            Self::TcpSocket => sockets::TCP_SOCKET,
            Self::UdpSocket => sockets::UDP_SOCKET,
            Self::UnixSocket => sockets::UNIX_SOCKET,
            Self::SocketBind => sockets::SOCKET_BIND,
            Self::SocketConnect => sockets::SOCKET_CONNECT,
            Self::SocketName => sockets::SOCKET_NAME,
            Self::SocketListen => sockets::SOCKET_LISTEN,
            Self::SocketAccept => sockets::SOCKET_ACCEPT,
            Self::SocketReceive => sockets::SOCKET_RECEIVE,
            Self::SocketSend => sockets::SOCKET_SEND,
            Self::SocketReuse => sockets::SOCKET_REUSE,
            Self::SocketIpv6Only => sockets::SOCKET_IPV6_ONLY,
            Self::SocketError => sockets::SOCKET_ERROR,
            Self::SocketShutdown => sockets::SOCKET_SHUTDOWN,
            Self::SocketPoll => sockets::SOCKET_POLL,
            Self::UdpSendTo => sockets::UDP_SEND_TO,
            Self::UdpReceive => sockets::UDP_RECEIVE,
            Self::ThreadSpawn => concurrency::THREAD_SPAWN,
            Self::ThreadJoin => concurrency::THREAD_JOIN,
            Self::MutexTryLock => concurrency::MUTEX_TRY_LOCK,
            Self::MutexLock => concurrency::MUTEX_LOCK,
            Self::MutexUnlock => concurrency::MUTEX_UNLOCK,
            Self::ChannelCreate => concurrency::CHANNEL_CREATE,
            Self::ChannelSend => concurrency::CHANNEL_SEND,
            Self::ChannelReceive => concurrency::CHANNEL_RECEIVE,
            Self::ChannelReclaim => concurrency::CHANNEL_RECLAIM,
            Self::ImageIdentity => identity::THUNK,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Call {
    pub(crate) offset: usize,
    pub(crate) target: CallTarget,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CallTarget {
    Local(usize),
    Host(Syscall),
    SqliteVersion,
    Foreign(Import),
    /// A named x86-64 macOS adapter outside the host operation table.
    Adapter(&'static str),
}

pub(crate) struct Object {
    pub(crate) text: Vec<u8>,
    pub(crate) entry: usize,
    pub(crate) functions: Vec<usize>,
    pub(crate) calls: Vec<Call>,
}

// Emit a near branch with a signed four-byte displacement from its end.
pub(crate) fn patch(code: &mut [u8], immediate: Range<usize>, target: usize) -> Result<(), String> {
    let distance = target as i64 - immediate.end as i64;
    let distance = i32::try_from(distance).map_err(|_| "amd64 branch exceeds rel32 range")?;
    code.get_mut(immediate)
        .filter(|bytes| bytes.len() == 4)
        .ok_or("invalid amd64 branch location")?
        .copy_from_slice(&distance.to_le_bytes());
    Ok(())
}

pub(crate) fn link(code: &Object) -> Result<Vec<u8>, String> {
    if code.entry >= code.text.len() || code.text.len() > MAX_TEXT {
        return Err("invalid amd64 object extent or entry".into());
    }
    let mut next = 0;
    let mut used_thunks = [false; Syscall::COUNT];
    for call in &code.calls {
        if call.offset < next
            || code.text.get(call.offset..call.offset.saturating_add(5))
                != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err("invalid amd64 call site".into());
        }
        next = call.offset + 5;
        match call.target {
            CallTarget::Local(_) => (),
            CallTarget::Host(host) => used_thunks[host as usize] = true,
            CallTarget::SqliteVersion => return Err(SQLITE_VERSION_REQUIRES_DYNAMIC.into()),
            CallTarget::Foreign(_) => {
                return Err("scoped foreign call requires an approved native profile".into());
            }
            CallTarget::Adapter(_) => return Err("macOS adapter call in a Linux image".into()),
        }
    }
    let stack_setup = if [
        Syscall::ArgumentCount,
        Syscall::CopyArgument,
        Syscall::RunProcess,
        Syscall::EnvFind,
    ]
    .iter()
    .any(|&host| used_thunks[host as usize])
    {
        PROCESS_STACK_PREFIX
    } else {
        &[]
    };
    let text = ENTRY + ENTRY_SIZE + stack_setup.len();
    let thunks = Syscall::ORDER
        .into_iter()
        .filter(|&host| used_thunks[host as usize]);
    let thunk_bytes: usize = thunks.clone().map(|host| host.thunk().len()).sum();
    let identity_bytes = if used_thunks[Syscall::ImageIdentity as usize] {
        IMAGE_IDENTITY_BYTES
    } else {
        0
    };
    let image_size = text
        .checked_add(code.text.len())
        .and_then(|size| size.checked_add(thunk_bytes + identity_bytes))
        .ok_or("amd64 ELF image size overflow")?;
    let mut image = Vec::new();
    image
        .try_reserve_exact(image_size)
        .map_err(|error| format!("could not reserve amd64 ELF image: {error}"))?;
    image.resize(ENTRY, 0);
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    put(&mut image, 16, 2, 2);
    put(&mut image, 18, 2, 62); // EM_X86_64.
    put(&mut image, 20, 4, 1);
    put(&mut image, 24, 8, BASE + ENTRY as u64);
    put(&mut image, 32, 8, 64);
    put(&mut image, 52, 2, 64);
    put(&mut image, 54, 2, 56);
    put(&mut image, 56, 2, 2);
    image.extend_from_slice(&[0x31, 0xed]); // Clear the outer frame pointer.
    image.extend_from_slice(stack_setup);
    let entry_call = image.len();
    image.extend_from_slice(&[
        0xe8, 0, 0, 0, 0, // Call main from the aligned process stack.
        0x89, 0xc7, // Move EAX (the return value) to EDI.
        0xb8, 60, 0, 0, 0, // Linux exit.
        0x0f, 0x05, 0x0f, 0x0b, // syscall and ud2 if it ever returns.
    ]);
    patch(
        &mut image,
        entry_call + 1..entry_call + 5,
        text + code.entry,
    )?;
    image.extend_from_slice(&code.text);

    let mut thunk_locations = [None; Syscall::COUNT];
    for host in thunks {
        thunk_locations[host as usize] = Some(image.len());
        image.extend_from_slice(host.thunk());
    }
    image.resize(image.len() + identity_bytes, 0);
    debug_assert_eq!(image.len(), image_size);
    for call in &code.calls {
        let address = match call.target {
            CallTarget::Local(id) => {
                let offset = *code
                    .functions
                    .get(id)
                    .filter(|&&offset| offset < code.text.len())
                    .ok_or("invalid amd64 local callee")?;
                text + offset
            }
            CallTarget::Host(host) => {
                thunk_locations[host as usize].ok_or("missing amd64 syscall thunk")?
            }
            CallTarget::SqliteVersion => return Err(SQLITE_VERSION_REQUIRES_DYNAMIC.into()),
            CallTarget::Foreign(_) => {
                return Err("scoped foreign call requires an approved native profile".into());
            }
            CallTarget::Adapter(_) => return Err("macOS adapter call in a Linux image".into()),
        };
        let start = text + call.offset + 1;
        patch(&mut image, start..start + 4, address)?;
    }
    let length = image_size as u64;
    segment(&mut image, 64, 1, 5, BASE, length, 4096); // RX load, whole file.
    segment(&mut image, 120, 0x6474_e551, 6, 0, 0, 16); // GNU stack, RW.
    if identity_bytes != 0 {
        let at = image_size - identity_bytes;
        let digest = sha256(&image[..at]);
        image[at..].copy_from_slice(&digest.as_bytes()[..identity_bytes]);
    }
    Ok(image)
}

fn put(image: &mut [u8], offset: usize, width: usize, value: u64) {
    image[offset..offset + width].copy_from_slice(&value.to_le_bytes()[..width]);
}

fn segment(
    image: &mut [u8],
    at: usize,
    kind: u64,
    flags: u64,
    address: u64,
    size: u64,
    align: u64,
) {
    put(image, at, 4, kind);
    put(image, at + 4, 4, flags);
    for (index, value) in [0, address, address, size, size, align]
        .into_iter()
        .enumerate()
    {
        put(image, at + 8 + index * 8, 8, value);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::linked_elf_amd64::verify;

    #[test]
    fn amd64_static_link_and_verify_reject_a_dynamic_sqlite_edge() {
        let mut object = Object {
            text: vec![0xe8, 0, 0, 0, 0, 0xc3, 0xc3],
            entry: 0,
            functions: vec![0, 6],
            calls: vec![Call {
                offset: 0,
                target: CallTarget::Local(1),
            }],
        };
        let image = link(&object).unwrap();
        verify(&image, &object).unwrap();

        object.calls[0].target = CallTarget::SqliteVersion;
        assert_eq!(link(&object).unwrap_err(), SQLITE_VERSION_REQUIRES_DYNAMIC);
        assert_eq!(
            verify(&image, &object).unwrap_err(),
            SQLITE_VERSION_REQUIRES_DYNAMIC
        );
    }

    #[test]
    fn amd64_links_and_checks_calls_beyond_the_previous_text_limit() {
        let far = 256 * 1024;
        let mut text = vec![0x90; far];
        text[..6].copy_from_slice(&[0xe8, 0, 0, 0, 0, 0xc3]); // call far; ret
        text.extend_from_slice(&[0x31, 0xc0, 0xc3]); // far: xor eax, eax; ret
        let object = Object {
            text,
            entry: 0,
            functions: vec![0, far],
            calls: vec![Call {
                offset: 0,
                target: CallTarget::Local(1),
            }],
        };
        let image = link(&object).unwrap();
        verify(&image, &object).unwrap();

        let body = ENTRY + ENTRY_SIZE;
        let mut altered = image.clone();
        patch(&mut altered, body + 1..body + 5, body).unwrap();
        assert_eq!(
            verify(&altered, &object).unwrap_err(),
            "changed amd64 call destination"
        );

        altered.copy_from_slice(&image);
        altered[body + far] ^= 1;
        assert_eq!(
            verify(&altered, &object).unwrap_err(),
            "changed amd64 program text"
        );
    }
}
