// Copyright Bret Taylor

//! Check the AArch64 ABI adapter at each host site of the linked call graph.

#[path = "native_channel.rs"]
mod channel;

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    ops::Range,
    path::Path,
};

use truss::digest::{Digest, sha256};

use crate::{
    artifact,
    asm::{self, ObjectCode},
    host::Import,
    ir::{Callee, ChannelEnd, Program, Ty},
    linked::ScopedImage,
    native_validate::{memory, rotate},
    package::TARGET,
};

use super::{
    B, BL, BRANCH_MASK, CallSite, InlineChannel, LinkedFunctions, bind_scoped, block_calls,
    branch_target, word_at,
};

const TRAP: &str = "Ladapter_trap";

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum HostCall {
    External(Import),
    ReadByte,
    WriteByte,
    WriteErrorByte,
    ParallelEach {
        shared: bool,
    },
    Spawn {
        inputs: usize,
        outputs: usize,
        cancellable: bool,
    },
    Join {
        outputs: usize,
    },
    MutexCreate {
        width: usize,
    },
    MutexShare,
    MutexUpdate {
        width: usize,
    },
    MutexSnapshot {
        width: usize,
    },
    MutexRelease,
    ChannelAllocate(usize),
    ChannelReclaim(usize),
}

impl HostCall {
    fn channel(self) -> bool {
        matches!(self, Self::ChannelAllocate(_) | Self::ChannelReclaim(_))
    }
}

struct Adapter {
    code: ObjectCode,
    trap: usize,
    first_call: usize,
    imports: Vec<(usize, Import)>,
}

struct VerifiedSite {
    function: usize,
    range: Range<usize>,
    imports: Vec<(usize, Import)>,
    callback: Option<usize>,
    kind: SiteKind,
}

enum SiteKind {
    Adapter,
    PipeNoSignal,
    PollBatch,
    EnvironmentFind,
    SubprocessReplace,
    SubprocessStdio,
    ChannelMapping,
    Inline(InlineOperation),
    Mutex { role: MutexRole, function: usize },
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum MutexRole {
    Predicate,
    Update,
}

impl MutexRole {
    fn name(self) -> &'static str {
        match self {
            Self::Predicate => "predicate",
            Self::Update => "update",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum InlineOperation {
    Channel(InlineChannel),
    ObserveCancellation,
    PublishCancellation,
    EnvironmentByte,
}

impl InlineOperation {
    fn name(self) -> &'static str {
        match self {
            Self::Channel(operation) => operation.name(),
            Self::ObserveCancellation => "cancellation_requested",
            Self::PublishCancellation => "request_cancellation",
            Self::EnvironmentByte => "env_value_byte",
        }
    }
}

pub fn verify(
    path: &Path,
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<String, String> {
    verify_bytes(&artifact::read_bytes(path)?, program, lock, source)
}

pub(crate) fn verify_bytes(
    bytes: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<String, String> {
    verify_linked(bytes, program, lock, source, false)
}

pub fn verify_mutex(
    path: &Path,
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<String, String> {
    verify_mutex_bytes(&artifact::read_bytes(path)?, program, lock, source)
}

pub(crate) fn verify_mutex_bytes(
    bytes: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<String, String> {
    verify_linked(bytes, program, lock, source, true)
}

fn verify_linked(
    bytes: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
    mutex_transactions: bool,
) -> Result<String, String> {
    let (image, ranges) = artifact::read_scoped_image(bytes, lock, source)?;
    let linked = bind_scoped(&image.image, program, &ranges, &image.external_calls)?;
    let sites = verify_sites(&image, program, &linked)?;
    let adapters = sites
        .iter()
        .filter(|site| !matches!(site.kind, SiteKind::Inline(_)))
        .count();
    let channel_operations = sites
        .iter()
        .filter(|site| matches!(site.kind, SiteKind::Inline(InlineOperation::Channel(_))))
        .count();
    if adapters == 0 && channel_operations == 0 {
        return Err("the linked call graph has no audited host sites".into());
    }
    let mut report = format!(
        "verified {adapters} linked host ABI adapters\ntarget {TARGET}\n\
         scope exact adapter instructions and resolved Darwin dylib targets in source-bound functions\n\
         premises each adapter is entered with its declared source arguments on the C1 operand stack, \
         live borrows and owned regions, and sufficient aligned writable stack\n",
    );
    let mut assumptions = BTreeSet::new();
    let mut import_count = 0;
    for site in &sites {
        let name = &program.functions[site.function].name;
        if let SiteKind::Inline(InlineOperation::Channel(operation)) = site.kind {
            let Range { start, end } = site.range;
            writeln!(
                report,
                "channel site {name} __text+{start:#x}..{end:#x} {}",
                operation.name()
            )
            .unwrap();
        }
        if matches!(site.kind, SiteKind::Inline(InlineOperation::EnvironmentByte)) {
            let Range { start, end } = site.range;
            writeln!(report, "environment site {name} __text+{start:#x}..{end:#x} env_value_byte")
                .unwrap();
        }
        for &(offset, import) in &site.imports {
            let clears_child_nonblocking = matches!(site.kind, SiteKind::SubprocessStdio)
                && import == Import::SetCloseOnExec; // Same _fcntl symbol, distinct command.
            let operation = match site.kind {
                SiteKind::PipeNoSignal => "pipe_no_signal",
                SiteKind::PollBatch => "darwin_poll_batch",
                SiteKind::EnvironmentFind => "env_darwin_find",
                SiteKind::SubprocessStdio if clears_child_nonblocking => "fcntl_clear_nonblocking",
                _ => import.name(),
            };
            writeln!(report, "site {name} __text+{offset:#x} {operation}").unwrap();
            let assumption = if clears_child_nonblocking {
                "darwin.libSystem.fcntl.clear-nonblocking.v1".to_owned()
            } else {
                import.assumption()
            };
            assumptions.insert(assumption);
            import_count += 1;
        }
    }
    if sites.iter().any(|site| site.callback.is_some()) {
        report.push_str("premise a live mutex's private predicate pointer is the immutable thunk installed by its constructor\n");
    }
    if mutex_transactions {
        report.push_str(&verify_mutex_transactions(
            &image, program, &linked, &sites,
        )?);
    }
    if sites
        .iter()
        .any(|site| matches!(site.kind, SiteKind::ChannelMapping))
    {
        report.push_str("scope channel allocation extent and typed receiver reclamation after observing sender closure and an empty ring\n\
                         premise the receiver uniquely owns its live descriptor and sender closure is release-published after the final tail update\n");
    }
    if channel_operations != 0 {
        writeln!(
            report,
            "verified {channel_operations} linked channel operation windows"
        )
        .unwrap();
        report.push_str("scope exact typed slot copies, guards, result owners, and ordered acquire and release instructions\n\
                         premise one sender and one receiver with live aligned zero-initialized channel mappings, valid ring indices, and valid source operands at each operation entry\n\
                         premise coherent AArch64 acquire and release observations make the published payload visible and expose the final tail after acquiring sender close\n\
                         premise slot reuse follows an acquired head publication, and scheduling and polling govern eventual execution\n");
    }
    host_premises(
        &mut report,
        &assumptions,
        HostSites {
            pipe_no_signal: sites
                .iter()
                .any(|site| matches!(site.kind, SiteKind::PipeNoSignal)),
            poll_batch: sites.iter().any(|site| matches!(site.kind, SiteKind::PollBatch)),
            environment_find: sites.iter().any(|site| matches!(site.kind, SiteKind::EnvironmentFind)),
            subprocess_stdio: sites.iter().any(|site| matches!(site.kind, SiteKind::SubprocessStdio)),
            subprocess_replace: sites.iter().any(|site| matches!(site.kind, SiteKind::SubprocessReplace)),
        },
    );
    writeln!(
        report,
        "resolved {import_count} import sites in the bound call graph, {} import sites in the full image",
        image.external_calls.len(),
    )
    .unwrap();
    for assumption in assumptions {
        writeln!(report, "assumption {assumption}").unwrap();
    }
    write!(
        report,
        "image-sha256 {}\nsource-sha256 {source}\nlock-sha256 {lock}",
        sha256(bytes),
    )
    .unwrap();
    Ok(report)
}

/// The composite host operations that a verified call graph reaches.
pub(crate) struct HostSites {
    pub(crate) pipe_no_signal: bool,
    pub(crate) poll_batch: bool,
    pub(crate) environment_find: bool,
    pub(crate) subprocess_stdio: bool,
    pub(crate) subprocess_replace: bool,
}

/// State the scope and premises of the host operations that a report names.
pub(crate) fn host_premises(report: &mut String, assumptions: &BTreeSet<String>, sites: HostSites) {
    if assumptions.contains(&Import::SetIpv6Only.assumption()) {
        report.push_str("premise Darwin setsockopt applies IPV6_V6ONLY to the supplied live IPv6 socket before bind on success\n");
    }
    if [Import::TlsEngineOpen, Import::TlsEngineCall, Import::TlsEngineClose]
        .into_iter()
        .any(|import| assumptions.contains(&import.assumption()))
    {
        report.push_str("premise the pinned Rustls engine accepts the counted configuration and supplies TLS cryptography, certificate validation and record processing\n\
                         premise engine calls receive a live serialized session and access only their submitted spans without retaining the borrowed addresses\n\
                         premise the unique session handle is released once and configured trust and credentials are correct for the intended peer\n");
    }
    if assumptions.contains(&Import::GetAddrInfo.assumption()) {
        report.push_str("premise Darwin getaddrinfo borrows the bounded C string and hints for the call and returns a live readable address list only on success\n\
                         premise freeaddrinfo consumes its original list head once and the platform resolver controls naming policy and completion\n");
    }
    if assumptions.contains(&Import::SqliteOpenV2.assumption()) {
        report.push_str("premise Darwin SQLite reads the in-memory filename and writes the database out-pointer within the adapter's stack slots\n\
                         premise a successful open returns a live database, and any nonnull handle returned on failure can be closed\n");
    }
    if assumptions.contains(&Import::PipeCreate.assumption()) {
        report.push_str("premise Darwin pipe writes the two private descriptor slots and returns distinct live read and write endpoints on success\n");
    }
    if assumptions.contains(&Import::Entropy.assumption()) {
        report.push_str("premise Darwin getentropy fills the entire offered writable span on success using the system random generator, accesses only that span, and does not retain its address\n");
    }
    if sites.pipe_no_signal
    {
        report.push_str("premise Darwin fcntl with F_SETNOSIGPIPE suppresses SIGPIPE for writes through the configured descriptor\n");
    }
    if sites.poll_batch {
        report.push_str("scope capacity, alignment and timeout projection for bounded Darwin poll batches\n\
                         premise Darwin poll copies only the submitted one to sixteen private eight-byte rows and reports readiness through their revents fields\n");
    }
    if assumptions.contains(&Import::DarwinUdpSendTo.assumption())
        || assumptions.contains(&Import::DarwinUdpRecvMsg.assumption())
    {
        report.push_str("scope Darwin UDP socket address, payload and iovec extents, private msghdr, truncation-bit projection and exact libc call destinations\n\
                         premise sendto and recvmsg use only the offered spans (with no retained pointers), recvmsg reports the copied count and updates the supplied address length and flags, and libc preserves thread-local errno after a failed call\n");
    }
    if assumptions.contains(&Import::SignalMask.assumption()) {
        report.push_str("scope private selected-mask exchange and prior-mask projection\n\
                         premise Darwin pthread_sigmask changes only the requested bits of the calling thread mask and writes the prior four-byte mask on success\n");
    }
    if assumptions.contains(&Import::SignalTakePending.assumption()) {
        report.push_str("scope private selection mask and selected signal projection\n\
                         premise selected signals stay blocked and an observed pending signal stays available until sigwait under the single-consumer premise\n");
    }
    if sites.environment_find {
        report.push_str("scope bounded process environment name search and value reads\n\
                         premises Darwin _NSGetEnviron supplies a live null-terminated pointer table of NUL-terminated strings that remains stable during lookup. Byte reads use a returned value and stop at its first NUL\n");
    }
    if sites.subprocess_stdio {
        report.push_str("scope bounded explicit child argv/envp, private file actions and selected stdin/stdout destinations\n\
                         premises Darwin makes distinct child descriptors blocking, preserves close-on-exec for untransferred descriptors, and honors explicit posix_spawn file actions and live byte spans\n");
    }
    if sites.subprocess_replace {
        report.push_str("scope bounded explicit child argv and envp tables, spawn, and exact-child wait\n\
                         premises Darwin posix_spawn consumes the live NUL-terminated spans and copies exactly the supplied envp for the child. waitpid reports the selected child's state\n");
    }
    if assumptions.contains(&Import::SqliteOpen.assumption()) {
        report.push_str("premise SQLite reads the admitted NUL-terminated database path during open and writes only the supplied out-pointer slot\n\
                         premise a nonnull database returned on failed open can be closed\n");
    }
    if assumptions.contains(&Import::SqlitePrepareV2.assumption()) {
        report.push_str("premise SQLite borrows the exact admitted SQL extent and does not retain the caller's view\n\
                         premise SQLite writes the statement and tail to the supplied stack slots, and a nonnull statement belongs to the live database until finalization\n");
    }
    if assumptions.contains(&Import::SqliteBindText64.assumption())
        || assumptions.contains(&Import::SqliteBindBlob64.assumption())
    {
        report.push_str("premise the SQLite bind operation receives a live prepared statement and a valid one-based parameter index\n\
                         premise SQLITE_TRANSIENT causes SQLite to copy the borrowed text or blob input before returning\n");
    }
    if assumptions.contains(&Import::SqliteColumnBytes.assumption()) {
        report.push_str("premise SQLite returns the byte extent of the selected text or blob representation and keeps any nonnull data pointer live during these synchronous calls\n");
    }
    if assumptions.contains(&Import::SecIdentityFind.assumption()) {
        report.push_str("premise Security resolves the matching certificate and associated key in the explicit keychain under its access controls\n\
                         premise CoreFoundation and Security return live owned objects where specified, and the retained identity outlives the borrowed array and TLS context\n");
    }
    if assumptions.contains(&Import::SslAttachSocket.assumption()) {
        report.push_str("premise Secure Transport invokes only the installed callbacks synchronously with a live socket state, a valid count pointer, and the declared transport span\n\
                         premise BSD recv and send perform nonblocking accesses within the callback span, and the context is released before the private callback state\n\
                         premise SSLRead and SSLWrite borrow their application byte spans only for the call and report processed counts within those spans\n");
    }
}

fn verify_mutex_transactions(
    image: &ScopedImage<'_>,
    program: &Program,
    linked: &LinkedFunctions,
    sites: &[VerifiedSite],
) -> Result<String, String> {
    let callbacks: BTreeSet<_> = sites
        .iter()
        .filter_map(|site| match site.kind {
            SiteKind::Mutex { role, function } => Some((role, function)),
            _ => None,
        })
        .collect();
    if !callbacks
        .iter()
        .any(|&(role, _)| role == MutexRole::Predicate)
        || !callbacks.iter().any(|&(role, _)| role == MutexRole::Update)
    {
        return Err("mutex verification requires linked construction and update sites".into());
    }
    let mut report = format!(
        "verified {} linked mutex callbacks\n\
         scope exact read-only predicate results and candidate updates, trap freedom, and memory effects confined to the borrow and private stack\n\
         scope Busy and Rejected make no protected-state writes, and Updated copies the accepted candidate before unlock\n\
         premise each operation receives a live initialized mutex context at a stable address with the approved layout and its constructor's immutable predicate\n\
         premise only the checked mutex operations access its protected state, with distinct candidate and caller stack storage\n\
         premise Darwin unfair locks give mutual exclusion and acquire and release visibility, and scheduling determines when an update can acquire the lock\n",
        callbacks.len()
    );
    for (role, id) in callbacks {
        let name = &program.functions[id].name;
        memory::verify_mutex_callback(&image.image, program, id, linked, role == MutexRole::Update)
            .map_err(|error| {
                format!(
                    "linked mutex {} {name} differs from the approved candidate behavior: {error}",
                    role.name()
                )
            })?;
        let range = &linked.ranges[&id];
        writeln!(
            report,
            "mutex {} {name} __text+{:#x}..{:#x}",
            role.name(),
            range.start,
            range.end
        )
        .unwrap();
    }
    Ok(report)
}

pub fn verify_heap(
    path: &Path,
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<String, String> {
    verify_heap_bytes(&artifact::read_bytes(path)?, program, lock, source)
}

pub(crate) fn verify_heap_bytes(
    bytes: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<String, String> {
    Ok(check_heap_bytes(bytes, program, lock, source)?.report)
}

pub(crate) struct CheckedHeap<'a> {
    pub image: ScopedImage<'a>,
    pub linked: LinkedFunctions,
    pub executed: BTreeSet<usize>,
    pub report: String,
}

pub(crate) fn check_heap_bytes<'a>(
    bytes: &'a [u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<CheckedHeap<'a>, String> {
    let (image, ranges) = artifact::read_scoped_image(bytes, lock, source)?;
    let linked = bind_scoped(&image.image, program, &ranges, &image.external_calls)?;
    let sites = verify_sites(&image, program, &linked)?;
    let imports: BTreeMap<_, _> = sites
        .iter()
        .flat_map(|site| site.imports.iter().copied())
        .collect();
    if imports
        .values()
        .any(|import| !matches!(import, Import::Mmap | Import::MemoryUnmap))
    {
        return Err("closed heap verification admits mapping and unmapping imports".into());
    }
    let execution = memory::verify_heap(
        &image.image,
        program,
        &linked.ranges,
        &linked.calls,
        &imports,
    )?;
    let scenarios = execution.scenarios;
    let mut report = format!(
        "verified {} closed linked heap scenarios\ntarget {TARGET}\n\
         scope linked execution from main, allocation identities and extents, borrowed bytes, release, and return\n\
         model all eligible mappings succeed, then each baseline request fails individually\n\
         limits {} bytes per mapping and {} eligible mapping requests per execution\n\
         premises valid zero-filled private mappings of the requested bounded size, \
         successful unmapping of live extents, and uninterrupted ARM64 execution with an aligned mapped stack\n",
        scenarios.len(),
        memory::MAX_ALLOCATION_BYTES,
        memory::MAX_HEAP_REQUESTS,
    );
    if scenarios
        .iter()
        .any(|scenario| scenario.typed_accesses != 0)
    {
        writeln!(report, "typed heap scope initialized element access by allocation, offset, bytes, and direction").unwrap();
    }
    for scenario in scenarios {
        let outcome = scenario.failed_request.map_or_else(
            || "all allocations succeed".to_owned(),
            |request| format!("allocation request {request} fails"),
        );
        writeln!(
            report,
            "scenario {outcome}, {} mapped, {} released, exit {}",
            scenario.mappings, scenario.releases, scenario.exit
        )
        .unwrap();
        if scenario.typed_accesses != 0 {
            writeln!(
                report,
                "checked {} typed heap element accesses",
                scenario.typed_accesses
            )
            .unwrap();
        }
    }
    let assumptions: BTreeSet<_> = imports.values().map(|import| import.assumption()).collect();
    for assumption in assumptions {
        writeln!(report, "assumption {assumption}").unwrap();
    }
    write!(
        report,
        "image-sha256 {}\nsource-sha256 {source}\nlock-sha256 {lock}",
        sha256(bytes),
    )
    .unwrap();
    Ok(CheckedHeap {
        image,
        linked,
        executed: execution.functions,
        report,
    })
}

fn verify_sites(
    image: &ScopedImage<'_>,
    program: &Program,
    linked: &LinkedFunctions,
) -> Result<Vec<VerifiedSite>, String> {
    let text = image.image.text;
    let mut adapters = BTreeMap::<HostCall, Adapter>::new();
    let mut inline = BTreeMap::<InlineOperation, Vec<u8>>::new();
    let mut verified = Vec::new();
    for (&function, range) in &linked.ranges {
        let first_site = verified.len();
        let mut source = Vec::new();
        block_calls(&program.functions[function].body, &mut source);
        let mut actual = range
            .clone()
            .step_by(4)
            .filter(|&at| {
                word_at(text, at)
                    .is_some_and(|word| word & BRANCH_MASK == BL || rotate::decode(word).is_some())
            })
            .peekable();
        let mut direct = linked.calls[&function].iter();
        let mut boundary = range.start;
        for expected in source {
            let name = &program.functions[function].name;
            if let Some(operation) = inline_operation(&expected) {
                let template = match inline.entry(operation) {
                    std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        entry.insert(inline_template(operation)?)
                    }
                };
                let end = actual.peek().copied().unwrap_or(range.end - 4);
                let window = match_inline(text, boundary..end, template).ok_or_else(|| {
                    format!(
                        "linked inline {} differs from approved function {name}",
                        operation.name()
                    )
                })?;
                boundary = window.end;
                verified.push(VerifiedSite {
                    function,
                    range: window,
                    imports: Vec::new(),
                    callback: None,
                    kind: SiteKind::Inline(operation),
                });
                continue;
            }
            let at = actual
                .next()
                .ok_or_else(|| format!("missing linked call in {name}"))?;
            let mut worker = None;
            let host = match expected {
                CallSite::ChannelAllocate(element) => HostCall::ChannelAllocate(
                    element.bytes().ok_or("invalid channel allocation stride")?,
                ),
                CallSite::ChannelReclaim(Ty::ChannelEndpoint {
                    element,
                    end: ChannelEnd::Receiver,
                }) => HostCall::ChannelReclaim(
                    element
                        .bytes()
                        .ok_or("invalid channel reclamation stride")?,
                ),
                CallSite::ChannelReclaim(_) => {
                    return Err("invalid approved receiver layout".into());
                }
                CallSite::InlineChannel(_) => unreachable!(),
                CallSite::Call(expected, _) => match expected {
                    Callee::Function(target) => {
                        let call = direct
                            .next()
                            .filter(|call| {
                                call.function == target
                                    && range.start + call.reference_offset() == at
                            })
                            .ok_or_else(|| {
                                format!("linked call order differs from approved function {name}")
                            })?;
                        boundary = if call.record_probe.is_some() {
                            range.start + call.offset + 4 * memory::record_probe::INLINE_WORDS
                        } else {
                            at + 4
                        };
                        continue;
                    }
                    Callee::ParallelEach(id) => {
                        worker = Some(id);
                        HostCall::ParallelEach {
                            shared: program.functions[id].parameters == 2,
                        }
                    }
                    Callee::Spawn { worker: id, .. } => {
                        worker = Some(id);
                        let child = &program.functions[id];
                        HostCall::Spawn {
                            inputs: child.locals[0].words(),
                            outputs: child.result.words(),
                            cancellable: child.parameters == 2,
                        }
                    }
                    Callee::Join { result, .. } => HostCall::Join {
                        outputs: result.words(),
                    },
                    Callee::CancellationRequested | Callee::RequestCancellation { .. } => {
                        unreachable!()
                    }
                    Callee::Mutex(operation) => {
                        use crate::ir::MutexOperation::*;
                        let Ty::Aggregate { id, .. } = operation.handle() else {
                            return Err("missing verified mutex layout".into());
                        };
                        let width = program
                            .mutex_states
                            .get(&id)
                            .ok_or("unknown mutex layout")?
                            .words();
                        match operation {
                            Create { invariant, .. } => {
                                worker = Some(invariant);
                                HostCall::MutexCreate { width }
                            }
                            Share { .. } => HostCall::MutexShare,
                            Update { callback, .. } => {
                                worker = Some(callback);
                                HostCall::MutexUpdate { width }
                            }
                            Snapshot { .. } => HostCall::MutexSnapshot { width },
                            Release { .. } => HostCall::MutexRelease,
                        }
                    }
                    Callee::External(import) => HostCall::External(import),
                    Callee::ReadByte => HostCall::ReadByte,
                    Callee::WriteByte => HostCall::WriteByte,
                    Callee::WriteErrorByte => HostCall::WriteErrorByte,
                },
            };
            let adapter = match adapters.entry(host) {
                std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                std::collections::btree_map::Entry::Vacant(entry) => entry.insert(adapter(host)?),
            };
            let worker_entry = worker.map(|id| linked.ranges[&id].start);
            let window = adapter.matches(image, at, boundary..range.end, worker_entry).ok_or_else(|| {
                    format!("linked host adapter differs from approved function {name} at __text+{at:#x}")
                })?;
            let imports: Vec<_> = adapter
                .imports
                .iter()
                .map(|&(offset, import)| (window.start + offset, import))
                .collect();
            for offset in (at..window.end).step_by(4).filter(|&offset| {
                word_at(text, offset).is_some_and(|word| word & BRANCH_MASK == BL)
            }) {
                if offset != at && actual.next() != Some(offset) {
                    return Err(format!("linked host adapter call order differs in {name}"));
                }
                if !image.external_calls.contains_key(&offset)
                    && !direct.next().is_some_and(|call| {
                        Some(call.function) == worker && range.start + call.offset == offset
                    })
                {
                    return Err(format!("linked task worker differs in {name}"));
                }
            }
            boundary = window.end;
            let callback = if matches!(host, HostCall::MutexUpdate { .. }) {
                window
                    .clone()
                    .step_by(4)
                    .find(|&offset| word_at(text, offset) == Some(0xd63f_0120))
            } else {
                None
            };
            verified.push(VerifiedSite {
                function,
                range: window,
                imports,
                callback,
                kind: match host {
                    HostCall::MutexCreate { .. } | HostCall::MutexUpdate { .. } => {
                        SiteKind::Mutex {
                            role: if matches!(host, HostCall::MutexCreate { .. }) {
                                MutexRole::Predicate
                            } else {
                                MutexRole::Update
                            },
                            function: worker.ok_or("missing approved mutex callback")?,
                        }
                    }
                    _ if host.channel() => SiteKind::ChannelMapping,
                    HostCall::External(Import::PipeNoSignal) => SiteKind::PipeNoSignal,
                    HostCall::External(Import::DarwinPollBatch) => SiteKind::PollBatch,
                    HostCall::External(Import::DarwinEnvFind) => SiteKind::EnvironmentFind,
                    HostCall::External(Import::DarwinSubprocessReplace) => SiteKind::SubprocessReplace,
                    HostCall::External(Import::DarwinSubprocessSpawnStdio) => SiteKind::SubprocessStdio,
                    _ => SiteKind::Adapter,
                },
            });
        }
        if actual.next().is_some() {
            return Err(format!(
                "unexpected linked call in {}",
                program.functions[function].name
            ));
        }
        let covered = verified[first_site..]
            .iter()
            .map(|site| ordered_accesses(text, site.range.clone()))
            .sum::<usize>();
        if ordered_accesses(text, range.clone()) != covered {
            return Err(format!(
                "unbound acquire or release instruction in {}",
                program.functions[function].name
            ));
        }
    }
    verify_adapter_entries(text, &verified)?;
    Ok(verified)
}

fn inline_operation(site: &CallSite) -> Option<InlineOperation> {
    match *site {
        CallSite::InlineChannel(channel) => Some(InlineOperation::Channel(channel)),
        CallSite::Call(Callee::CancellationRequested, _) => {
            Some(InlineOperation::ObserveCancellation)
        }
        CallSite::Call(Callee::RequestCancellation { .. }, _) => {
            Some(InlineOperation::PublishCancellation)
        }
        CallSite::Call(Callee::External(Import::EnvValueByte), _) => {
            Some(InlineOperation::EnvironmentByte)
        }
        _ => None,
    }
}

fn inline_template(operation: InlineOperation) -> Result<Vec<u8>, String> {
    let mut source = String::from(".text\n.globl _main\n_main:\n");
    match operation {
        InlineOperation::Channel(operation) => channel::template(&mut source, operation)?,
        InlineOperation::ObserveCancellation => {
            source.push_str("ldr x0, [sp], #16\nldar x0, [x0]\nstr x0, [sp, #-16]!\n");
        }
        InlineOperation::PublishCancellation => {
            source.push_str("ldr x0, [sp], #16\nadd x9, x0, #8\nmovz x0, #1\nstlr x0, [x9]\n");
        }
        InlineOperation::EnvironmentByte => {
            source.push_str("ldr x1, [sp], #16\nldr x0, [sp], #16\n");
            source.push_str(include_str!("env_value_byte.s"));
            source.push_str("str x0, [sp, #-16]!\n");
        }
    }
    // A branch to the continuation needs one instruction at the target when
    // assembling the window. The surrounding function supplies it in the image.
    source.push_str("brk #0\n");
    let ObjectCode { mut text, .. } = asm::assemble(&source)
        .map_err(|error| format!("invalid independent inline adapter template: {error}"))?;
    text.truncate(text.len() - 4);
    Ok(text)
}

fn match_inline(text: &[u8], available: Range<usize>, template: &[u8]) -> Option<Range<usize>> {
    let latest = available.end.checked_sub(template.len())?;
    let start = (available.start..=latest)
        .step_by(4)
        .find(|&start| text[start..start + template.len()] == *template)?;
    Some(start..start + template.len())
}

fn ordered_accesses(text: &[u8], range: Range<usize>) -> usize {
    range
        .step_by(4)
        .filter(|&at| {
            matches!(
                word_at(text, at).map(|word| word & 0xffff_fc00),
                Some(0xc8df_fc00 | 0xc89f_fc00)
            ) // LDAR Xt, [Xn] or STLR Xt, [Xn]
        })
        .count()
}

impl Adapter {
    fn matches(
        &self,
        image: &ScopedImage<'_>,
        first_call: usize,
        available: Range<usize>,
        worker: Option<usize>,
    ) -> Option<Range<usize>> {
        let start = first_call.checked_sub(self.first_call)?;
        let end = start.checked_add(self.trap)?;
        if start < available.start || end > available.end {
            return None;
        }
        let trap = image.image.text.len().checked_sub(4)?;
        let mut imports = self.imports.iter().peekable();
        for (index, instruction) in self.code.text[..self.trap]
            .as_chunks::<4>()
            .0
            .iter()
            .enumerate()
        {
            let offset = index * 4;
            let at = start + offset;
            if let Some(&&(external, import)) = imports.peek()
                && offset == external
            {
                let actual = image.external_calls.get(&at)?;
                if actual.library() != import.library() || actual.symbol() != import.symbol() {
                    return None;
                }
                imports.next();
            } else if worker.is_some() && branch_target(&self.code.text, offset, BL).is_some() {
                if branch_target(image.image.text, at, BL) != worker {
                    return None;
                }
            } else if branch_target(&self.code.text, offset, B) == Some(self.trap) {
                if branch_target(image.image.text, at, B) != Some(trap) {
                    return None;
                }
            } else if word_at(image.image.text, at) != Some(u32::from_le_bytes(*instruction)) {
                return None;
            }
        }
        Some(start..end)
    }
}

// Exact local branches are part of the template. Direct transfers from other
// code may enter the adapter only at its first instruction.
fn verify_adapter_entries(text: &[u8], sites: &[VerifiedSite]) -> Result<(), String> {
    let windows: BTreeMap<_, _> = sites
        .iter()
        .map(|site| (site.range.start, site.range.end))
        .collect();
    let callbacks: BTreeSet<_> = sites.iter().filter_map(|site| site.callback).collect();
    for (index, instruction) in text.as_chunks::<4>().0.iter().enumerate() {
        let at = index * 4;
        let word = u32::from_le_bytes(*instruction);
        if word & 0xfe00_0000 == 0xd600_0000 && word != 0xd65f_03c0 && !callbacks.contains(&at) {
            return Err(format!(
                "unsupported indirect control transfer at __text+{at:#x}"
            ));
        }
        let target = match word & BRANCH_MASK {
            B => branch_target(text, at, B),
            BL => branch_target(text, at, BL),
            _ => {
                super::conditional_displacement(word).and_then(|delta| at.checked_add_signed(delta))
            }
        };
        if let Some(target) = target
            && let Some((&start, &end)) = windows.range(..target).next_back()
            && target < end
            && !(start..end).contains(&at)
        {
            return Err(format!(
                "direct branch enters the middle of a verified adapter at __text+{target:#x}"
            ));
        }
    }
    Ok(())
}

fn adapter(host: HostCall) -> Result<Adapter, String> {
    let mut source = String::from(".text\n.globl _main\n_main:\n");
    let (arguments, results) = match host {
        HostCall::External(import) => {
            let abi = import.external_abi().ok_or("missing approved host ABI")?;
            (
                abi.params.iter().map(|ty| ty.words()).sum(),
                abi.result.words(),
            )
        }
        HostCall::ReadByte => (0, 1),
        HostCall::ParallelEach { shared } => (if shared { 6 } else { 4 }, 1),
        HostCall::Spawn { .. }
        | HostCall::Join { .. }
        | HostCall::MutexCreate { .. }
        | HostCall::MutexShare
        | HostCall::MutexUpdate { .. }
        | HostCall::MutexSnapshot { .. }
        | HostCall::MutexRelease
        | HostCall::ChannelAllocate(_)
        | HostCall::ChannelReclaim(_) => (0, 0),
        HostCall::WriteByte | HostCall::WriteErrorByte => (1, 0),
    };
    for register in (0..arguments).rev() {
        writeln!(source, "ldr x{register}, [sp], #16").unwrap();
    }
    match host {
        HostCall::ParallelEach { shared } => parallel_template(&mut source, shared),
        HostCall::Spawn {
            inputs,
            outputs,
            cancellable,
        } => {
            scoped_spawn_template(&mut source, inputs, outputs, cancellable)?;
        }
        HostCall::Join { outputs } => scoped_join_template(&mut source, outputs)?,
        HostCall::MutexCreate { width } => mutex_create_template(&mut source, width)?,
        HostCall::MutexShare => mutex_share_template(&mut source),
        HostCall::MutexUpdate { width } => mutex_update_template(&mut source, width),
        HostCall::MutexSnapshot { width } => mutex_snapshot_template(&mut source, width),
        HostCall::MutexRelease => mutex_release_template(&mut source)?,
        HostCall::ChannelAllocate(stride) => channel_allocate_template(&mut source, stride)?,
        HostCall::ChannelReclaim(stride) => channel_reclaim_template(&mut source, stride)?,
        HostCall::External(import) => external(&mut source, import)?,
        HostCall::ReadByte => {
            source.push_str("bl _getchar\ncmp w0, #0\nmovz w9, #256\ncsel w0, w0, w9, ge\n")
        }
        HostCall::WriteByte | HostCall::WriteErrorByte => {
            source.push_str("lsr x10, x0, #8\ncbz x10, 1f\nb Ladapter_trap\n1:\n");
            if host == HostCall::WriteByte {
                source.push_str("bl _putchar\ncmp w0, #0\nb.ge 1f\nb Ladapter_trap\n1:\n");
            } else {
                source.push_str("sub sp, sp, #16\nstrb w0, [sp]\nmovz x0, #2\nadd x1, sp, #0\nmovz x2, #1\nbl _write\nadd sp, sp, #16\ncmp x0, #1\nb.eq 1f\nb Ladapter_trap\n1:\n");
            }
        }
    }
    for register in 0..results {
        writeln!(source, "str x{register}, [sp, #-16]!").unwrap();
    }
    writeln!(source, "{TRAP}:\nbrk #0").unwrap();
    if matches!(
        host,
        HostCall::ParallelEach { .. }
            | HostCall::Spawn { .. }
            | HostCall::MutexCreate { .. }
            | HostCall::MutexUpdate { .. }
    ) {
        source.push_str("Ladapter_worker:\nret\n");
    }
    let (code, labels) = asm::assemble_with_labels(&source)
        .map_err(|error| format!("invalid independent host adapter template: {error}"))?;
    let imports = code
        .external_calls
        .iter()
        .map(|call| {
            let import = match host {
                HostCall::External(import) if import.symbol() == Some(call.symbol.as_str()) => {
                    import
                }
                _ => Import::from_symbol(&call.symbol).ok_or("unknown host template symbol")?,
            };
            Ok((call.offset as usize, import))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let trap = labels[TRAP] as usize;
    let first_call = (0..trap)
        .step_by(4)
        .find(|&offset| word_at(&code.text, offset).is_some_and(|word| word & BRANCH_MASK == BL))
        .ok_or("independent host adapter has no call")?;
    Ok(Adapter {
        code,
        trap,
        first_call,
        imports,
    })
}

fn parallel_template(source: &mut String, shared: bool) {
    let scratch = if shared { 64 } else { 48 };
    writeln!(source, "sub sp, sp, #{scratch}").unwrap();
    source.push_str("stp x0, x1, [sp, #16]\nstp x2, x3, [sp, #32]\n");
    if shared {
        source.push_str("stp x4, x5, [sp, #48]\n");
    }
    source.push_str(
        "add x0, sp, #0\nmovz x1, #0\nadr x2, Ltask_thunk\nadd x3, sp, #16\n\
         bl _pthread_create\ncbnz w0, Ltask_failed\nldp x0, x1, [sp, #32]\n",
    );
    if shared {
        source.push_str("ldp x2, x3, [sp, #48]\n");
    }
    source.push_str(
        "bl Ladapter_worker\nldr x0, [sp]\nmovz x1, #0\nbl _pthread_join\n\
         cbz w0, Ltask_joined\nb Ladapter_trap\nLtask_joined:\nmovz x0, #1\ncbz xzr, Ltask_done\n\
         Ltask_failed:\nmovz x0, #0\ncbz xzr, Ltask_done\n\
         Ltask_thunk:\nstp x29, x30, [sp, #-16]!\nmov x29, sp\n",
    );
    if shared {
        source.push_str("ldp x2, x3, [x0, #32]\n");
    }
    source.push_str(
        "ldp x0, x1, [x0]\nbl Ladapter_worker\nmovz x0, #0\n\
         ldp x29, x30, [sp], #16\nret\nLtask_done:\n",
    );
    writeln!(source, "add sp, sp, #{scratch}").unwrap();
}

// The C1 task adapter starts with its input ABI words on the operand stack.
// The raw create step returns a context pointer or zero. Source-level
// branches outside this template pack the full typed Result.
fn scoped_spawn_template(
    source: &mut String,
    inputs: usize,
    outputs: usize,
    cancellable: bool,
) -> Result<(), String> {
    source.push_str("movz x0, #144\n");
    external(source, Import::MemoryMap)?;
    source.push_str("cbz x0, Ltask_finish\n");
    for word in 0..inputs {
        writeln!(source, "ldr x8, [sp, #{}]", 16 * (inputs - word - 1)).unwrap();
        writeln!(source, "str x8, [x0, #{}]", 16 + 8 * word).unwrap();
    }
    source.push_str(
        "str x0, [sp, #-16]!\nmovz x1, #0\nadr x2, Ltask_worker\nmov x3, x0\n\
         bl _pthread_create\nldr x9, [sp], #16\ncbz w0, Ltask_ready\nmov x0, x9\nmovz x1, #144\n",
    );
    external(source, Import::MemoryUnmap)?;
    source
        .push_str("movz x0, #0\ncbz xzr, Ltask_finish\nLtask_ready:\nmov x0, x9\nLtask_finish:\n");
    writeln!(source, "add sp, sp, #{}", 16 * inputs).unwrap();
    source.push_str(
        "str x0, [sp, #-16]!\ncbz xzr, Ladapter_trap\nLtask_worker:\n\
         stp x29, x30, [sp, #-16]!\nmov x29, sp\nstp x19, x20, [sp, #-16]!\nmov x19, x0\n",
    );
    for word in 0..inputs {
        writeln!(source, "ldr x{word}, [x19, #{}]", 16 + 8 * word).unwrap();
    }
    if cancellable {
        writeln!(source, "add x{inputs}, x19, #8").unwrap();
    }
    source.push_str("bl Ladapter_worker\n");
    for word in 0..outputs {
        writeln!(source, "str x{word}, [x19, #{}]", 80 + 8 * word).unwrap();
    }
    source.push_str("movz x0, #0\nldp x19, x20, [sp], #16\nldp x29, x30, [sp], #16\nret\n");
    Ok(())
}

fn scoped_join_template(source: &mut String, outputs: usize) -> Result<(), String> {
    source.push_str(
        "ldr x9, [sp], #16\nstr x9, [sp, #-16]!\nldr x0, [x9]\nmovz x1, #0\n\
         bl _pthread_join\ncbz w0, 1f\nb Ladapter_trap\n1:\nldr x9, [sp], #16\n",
    );
    for word in 0..outputs {
        writeln!(
            source,
            "ldr x8, [x9, #{}]\nstr x8, [sp, #-16]!",
            80 + 8 * word
        )
        .unwrap();
    }
    source.push_str("mov x0, x9\nmovz x1, #144\n");
    external(source, Import::MemoryUnmap)
}

fn mutex_create_template(source: &mut String, width: usize) -> Result<(), String> {
    source.push_str("sub sp, sp, #64\n");
    for word in 0..width {
        writeln!(source, "ldr x9, [sp, #{}]", 64 + 16 * (width - 1 - word)).unwrap();
        writeln!(source, "str x9, [sp, #{}]", 56 - 8 * word).unwrap();
    }
    source.push_str("add x0, sp, #56\nbl Ladapter_worker\ncbz x0, Lmutex_invalid\nmovz x0, #88\n");
    external(source, Import::MemoryMap)?;
    source.push_str(
        "cbz x0, Lmutex_unavailable\nmovz x9, #1\nstr x9, [x0, #8]\n\
         adr x9, Lmutex_predicate\nstr x9, [x0, #16]\n",
    );
    mutex_copy_template(source, width, 0, true);
    source.push_str(
        "movz x9, #0\ncbz xzr, Lmutex_pack\nLmutex_invalid:\nmovz x0, #0\n\
         cbz xzr, Lmutex_error\nLmutex_unavailable:\nmovz x0, #1\n\
         Lmutex_error:\nmovz x9, #1\nLmutex_pack:\n",
    );
    writeln!(source, "add sp, sp, #{}", 64 + 16 * width).unwrap();
    source.push_str(
        "str x9, [sp, #-16]!\nstr x0, [sp, #-16]!\ncbz xzr, Ladapter_trap\n\
         Lmutex_predicate:\nstp x29, x30, [sp, #-16]!\nmov x29, sp\nbl Ladapter_worker\n\
         ldp x29, x30, [sp], #16\nret\n",
    );
    Ok(())
}

fn mutex_open_template(source: &mut String, lock: Import) {
    source.push_str("ldr x0, [sp], #16\nstp x19, x20, [sp, #-16]!\nmov x19, x0\n");
    writeln!(source, "bl {}", lock.symbol().unwrap()).unwrap();
    if lock == Import::MutexTryLock {
        source.push_str("and x0, x0, #1\ncbz w0, Lmutex_busy\n");
    }
}

fn mutex_unlock_template(source: &mut String) {
    source.push_str("mov x0, x19\nbl _os_unfair_lock_unlock\n");
}

fn mutex_copy_template(source: &mut String, width: usize, context: usize, commit: bool) {
    for word in 0..width {
        let staged = 56 - 8 * word;
        let shared = 24 + 8 * word;
        if commit {
            writeln!(
                source,
                "ldr x9, [sp, #{staged}]\nstr x9, [x{context}, #{shared}]"
            )
            .unwrap();
        } else {
            writeln!(
                source,
                "ldr x9, [x{context}, #{shared}]\nstr x9, [sp, #{staged}]"
            )
            .unwrap();
        }
    }
}

fn mutex_share_template(source: &mut String) {
    mutex_open_template(source, Import::MutexTryLock);
    source.push_str(
        "ldr x9, [x19, #8]\nadd x9, x9, #1\nmovz x20, #0\ncbz x9, Lmutex_full\n\
         str x9, [x19, #8]\nmov x20, x19\nLmutex_full:\n",
    );
    mutex_unlock_template(source);
    source.push_str(
        "cbz xzr, Lmutex_done\nLmutex_busy:\nmovz x20, #0\nLmutex_done:\n\
         mov x0, x20\nldp x19, x20, [sp], #16\ncmp x0, #0\ncset x1, ne\n\
         str x1, [sp, #-16]!\nstr x0, [sp, #-16]!\n",
    );
}

fn mutex_update_template(source: &mut String, width: usize) {
    mutex_open_template(source, Import::MutexTryLock);
    source.push_str("sub sp, sp, #64\n");
    mutex_copy_template(source, width, 19, false);
    source.push_str(
        "add x0, sp, #56\nbl Ladapter_worker\nadd x0, sp, #56\nldr x9, [x19, #16]\nblr x9\n\
         movz x20, #2\ncbz x0, Lmutex_invalid\n",
    );
    mutex_copy_template(source, width, 19, true);
    source.push_str("movz x20, #0\nLmutex_invalid:\nadd sp, sp, #64\n");
    mutex_unlock_template(source);
    source.push_str(
        "cbz xzr, Lmutex_done\nLmutex_busy:\nmovz x20, #1\nLmutex_done:\n\
         mov x0, x20\nldp x19, x20, [sp], #16\nstr x0, [sp, #-16]!\n",
    );
}

fn mutex_snapshot_template(source: &mut String, width: usize) {
    mutex_open_template(source, Import::MutexTryLock);
    source.push_str("sub sp, sp, #64\n");
    mutex_copy_template(source, width, 19, false);
    mutex_unlock_template(source);
    for word in 0..width {
        writeln!(source, "ldr x{word}, [sp, #{}]", 56 - 8 * word).unwrap();
    }
    source.push_str("add sp, sp, #64\nmovz x8, #1\ncbz xzr, Lmutex_done\nLmutex_busy:\n");
    for word in 0..width {
        writeln!(source, "movz x{word}, #0").unwrap();
    }
    source.push_str("movz x8, #0\nLmutex_done:\nldp x19, x20, [sp], #16\nstr x8, [sp, #-16]!\n");
    for word in 0..width {
        writeln!(source, "str x{word}, [sp, #-16]!").unwrap();
    }
}

fn mutex_release_template(source: &mut String) -> Result<(), String> {
    mutex_open_template(source, Import::MutexLock);
    source.push_str("ldr x20, [x19, #8]\nsub x20, x20, #1\nstr x20, [x19, #8]\n");
    mutex_unlock_template(source);
    source.push_str("cbnz x20, Lmutex_live\nmov x0, x19\nmovz x1, #88\n");
    external(source, Import::MemoryUnmap)?;
    source.push_str("Lmutex_live:\nldp x19, x20, [sp], #16\n");
    Ok(())
}

fn channel_allocate_template(source: &mut String, stride: usize) -> Result<(), String> {
    // A private mapping has 32 bytes of atomic state and one spare slot.
    let max_slots = (i64::MAX as u64 - 32) / stride as u64;
    source.push_str("ldr x10, [sp], #16\n");
    immediate(source, 8, max_slots);
    source.push_str("cmp x10, x8\nb.hs Lchannel_overflow\nadd x10, x10, #1\n");
    immediate(source, 8, stride as u64);
    source.push_str("mul x0, x10, x8\nadd x0, x0, #32\nstr x10, [sp, #-16]!\n");
    external(source, Import::MemoryMap)?;
    source.push_str(
        "ldr x10, [sp], #16\ncbz x0, Lchannel_exhausted\n\
            str xzr, [sp, #-16]!\nstr x0, [sp, #-16]!\nstr x10, [sp, #-16]!\n\
            str x0, [sp, #-16]!\nstr x10, [sp, #-16]!\ncbz xzr, Lchannel_done\n\
            Lchannel_exhausted:\nmovz x8, #1\ncbz xzr, Lchannel_error\n\
            Lchannel_overflow:\nmovz x8, #0\nLchannel_error:\n\
            movz x9, #1\nstr x9, [sp, #-16]!\nstr x8, [sp, #-16]!\n\
            str xzr, [sp, #-16]!\nstr xzr, [sp, #-16]!\nstr xzr, [sp, #-16]!\nLchannel_done:\n",
    );
    Ok(())
}

fn channel_reclaim_template(source: &mut String, stride: usize) -> Result<(), String> {
    // Acquire the closure before reading the final published tail. Only the
    // receiver can move head or reclaim the descriptor.
    source.push_str("ldr x10, [sp], #16\nldr x9, [sp], #16\n\
            add x14, x9, #16\nldar x14, [x14]\ncbz x14, Lchannel_busy\n\
            add x13, x9, #8\nldar x13, [x13]\nldr x11, [x9]\ncmp x11, x13\nb.ne Lchannel_busy\nmov x0, x9\n");
    immediate(source, 8, stride as u64);
    source.push_str("mul x1, x10, x8\nadd x1, x1, #32\n");
    external(source, Import::MemoryUnmap)?;
    source.push_str("str xzr, [sp, #-16]!\nstr xzr, [sp, #-16]!\nstr xzr, [sp, #-16]!\n\
            cbz xzr, Lchannel_done\nLchannel_busy:\n\
            movz x8, #1\nstr x8, [sp, #-16]!\nstr x9, [sp, #-16]!\nstr x10, [sp, #-16]!\nLchannel_done:\n");
    Ok(())
}

fn external(source: &mut String, import: Import) -> Result<(), String> {
    let (operation, failure) = import
        .checked_path()
        .map_or((import, None), |(operation, failure)| {
            (operation, Some(failure))
        });
    if let Some(adapter) = operation.trusted_store_assembly() {
        source.push_str(adapter);
        source.push_str("mov w0, w0\n");
        return Ok(());
    }
    let checked = failure.is_some();
    if matches!(
        operation,
        Import::Open
            | Import::Mkstemp
            | Import::Rename
            | Import::Unlink
            | Import::Mkdir
            | Import::ProcessRun
    ) {
        path_guard(source, 0, 1, checked);
        if operation == Import::Rename {
            path_guard(source, 2, 3, checked);
        }
    }
    match operation {
        Import::Open => source.push_str("mov w1, w2\nsub sp, sp, #16\nstr w3, [sp]\nbl _open\nadd sp, sp, #16\n"),
        Import::Rename => source.push_str("mov x1, x2\nbl _rename\n"),
        Import::Mkdir => source.push_str("mov w1, w2\nbl _mkdir\n"),
        Import::Getattrlistbulk => source.push_str("cmp x2, #6\nb.eq 1f\nb Ladapter_trap\n1:\nmov x2, x3\nmov x3, x4\nmov x4, x5\nbl _getattrlistbulk\n"),
        Import::Accept => source.push_str("movz x1, #0\nmovz x2, #0\nbl _accept\n"),
        Import::BindIpv4
        | Import::GetSocketNameIpv4
        | Import::SocketConnect
        | Import::BindIpv6
        | Import::GetSocketNameIpv6
        | Import::SocketConnectIpv6
        | Import::BindUnix
        | Import::SocketConnectUnix => {
            let extent = operation.socket_address_extent().expect("socket address binding");
            writeln!(source, "cmp x2, #{extent}\nb.eq 1f\nb Ladapter_trap\n1:").unwrap();
            if matches!(operation, Import::GetSocketNameIpv4 | Import::GetSocketNameIpv6) {
                source.push_str("sub sp, sp, #16\nstr w2, [sp]\nadd x2, sp, #0\nbl _getsockname\nadd sp, sp, #16\n");
            } else {
                writeln!(source, "bl {}", operation.symbol().unwrap()).unwrap();
            }
        }
        Import::SocketPendingError => source.push_str("cmp x2, #4\nb.eq 1f\nb Ladapter_trap\n1:\nsub sp, sp, #16\nstr w2, [sp]\nmov x3, x1\nmovz x1, #65535\nmovz x2, #4103\nadd x4, sp, #0\nbl _getsockopt\nldr w9, [sp]\nadd sp, sp, #16\ncmp w9, #4\nmovz x10, #1\ncsel w0, w0, w10, eq\n"),
        Import::Recv => source.push_str("movz x3, #0\nbl _recv\n"),
        Import::SendNoSignal => source.push_str("movz w3, #8, lsl #16\nbl _send\n"),
        Import::SocketShutdownWrite => source.push_str("movz x1, #1\nbl _shutdown\n"),
        Import::SetSocketReuse | Import::SetCloseOnExec => {
            source.push_str("sub sp, sp, #16\nmovz x9, #1\nstr w9, [sp]\n");
            if operation == Import::SetSocketReuse {
                source.push_str("movz x1, #65535\nmovz x2, #4\nadd x3, sp, #0\nmovz x4, #4\nbl _setsockopt\n");
            } else {
                source.push_str("movz x1, #2\nbl _fcntl\n");
            }
            source.push_str("add sp, sp, #16\n");
        }
        Import::SetIpv6Only => source.push_str(concat!(
            "sub sp, sp, #16\nmovz x9, #1\nstr w9, [sp]\nmovz x1, #41\nmovz x2, #27\n",
            "add x3, sp, #0\nmovz x4, #4\nbl _setsockopt\nadd sp, sp, #16\n",
        )),
        Import::PipeCreate => source.push_str(concat!(
            "sub sp, sp, #16\nstr xzr, [sp]\nadd x0, sp, #0\nbl _pipe\n",
            "cmp w0, #0\nldr x0, [sp]\nmovz x9, #0\nsub x9, x9, #1\ncsel x0, x0, x9, eq\nadd sp, sp, #16\n",
        )),
        Import::PipeNoSignal => source.push_str(concat!(
            "sub sp, sp, #16\nmovz x9, #1\nstr w9, [sp]\nmovz x1, #73\nbl _fcntl\nadd sp, sp, #16\n",
        )),
        Import::ErrnoValue => source.push_str("bl ___error\nldr w0, [x0]\n"),
        Import::DarwinPollBatch => source.push_str(include_str!("darwin_poll_batch.s")),
        Import::DarwinUdpSendTo => source.push_str(include_str!("darwin_udp_sendto.s")),
        Import::DarwinUdpRecvMsg => source.push_str(include_str!("darwin_udp_recvmsg.s")),
        Import::SignalMask => source.push_str(include_str!("darwin_signal_mask.s")),
        Import::SignalTakePending => source.push_str(include_str!("darwin_signal_take.s")),
        Import::DarwinEnvFind => {
            source.push_str(include_str!("darwin_env_find.s"));
            source.push_str(include_str!("env_find.s"));
        }
        Import::SocketPoll => source.push_str("cmp w2, #0\nmovz x9, #65535\nmovk x9, #32767, lsl #16\ncsel w2, w2, w9, ge\nsub sp, sp, #16\nstr w0, [sp]\nstrh w1, [sp, #4]\nstrh wzr, [sp, #6]\nadd x0, sp, #0\nmovz x1, #1\nbl _poll\nldrh w9, [sp, #6]\nadd sp, sp, #16\ncmp w0, #0\ncsel w0, w0, w9, lt\n"),
        Import::SocketNonblocking => source.push_str("sub sp, sp, #16\nmovz x9, #1\nstr w9, [sp, #8]\nadd x9, sp, #8\nstr x9, [sp]\nmovz x1, #26238\nmovk x1, #32772, lsl #16\nbl _ioctl\nadd sp, sp, #16\n"),
        Import::ProcessWait => source.push_str("cmp w0, #0\nb.gt 1f\nmovz x0, #65535\nmovk x0, #65535, lsl #16\ncbz xzr, 2f\n1:\nsub sp, sp, #16\nstr wzr, [sp]\nmov w2, w1\nadd x1, sp, #0\nbl _waitpid\nmov w0, w0\nldr w9, [sp]\nadd sp, sp, #16\ncmp w0, #0\ncsel w9, w9, wzr, gt\nmovz x10, #32\nlslv x9, x9, x10\norr x0, x0, x9\n2:\n"),
        Import::ProcessTerminate => source.push_str("cmp w0, #0\nb.gt 1f\nmovz x0, #65535\nmovk x0, #65535, lsl #16\ncbz xzr, 2f\n1:\nmovz x9, #15\nmovz x10, #9\ncmp w1, #0\ncsel w1, w9, w10, eq\nbl _kill\n2:\n"),
        Import::ProcessExit => source.push_str("bl __exit\nbrk #0\n"),
        Import::ProcessPause => source.push_str("mov w2, w0\ncmp w2, #0\nmovz x9, #65535\nmovk x9, #32767, lsl #16\ncsel w2, w2, w9, ge\nmovz x0, #0\nmovz x1, #0\nbl _poll\n"),
        Import::ProcessBlockTermination => source.push_str("sub sp, sp, #16\nmovz x9, #16386\nstr w9, [sp]\nmovz x0, #1\nadd x1, sp, #0\nmovz x2, #0\nbl _sigprocmask\nadd sp, sp, #16\n"),
        Import::ProcessTerminationPending => source.push_str("sub sp, sp, #16\nstr wzr, [sp]\nadd x0, sp, #0\nbl _sigpending\nldr w9, [sp]\nadd sp, sp, #16\ncmp w0, #0\ncsel w0, w9, w0, eq\n"),
        Import::RegularFileLength => {
            // The arm64 Darwin SDK defines a 144-byte struct stat. fstat
            // initializes it on success, with UInt16 mode at 4 and off_t at 96.
            source.push_str("sub sp, sp, #144\nadd x1, sp, #0\nbl _fstat\ncmp w0, #0\nb.ne 1f\nldrh w9, [sp, #4]\nmovz x10, #61440\nand x9, x9, x10\nmovz x10, #32768\ncmp x9, x10\nb.ne 1f\nldr x0, [sp, #96]\ncmp x0, #0\nb.ge 2f\n1:\n");
            immediate(source, 0, u64::MAX);
            source.push_str("2:\nadd sp, sp, #144\n");
        }
        Import::DnsResolveIpv4 | Import::DnsResolveIpv6 => {
            dns_template(source, operation.dns_family().expect("DNS binding"));
        }
        Import::WallClockSeconds => source.push_str("movz x0, #0\nbl _time\n"),
        Import::ProcessArgc => source.push_str("bl __NSGetArgc\nldr w0, [x0]\n"),
        Import::ProcessCopyArg => source.push_str(PROCESS_COPY),
        Import::ProcessImageUuid => source.push_str(include_str!("process_image_uuid.s")),
        Import::ProcessRun => {
            source.push_str("mov x1, x2\nmov x2, x3\n");
            source.push_str(include_str!("process_run.s"));
        }
        Import::DarwinSubprocessReplace => source.push_str(include_str!("darwin_subprocess.s")),
        Import::DarwinSubprocessSpawnStdio => source.push_str(include_str!("darwin_spawn_stdio.s")),
        Import::MemoryMap => {
            source.push_str("cbz x0, 1f\nlsr x9, x0, #63\ncbnz x9, 1f\nstr x0, [sp, #-16]!\nmov x1, x0\nmovz x0, #0\nmovz x2, #3\nmovz x3, #4098\n");
            immediate(source, 4, u64::MAX);
            source.push_str("movz x5, #0\nbl _mmap\nldr x1, [sp], #16\n");
            immediate(source, 9, u64::MAX);
            source.push_str("cmp x0, x9\nb.ne 2f\n1:\nmovz x0, #0\nmovz x1, #0\n2:\n");
        }
        Import::MemoryUnmap => source.push_str("cbz x1, 1f\nbl _munmap\ncmp w0, #0\nb.eq 1f\nb Ladapter_trap\n1:\n"),
        _ if crate::host::emit_security_projection(source, operation) => {}
        _ if crate::host::emit_sqlite_projection(source, operation) => {}
        _ => {
            let symbol = operation.symbol().ok_or("missing host adapter template")?;
            writeln!(source, "bl {symbol}").unwrap();
        }
    }
    if operation
        .external_abi()
        .is_some_and(|abi| abi.result == crate::ir::Ty::Unsigned(32))
        && !matches!(operation, Import::ErrnoValue | Import::ProcessRun)
        && operation.dns_family().is_none()
    {
        source.push_str("mov w0, w0\n");
    }
    if let Some(failure) = failure {
        source.push_str("cbz xzr, Lpath_done\nLpath_failed:\n");
        immediate(source, 0, failure);
        source.push_str("Lpath_done:\n");
    }
    Ok(())
}

fn dns_template(source: &mut String, family: u32) {
    let (socket_extent, address_range) = if family == 2 { (16, 4..8) } else { (28, 8..28) };
    let output_extent = address_range.end - address_range.start;
    source.push_str(
        "cmp x1, #2\nb.hs 1f\nb Ladapter_trap\n1:\ncmp x1, #254\nb.ls 1f\nb Ladapter_trap\n1:\n",
    );
    path_guard(source, 0, 1, false);
    writeln!(
        source,
        "cmp x3, #{output_extent}\nb.eq 1f\nb Ladapter_trap\n1:\nsub sp, sp, #64"
    )
    .unwrap();
    for offset in [0, 8, 16, 24, 32, 40, 48] {
        writeln!(source, "str xzr, [sp, #{offset}]").unwrap();
    }
    writeln!(
        source,
        "str x2, [sp, #56]\nmovz x9, #{family}\nstr w9, [sp, #4]\nmovz x9, #1\nstr w9, [sp, #8]"
    )
    .unwrap();
    source.push_str("movz x1, #0\nadd x2, sp, #0\nadd x3, sp, #48\nbl _getaddrinfo\nmov w0, w0\ncbnz x0, Ldns_done\nldr x12, [sp, #48]\ncbz x12, Ldns_empty\n");
    writeln!(source, "ldr w9, [x12, #4]\ncmp x9, #{family}\nb.ne Ldns_malformed\nldr w9, [x12, #16]\ncmp x9, #{socket_extent}\nb.ne Ldns_malformed").unwrap();
    source.push_str("ldr x13, [x12, #32]\ncbz x13, Ldns_malformed\nldrh w9, [x13]\n");
    writeln!(
        source,
        "movz x10, #{}\ncmp x9, x10\nb.ne Ldns_malformed\nldr x14, [sp, #56]",
        family << 8 | socket_extent
    )
    .unwrap();
    for (output, address) in address_range.step_by(4).enumerate() {
        writeln!(
            source,
            "ldr w9, [x13, #{address}]\nstr w9, [x14, #{}]",
            4 * output
        )
        .unwrap();
    }
    source.push_str("movz x9, #0\ncbz xzr, Ldns_release\nLdns_malformed:\n");
    immediate(source, 9, u32::MAX.into());
    source.push_str("Ldns_release:\nstr x9, [sp, #56]\nmov x0, x12\nbl _freeaddrinfo\nldr x0, [sp, #56]\ncbz xzr, Ldns_done\nLdns_empty:\n");
    immediate(source, 0, u32::MAX.into());
    source.push_str("Ldns_done:\nadd sp, sp, #64\n");
}

fn immediate(source: &mut String, register: usize, value: u64) {
    writeln!(source, "movz x{register}, #{}", value & 0xffff).unwrap();
    for shift in [16, 32, 48] {
        let halfword = value >> shift & 0xffff;
        if halfword != 0 {
            writeln!(source, "movk x{register}, #{halfword}, lsl #{shift}").unwrap();
        }
    }
}

fn path_guard(source: &mut String, base: usize, length: usize, checked: bool) {
    let failure = if checked {
        "cbz xzr, Lpath_failed"
    } else {
        "b Ladapter_trap"
    };
    writeln!(
        source,
        "cbnz x{length}, 1f\n{failure}\n1:\nsub x9, x{length}, #1\nldrb w9, [x{base}, x9, lsl #0]\ncbz x9, 2f\n{failure}\n2:",
    ).unwrap();
}

const PROCESS_COPY: &str = "
    str x0, [sp, #-16]!
    str x1, [sp, #-16]!
    str x2, [sp, #-16]!
    bl __NSGetArgc
    ldr w0, [x0]
    ldr x9, [sp, #32]
    cmp x9, x0
    b.hs 3f
    bl __NSGetArgv
    ldr x0, [x0]
    ldr x2, [sp], #16
    ldr x1, [sp], #16
    ldr x9, [sp], #16
    ldr x3, [x0, x9, lsl #3]
    movz x4, #0
1:
    cmp x4, x2
    b.hs 2f
    ldrb w5, [x3, x4, lsl #0]
    strb w5, [x1, x4, lsl #0]
    add x4, x4, #1
    cbnz x5, 1b
    mov x0, x4
    cbz xzr, 4f
2:
    add x0, x2, #1
    cbz xzr, 4f
3:
    add sp, sp, #48
    movz x0, #0
4:
";

#[cfg(test)]
mod security_tests {
    use super::*;

    #[test]
    fn rejects_changed_tls_callback_pointers_and_transport_imports() {
        let approved = adapter(HostCall::External(Import::SslAttachSocket)).unwrap();
        let imports: BTreeMap<_, _> = approved.imports.iter().copied().collect();
        let text = &approved.code.text;
        let matches = |text: &[u8], external_calls| {
            let image = ScopedImage {
                image: crate::linked::PureImage {
                    text,
                    evidence: &[],
                    entry: 0,
                },
                external_calls,
            };
            approved.matches(&image, approved.first_call, 0..text.len(), None)
        };
        assert!(matches(text, imports.clone()).is_some());

        let callback_pointers: Vec<_> = (0..approved.first_call)
            .step_by(4)
            .filter(|&at| word_at(text, at).unwrap() & 0x9f00_0000 == 0x1000_0000)
            .collect();
        assert_eq!(callback_pointers.len(), 2);
        for at in callback_pointers {
            let mut changed = text.clone();
            let instruction = word_at(text, at).unwrap() ^ (1 << 5);
            changed[at..at + 4].copy_from_slice(&instruction.to_le_bytes());
            assert!(matches(&changed, imports.clone()).is_none());
        }

        let receive = imports
            .iter()
            .find_map(|(&at, &import)| (import == Import::Recv).then_some(at))
            .unwrap();
        let mut redirected = imports;
        redirected.insert(receive, Import::SendNoSignal);
        assert!(matches(text, redirected).is_none());
    }
}
