// Copyright Bret Taylor

//! Check the host call sites of an x86-64 macOS image.
//!
//! The private lowering reaches each host operation through an audited
//! adapter, which the image check binds by digest and loader symbols. A
//! self-hosted site projects operand slots to the adapter's registers and its
//! results back to operand slots. This module regenerates each such site's
//! exact instructions from the approved source operation and compares them
//! with the linked text. A bootstrap image is the regenerated object of its
//! program, whose lowering names the extent of each site.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    ops::Range,
};

use super::super::{
    CallSite, InlineChannel, LinkedFunctions, block_calls,
    native_host::{HostSites, host_premises},
};
use super::{Bound, bind_scoped};
use crate::{
    host::Import,
    ir::{Callee, ChannelEnd, MutexOperation, Program, Ty},
    macho_amd64::{self, Lowering, SelfHosted},
    target::Target,
};
use truss::digest::{Digest, sha256};

// RAX, RCX, RDX, RSI, RDI, and R11 by their encodings.
const RAX: u8 = 0;
const RCX: u8 = 1;
const RDX: u8 = 2;
const RSP: u8 = 4;
const RSI: u8 = 6;
const RDI: u8 = 7;
const R11: u8 = 11;
// The SysV argument registers and the private result registers.
const ARGUMENTS: [u8; 6] = [RDI, RSI, RDX, RCX, 8, 9];
const RESULTS: [u8; 8] = [RAX, RDX, RCX, RSI, RDI, 8, 9, 10];
const JUMP: u8 = 0;
const ZERO: u8 = 0x84;
const NONZERO: u8 = 0x85;
const POP_RAX: [u8; 5] = [0x58, 0x48, 0x83, 0xc4, 0x08]; // pop rax; add rsp, 8

// A task context holds its thread, cancellation word, inputs, and outputs.
const TASK_INPUT_WORD: u32 = 2;
const TASK_OUTPUT_WORD: u32 = TASK_INPUT_WORD + 8;
const TASK_CONTEXT_BYTES: u64 = 8 * (TASK_OUTPUT_WORD as u64 + 8);
const TASK_CANCELLATION_OFFSET: u32 = 8;
// A mutex context holds its lock, references, predicate thunk, and state.
const MUTEX_REFS_WORD: u32 = 1;
const MUTEX_INVARIANT_WORD: u32 = 2;
const MUTEX_STATE_WORD: u32 = 3;
const MUTEX_CANDIDATE_WORDS: u32 = 8;
const MUTEX_CANDIDATE_BYTES: u32 = 8 * MUTEX_CANDIDATE_WORDS;
const MUTEX_CONTEXT_BYTES: u64 = (8 * MUTEX_STATE_WORD + MUTEX_CANDIDATE_BYTES) as u64;
const MUTEX_SCRATCH: u32 = MUTEX_CANDIDATE_BYTES + 16;
const MUTEX_HANDLE: u32 = MUTEX_CANDIDATE_BYTES;
const MUTEX_OUTCOME: u32 = MUTEX_CANDIDATE_BYTES + 8;
const MUTEX_INVARIANT_REJECTED: u64 = 0;
const MUTEX_ALLOCATION_FAILED: u64 = 1;
const MUTEX_UPDATED: u64 = 0;
const MUTEX_BUSY: u64 = 1;
const MUTEX_REJECTED: u64 = 2;
const CHANNEL_SENDER_CLOSED: u32 = 16;
const CHANNEL_RECEIVER_CLOSING: u32 = 24;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Operation {
    External(Import),
    ReadByte,
    WriteByte,
    WriteErrorByte,
    ParallelEach { shared: bool },
    Spawn { inputs: u32, outputs: u32, cancellable: bool },
    Join { outputs: u32 },
    ObserveCancellation,
    PublishCancellation,
    MutexCreate { width: u32 },
    MutexShare,
    MutexUpdate { width: u32 },
    MutexSnapshot { width: u32 },
    MutexRelease,
    ChannelCreate { stride: u32 },
    ChannelSend { stride: u32 },
    ChannelReceive { stride: u32 },
    ChannelRequestClose,
    ChannelCloseSender,
    ChannelReclaim { stride: u32 },
}

impl Operation {
    fn name(self) -> &'static str {
        match self {
            Self::External(import) => import.name(),
            Self::ReadByte => "byte_read",
            Self::WriteByte => "byte_write",
            Self::WriteErrorByte => "byte_write_error",
            Self::ParallelEach { .. } => "parallel_each",
            Self::Spawn { .. } => "spawn",
            Self::Join { .. } => "join",
            Self::ObserveCancellation => "cancellation_requested",
            Self::PublishCancellation => "request_cancellation",
            Self::MutexCreate { .. } => "mutex_create",
            Self::MutexShare => "mutex_share",
            Self::MutexUpdate { .. } => "mutex_update",
            Self::MutexSnapshot { .. } => "mutex_snapshot",
            Self::MutexRelease => "mutex_release",
            Self::ChannelCreate { .. } => "channel_create",
            Self::ChannelSend { .. } => "channel_send",
            Self::ChannelReceive { .. } => "channel_receive",
            Self::ChannelRequestClose => "channel_request_close",
            Self::ChannelCloseSender => "channel_close_sender",
            Self::ChannelReclaim { .. } => "channel_reclaim",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Reach {
    Adapter(&'static str),
    // The approved worker, predicate, or update function of the operation.
    Callback,
}

/// The exact instructions of one site. Each call's displacement is zero.
#[derive(Default)]
struct Site {
    code: Vec<u8>,
    calls: Vec<(usize, Reach)>,
}

impl Site {
    fn emit(&mut self, bytes: &[u8]) {
        self.code.extend_from_slice(bytes);
    }

    fn word(&mut self, value: u32) {
        self.emit(&value.to_le_bytes());
    }

    // An instruction with a 64-bit register operand and [base + disp32].
    fn access(&mut self, opcode: u8, register: u8, base: u8, offset: u32) {
        self.emit(&[
            0x48 | (register >> 3) << 2 | base >> 3,
            opcode,
            0x80 | (register & 7) << 3 | base & 7,
        ]);
        if base & 7 == RSP {
            self.emit(&[0x24]);
        }
        self.word(offset);
    }

    fn load(&mut self, into: u8, base: u8, offset: u32) {
        self.access(0x8b, into, base, offset);
    }

    fn store(&mut self, source: u8, base: u8, offset: u32) {
        self.access(0x89, source, base, offset);
    }

    fn address(&mut self, into: u8, base: u8, offset: u32) {
        self.access(0x8d, into, base, offset);
    }

    fn mov(&mut self, into: u8, source: u8) {
        self.emit(&[
            0x48 | (source >> 3) << 2 | into >> 3,
            0x89,
            0xc0 | (source & 7) << 3 | into & 7,
        ]);
    }

    fn immediate(&mut self, into: u8, value: u64) {
        self.emit(&[0x48 | into >> 3, 0xb8 | into & 7]);
        self.emit(&value.to_le_bytes());
    }

    // Push a register into a 16-byte operand slot.
    fn push(&mut self, register: u8) {
        self.emit(&[0x48, 0x83, 0xec, 0x08]); // sub rsp, 8
        if register >= 8 {
            self.emit(&[0x41]);
        }
        self.emit(&[0x50 | register & 7]);
    }

    fn push_results(&mut self, words: u32) {
        for &register in &RESULTS[..words as usize] {
            self.push(register);
        }
    }

    fn reserve(&mut self, bytes: u32) {
        self.emit(&[0x48, 0x81, 0xec]); // sub rsp, imm32
        self.word(bytes);
    }

    fn release(&mut self, bytes: u32) {
        self.emit(&[0x48, 0x81, 0xc4]); // add rsp, imm32
        self.word(bytes);
    }

    fn drop_arguments(&mut self, slots: u32) {
        if slots != 0 {
            self.release(16 * slots);
        }
    }

    fn test(&mut self, register: u8) {
        self.emit(&[
            0x48 | 5 * (register >> 3),
            0x85,
            0xc0 | 9 * (register & 7),
        ]);
    }

    // A rel32 branch to a later instruction of the site.
    fn branch(&mut self, condition: u8) -> usize {
        if condition == JUMP {
            self.emit(&[0xe9]);
        } else {
            self.emit(&[0x0f, condition]);
        }
        self.word(0);
        self.code.len() - 4
    }

    fn patch(&mut self, site: usize) {
        let displacement = (self.code.len() - (site + 4)) as u32;
        self.code[site..site + 4].copy_from_slice(&displacement.to_le_bytes());
    }

    // lea register, [rip + rel32] of a thunk later in the site.
    fn thunk(&mut self, register: u8) -> usize {
        self.emit(&[
            0x48 | (register >> 3) << 2,
            0x8d,
            0x05 | (register & 7) << 3,
        ]);
        self.word(0);
        self.code.len() - 4
    }

    fn call(&mut self, reach: Reach) {
        self.calls.push((self.code.len(), reach));
        self.emit(&[0xe8, 0, 0, 0, 0]);
    }

    fn host(&mut self, adapter: &'static str) {
        self.call(Reach::Adapter(adapter));
    }

    fn callback(&mut self, parameters: u32) {
        self.call(Reach::Callback);
        self.drop_arguments(parameters);
    }

    fn ret(&mut self) {
        self.emit(&[0xc3]);
    }

    // A SysV call of an adapter with the flattened argument words. Words
    // beyond the sixth travel in an aligned area beneath the return address.
    fn external(&mut self, import: Import) -> Result<(), String> {
        let abi = import
            .external_abi()
            .ok_or("invalid native external import")?;
        let arguments = abi.params.iter().map(|ty| ty.words()).sum::<usize>() as u32;
        let stacked = arguments.saturating_sub(6);
        let outgoing = 8 * (stacked + stacked % 2);
        if stacked % 2 == 1 {
            self.emit(&[0x48, 0x83, 0xec, 0x08]); // sub rsp, 8
        }
        let mut pushed = 8 * (stacked % 2);
        for index in (6..arguments).rev() {
            self.emit(&[0xff, 0xb4, 0x24]); // push qword [rsp + disp32]
            self.word(16 * (arguments - index - 1) + pushed);
            pushed += 8;
        }
        for (index, &register) in ARGUMENTS.iter().enumerate().take(arguments as usize) {
            self.load(register, RSP, 16 * (arguments - index as u32 - 1) + outgoing);
        }
        self.host(import.name());
        // The SysV ABI leaves the bits above a narrow result undefined.
        match abi.result {
            Ty::Unsigned(32) => self.emit(&[0x89, 0xc0]), // mov eax, eax
            Ty::Unsigned(8) => self.emit(&[0x0f, 0xb6, 0xc0]), // movzx eax, al
            _ => {}
        }
        if outgoing != 0 {
            self.release(outgoing);
        }
        self.drop_arguments(arguments);
        self.push_results(abi.result.words() as u32);
        Ok(())
    }

    fn spawn(&mut self, inputs: u32, outputs: u32, cancellable: bool) {
        self.reserve(16);
        self.immediate(RDI, TASK_CONTEXT_BYTES);
        self.host("runtime_map");
        self.test(RAX);
        let map_failed = self.branch(ZERO);
        self.store(RAX, RSP, 0);
        for index in 0..inputs {
            self.load(RCX, RSP, 16 * (inputs - index));
            self.store(RCX, RAX, 8 * (TASK_INPUT_WORD + index));
        }
        self.mov(RSI, RAX);
        let thunk = self.thunk(RDI);
        self.host("runtime_thread_spawn");
        self.test(RAX);
        let spawn_failed = self.branch(ZERO);
        self.load(RCX, RSP, 0);
        self.store(RAX, RCX, 0);
        self.mov(RAX, RCX);
        let succeeded = self.branch(JUMP);
        self.patch(spawn_failed);
        self.load(RDI, RSP, 0);
        self.immediate(RSI, TASK_CONTEXT_BYTES);
        self.host("runtime_unmap");
        self.immediate(RAX, 0);
        self.patch(map_failed);
        self.patch(succeeded);
        self.drop_arguments(inputs + 1);
        self.push(RAX);
        let skip = self.branch(JUMP);

        // The worker thunk receives the task context in RDI.
        self.patch(thunk);
        self.reserve(24);
        self.store(RDI, RSP, 0);
        for index in 0..inputs {
            self.load(RAX, RDI, 8 * (TASK_INPUT_WORD + index));
            self.push(RAX);
        }
        if cancellable {
            self.address(RAX, RDI, TASK_CANCELLATION_OFFSET);
            self.push(RAX);
        }
        self.callback(inputs + u32::from(cancellable));
        self.load(R11, RSP, 0);
        for index in 0..outputs {
            self.store(RESULTS[index as usize], R11, 8 * (TASK_OUTPUT_WORD + index));
        }
        self.release(24);
        self.ret();
        self.patch(skip);
    }

    fn join(&mut self, outputs: u32) {
        self.load(RAX, RSP, 0);
        self.load(RDI, RAX, 0);
        self.host("runtime_thread_join");
        self.load(RDI, RSP, 0);
        self.drop_arguments(1);
        for index in 0..outputs {
            self.load(RAX, RDI, 8 * (TASK_OUTPUT_WORD + index));
            self.push(RAX);
        }
        self.immediate(RSI, TASK_CONTEXT_BYTES);
        self.host("runtime_unmap");
    }

    fn cancellation(&mut self, publish: bool) {
        self.emit(&POP_RAX);
        // Aligned x86-64 loads and stores supply acquire and release ordering.
        if publish {
            self.immediate(RCX, 1);
            self.store(RCX, RAX, TASK_CANCELLATION_OFFSET);
        } else {
            self.load(RAX, RAX, 0);
            self.push(RAX);
        }
    }

    fn parallel(&mut self, shared: bool) {
        let width = if shared { 6 } else { 4 };
        let pass = width - 2;
        let scratch = 48;
        self.reserve(scratch);
        for index in 0..pass {
            let operand = if index < 2 { index } else { index + 2 };
            self.load(RAX, RSP, scratch + 16 * (width - 1 - operand));
            self.store(RAX, RSP, 8 * index);
        }
        self.mov(RSI, RSP);
        let thunk = self.thunk(RDI);
        self.host("runtime_thread_spawn");
        self.test(RAX);
        let failed = self.branch(ZERO);
        self.store(RAX, RSP, 32);
        self.mov(R11, RSP);
        for index in 0..pass {
            self.load(RAX, R11, scratch + 16 * (width - 3 - index));
            self.push(RAX);
        }
        self.callback(pass);
        self.load(RDI, RSP, 32);
        self.host("runtime_thread_join");
        self.immediate(RAX, 1);
        self.patch(failed);
        self.drop_arguments(width + scratch / 16);
        self.push(RAX);
        let skip = self.branch(JUMP);

        self.patch(thunk);
        self.reserve(8);
        for index in 0..pass {
            self.load(RAX, RDI, 8 * index);
            self.push(RAX);
        }
        self.callback(pass);
        self.release(8);
        self.ret();
        self.patch(skip);
    }

    fn channel_create(&mut self, stride: u32) {
        self.load(RDI, RSP, 0);
        self.immediate(RSI, u64::from(stride));
        self.host("runtime_channel_create");
        self.test(RAX);
        let failed = self.branch(ZERO);
        self.mov(RCX, RDX);
        self.mov(RSI, RAX);
        self.mov(RDI, RDX);
        self.mov(RDX, RAX);
        self.immediate(RAX, 0);
        let done = self.branch(JUMP);
        self.patch(failed);
        self.immediate(RAX, 1);
        self.immediate(RCX, 0);
        self.immediate(RSI, 0);
        self.immediate(RDI, 0);
        self.patch(done);
        self.drop_arguments(1);
        self.push_results(5);
    }

    fn buffer_results(&mut self, width: u32, present: bool, reverse: bool) {
        for index in 0..width {
            let into = RESULTS[index as usize + 1];
            if present {
                let word = if reverse {
                    MUTEX_CANDIDATE_WORDS - 1 - index
                } else {
                    index
                };
                self.load(into, RSP, 8 * word);
            } else {
                self.immediate(into, 0);
            }
        }
    }

    fn channel_payload(&mut self, send: bool, stride: u32) {
        let width = stride.div_ceil(8);
        let scratch = width.div_ceil(2) * 16;
        self.reserve(scratch);
        if send {
            // Checked sends stage the payload before the endpoint descriptor.
            for index in 0..width {
                self.load(RAX, RSP, scratch + 16 * (width + 1 - index));
                self.store(RAX, RSP, 8 * index);
            }
        }
        self.load(RDI, RSP, scratch + 16);
        self.load(RSI, RSP, scratch);
        self.mov(RDX, RSP);
        self.immediate(RCX, u64::from(stride));
        self.host(if send {
            "runtime_channel_send"
        } else {
            "runtime_channel_receive"
        });
        self.test(RAX);
        let no_payload = self.branch(if send { ZERO } else { NONZERO });
        self.buffer_results(width, true, false);
        let done = self.branch(JUMP);
        self.patch(no_payload);
        self.buffer_results(width, false, false);
        self.patch(done);
        self.drop_arguments(if send { width } else { 0 } + 2 + scratch / 16);
        self.push_results(width + 1);
    }

    // Aligned x86-64 stores release all earlier payload writes.
    fn channel_flag(&mut self, offset: u32) {
        self.load(RDI, RSP, 16);
        self.immediate(RAX, 1);
        self.store(RAX, RDI, offset);
        self.drop_arguments(2);
    }

    fn channel_reclaim(&mut self, stride: u32) {
        self.load(RDI, RSP, 16);
        self.load(RSI, RSP, 0);
        self.immediate(RDX, u64::from(stride));
        self.host("runtime_channel_reclaim");
        self.test(RAX);
        let reclaimed = self.branch(ZERO);
        self.load(RDX, RSP, 16);
        self.load(RCX, RSP, 0);
        let done = self.branch(JUMP);
        self.patch(reclaimed);
        self.immediate(RDX, 0);
        self.immediate(RCX, 0);
        self.patch(done);
        self.drop_arguments(2);
        self.push_results(3);
    }

    fn candidate_copy(&mut self, width: u32, write_state: bool) {
        for index in 0..width {
            let shared = 8 * (MUTEX_STATE_WORD + index);
            let local = 8 * (MUTEX_CANDIDATE_WORDS - 1 - index);
            if write_state {
                self.load(RAX, RSP, local);
                self.store(RAX, RDX, shared);
            } else {
                self.load(RAX, RDX, shared);
                self.store(RAX, RSP, local);
            }
        }
    }

    // Field zero is at the highest address of the private candidate.
    fn mutex_callback(&mut self) {
        self.address(RAX, RSP, MUTEX_CANDIDATE_BYTES - 8);
        self.push(RAX);
        self.callback(1);
    }

    fn mutex_create(&mut self, width: u32) {
        self.reserve(MUTEX_CANDIDATE_BYTES);
        for index in 0..width {
            self.load(RAX, RSP, MUTEX_CANDIDATE_BYTES + 16 * (width - 1 - index));
            self.store(RAX, RSP, 8 * (MUTEX_CANDIDATE_WORDS - 1 - index));
        }
        self.mutex_callback();
        self.test(RAX);
        let invalid = self.branch(ZERO);
        self.immediate(RDI, MUTEX_CONTEXT_BYTES);
        self.host("runtime_map");
        self.test(RAX);
        let unavailable = self.branch(ZERO);
        self.mov(RDX, RAX);
        self.immediate(RAX, 1);
        self.store(RAX, RDX, 8 * MUTEX_REFS_WORD);
        let thunk = self.thunk(RAX);
        self.store(RAX, RDX, 8 * MUTEX_INVARIANT_WORD);
        self.candidate_copy(width, true);
        self.immediate(RAX, 0);
        let created = self.branch(JUMP);
        self.patch(invalid);
        self.immediate(RDX, MUTEX_INVARIANT_REJECTED);
        let rejected = self.branch(JUMP);
        self.patch(unavailable);
        self.immediate(RDX, MUTEX_ALLOCATION_FAILED);
        self.patch(rejected);
        self.immediate(RAX, 1);
        self.patch(created);
        self.drop_arguments(width + MUTEX_CANDIDATE_BYTES / 16);
        self.push_results(2);
        let skip = self.branch(JUMP);

        // The predicate thunk receives the candidate in RDI.
        self.patch(thunk);
        self.reserve(8);
        self.push(RDI);
        self.callback(1);
        self.release(8);
        self.ret();
        self.patch(skip);
    }

    fn mutex_candidate(&mut self, update: bool, width: u32) {
        self.load(RDI, RSP, 0);
        self.reserve(MUTEX_SCRATCH);
        self.store(RDI, RSP, MUTEX_HANDLE);
        self.host("runtime_mutex_try_lock");
        self.test(RAX);
        let busy = self.branch(ZERO);
        self.load(RDX, RSP, MUTEX_HANDLE);
        self.candidate_copy(width, false);
        if update {
            self.mutex_callback();
            self.load(RDX, RSP, MUTEX_HANDLE);
            self.address(RDI, RSP, MUTEX_CANDIDATE_BYTES - 8);
            // Call the constructor's predicate through its private thunk.
            self.load(RAX, RDX, 8 * MUTEX_INVARIANT_WORD);
            self.emit(&[0xff, 0xd0]); // call rax
            self.test(RAX);
            let invalid = self.branch(ZERO);
            self.load(RDX, RSP, MUTEX_HANDLE);
            self.candidate_copy(width, true);
            self.immediate(RAX, MUTEX_UPDATED);
            let outcome = self.branch(JUMP);
            self.patch(invalid);
            self.immediate(RAX, MUTEX_REJECTED);
            self.patch(outcome);
            self.store(RAX, RSP, MUTEX_OUTCOME);
        }
        self.load(RDI, RSP, MUTEX_HANDLE);
        self.host("runtime_mutex_unlock");
        if update {
            self.load(RAX, RSP, MUTEX_OUTCOME);
        } else {
            self.immediate(RAX, 1);
            self.buffer_results(width, true, true);
        }
        let done = self.branch(JUMP);
        self.patch(busy);
        self.immediate(RAX, if update { MUTEX_BUSY } else { 0 });
        if !update {
            self.buffer_results(width, false, true);
        }
        self.patch(done);
        self.drop_arguments(1 + MUTEX_SCRATCH / 16);
        self.push_results(if update { 1 } else { width + 1 });
    }

    fn mutex_share(&mut self) {
        self.load(RDI, RSP, 0);
        self.host("runtime_mutex_try_lock");
        self.test(RAX);
        let busy = self.branch(ZERO);
        self.load(RDI, RSP, 0);
        self.load(RAX, RDI, 8 * MUTEX_REFS_WORD);
        self.emit(&[0x48, 0xff, 0xc0]); // inc rax
        let overflow = self.branch(ZERO);
        self.store(RAX, RDI, 8 * MUTEX_REFS_WORD);
        self.immediate(RAX, 1);
        self.patch(overflow);
        self.store(RAX, RSP, 8);
        self.host("runtime_mutex_unlock");
        self.load(RAX, RSP, 8);
        self.test(RAX);
        let none = self.branch(ZERO);
        self.load(RDX, RSP, 0);
        let done = self.branch(JUMP);
        self.patch(busy);
        self.patch(none);
        self.immediate(RDX, 0);
        self.patch(done);
        self.drop_arguments(1);
        self.push_results(2);
    }

    fn mutex_release(&mut self) {
        self.load(RDI, RSP, 0);
        self.host("runtime_mutex_lock");
        self.load(RDI, RSP, 0);
        self.load(RAX, RDI, 8 * MUTEX_REFS_WORD);
        self.emit(&[0x48, 0xff, 0xc8]); // dec rax
        self.store(RAX, RDI, 8 * MUTEX_REFS_WORD);
        self.store(RAX, RSP, 8);
        self.host("runtime_mutex_unlock");
        self.load(RAX, RSP, 8);
        self.test(RAX);
        let live = self.branch(NONZERO);
        self.load(RDI, RSP, 0);
        self.immediate(RSI, MUTEX_CONTEXT_BYTES);
        self.host("runtime_unmap");
        self.patch(live);
        self.drop_arguments(1);
    }

    fn of(operation: Operation) -> Result<Self, String> {
        let mut site = Self::default();
        match operation {
            Operation::External(import) => site.external(import)?,
            Operation::ReadByte => {
                site.host("byte_read");
                site.push_results(1);
            }
            Operation::WriteByte | Operation::WriteErrorByte => {
                site.load(RDI, RSP, 0);
                site.host(operation.name());
                site.drop_arguments(1);
            }
            Operation::ParallelEach { shared } => site.parallel(shared),
            Operation::Spawn {
                inputs,
                outputs,
                cancellable,
            } => site.spawn(inputs, outputs, cancellable),
            Operation::Join { outputs } => site.join(outputs),
            Operation::ObserveCancellation => site.cancellation(false),
            Operation::PublishCancellation => site.cancellation(true),
            Operation::MutexCreate { width } => site.mutex_create(width),
            Operation::MutexShare => site.mutex_share(),
            Operation::MutexUpdate { width } => site.mutex_candidate(true, width),
            Operation::MutexSnapshot { width } => site.mutex_candidate(false, width),
            Operation::MutexRelease => site.mutex_release(),
            Operation::ChannelCreate { stride } => site.channel_create(stride),
            Operation::ChannelSend { stride } => site.channel_payload(true, stride),
            Operation::ChannelReceive { stride } => site.channel_payload(false, stride),
            Operation::ChannelRequestClose => site.channel_flag(CHANNEL_RECEIVER_CLOSING),
            Operation::ChannelCloseSender => site.channel_flag(CHANNEL_SENDER_CLOSED),
            Operation::ChannelReclaim { stride } => site.channel_reclaim(stride),
        }
        Ok(site)
    }

    // Whether the text at `start` is this site, with each call reaching its
    // adapter or the callback entry.
    fn matches(&self, image: &SelfHosted<'_>, start: usize, callback: Option<usize>) -> bool {
        let Some(linked) = image.text.get(start..start + self.code.len()) else {
            return false;
        };
        let mut previous = 0;
        for &(offset, reach) in &self.calls {
            if linked[previous..=offset] != self.code[previous..=offset] {
                return false;
            }
            let field = start + offset + 1;
            let displacement = i32::from_le_bytes(image.text[field..field + 4].try_into().unwrap());
            let Some(target) = (field + 4).checked_add_signed(displacement as isize) else {
                return false;
            };
            let reached = match reach {
                Reach::Adapter(name) => image
                    .adapters
                    .get(&target)
                    .is_some_and(|adapter| adapter.name == name),
                Reach::Callback => callback == Some(target),
            };
            if !reached {
                return false;
            }
            previous = offset + 5;
        }
        linked[previous..] == self.code[previous..]
    }
}

fn stride(element: crate::ir::Element) -> Result<u32, String> {
    element
        .bytes()
        .map(|bytes| bytes as u32)
        .ok_or_else(|| "invalid channel element stride".into())
}

// The host operation of a source call site, with any callback it names. A
// direct Truss call has none.
fn operation(program: &Program, site: CallSite) -> Result<Option<(Operation, Option<usize>)>, String> {
    let plain = |operation| Ok(Some((operation, None)));
    match site {
        CallSite::ChannelAllocate(element) => plain(Operation::ChannelCreate {
            stride: stride(element)?,
        }),
        CallSite::ChannelReclaim(Ty::ChannelEndpoint {
            element,
            end: ChannelEnd::Receiver,
        }) => plain(Operation::ChannelReclaim {
            stride: stride(element)?,
        }),
        CallSite::ChannelReclaim(_) => Err("invalid approved receiver layout".into()),
        CallSite::InlineChannel(channel) => plain(match channel {
            InlineChannel::Send(element) => Operation::ChannelSend {
                stride: stride(element)?,
            },
            InlineChannel::Receive(element) => Operation::ChannelReceive {
                stride: stride(element)?,
            },
            InlineChannel::RequestClose => Operation::ChannelRequestClose,
            InlineChannel::CloseSender => Operation::ChannelCloseSender,
        }),
        CallSite::Call(callee, _) => match callee {
            Callee::Function(_) => Ok(None),
            Callee::ParallelEach(id) => Ok(Some((
                Operation::ParallelEach {
                    shared: program.functions[id].parameters == 2,
                },
                Some(id),
            ))),
            Callee::Spawn { worker, .. } => {
                let child = &program.functions[worker];
                Ok(Some((
                    Operation::Spawn {
                        inputs: child.locals[0].words() as u32,
                        outputs: child.result.words() as u32,
                        cancellable: child.parameters == 2,
                    },
                    Some(worker),
                )))
            }
            Callee::Join { result, .. } => plain(Operation::Join {
                outputs: result.words() as u32,
            }),
            Callee::CancellationRequested => plain(Operation::ObserveCancellation),
            Callee::RequestCancellation { .. } => plain(Operation::PublishCancellation),
            Callee::Mutex(mutex) => {
                let Ty::Aggregate { id, .. } = mutex.handle() else {
                    return Err("missing verified mutex layout".into());
                };
                let width = program
                    .mutex_states
                    .get(&id)
                    .ok_or("unknown mutex layout")?
                    .words() as u32;
                Ok(Some(match mutex {
                    MutexOperation::Create { invariant, .. } => {
                        (Operation::MutexCreate { width }, Some(invariant))
                    }
                    MutexOperation::Share { .. } => (Operation::MutexShare, None),
                    MutexOperation::Update { callback, .. } => {
                        (Operation::MutexUpdate { width }, Some(callback))
                    }
                    MutexOperation::Snapshot { .. } => (Operation::MutexSnapshot { width }, None),
                    MutexOperation::Release { .. } => (Operation::MutexRelease, None),
                }))
            }
            Callee::External(import) => plain(Operation::External(import)),
            Callee::ReadByte => plain(Operation::ReadByte),
            Callee::WriteByte => plain(Operation::WriteByte),
            Callee::WriteErrorByte => plain(Operation::WriteErrorByte),
        },
    }
}

pub(crate) struct VerifiedSite {
    pub(crate) function: usize,
    pub(crate) range: Range<usize>,
    operation: Operation,
    /// The callback that a mutex construction or update names.
    pub(crate) callback: Option<usize>,
    // Each adapter call by its offset in the text.
    adapters: Vec<(usize, &'static str)>,
}

impl VerifiedSite {
    /// Whether the site constructs a mutex, rather than updating one.
    pub(crate) fn mutex_predicate(&self) -> Option<bool> {
        match self.operation {
            Operation::MutexCreate { .. } => Some(true),
            Operation::MutexUpdate { .. } => Some(false),
            _ => None,
        }
    }
}

/// Match every host site of the bound functions in source order.
pub(crate) fn verify_sites(
    image: &SelfHosted<'_>,
    program: &Program,
    bound: &Bound,
) -> Result<Vec<VerifiedSite>, String> {
    let LinkedFunctions { ranges, calls } = &bound.linked;
    let mut templates = BTreeMap::<Operation, Site>::new();
    let mut verified = Vec::new();
    for (&function, range) in ranges {
        let name = &program.functions[function].name;
        let mut source = Vec::new();
        block_calls(&program.functions[function].body, &mut source);
        // Every remaining call of the function, direct or to an adapter.
        let mut direct = calls[&function].iter().map(|call| range.start + call.offset);
        let mut hosted = bound.adapters.range(range.clone()).map(|(&at, _)| at).peekable();
        let mut pending = direct.next();
        let mut boundary = range.start;
        for expected in source {
            let Some((operation, callback)) = operation(program, expected)? else {
                let at = pending
                    .ok_or_else(|| format!("linked call order differs from approved function {name}"))?;
                if at < boundary {
                    return Err(format!("linked call order differs from approved function {name}"));
                }
                boundary = at + 5;
                pending = direct.next();
                continue;
            };
            let site = match templates.entry(operation) {
                std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert(Site::of(operation)?)
                }
            };
            let entry = callback.map(|id| ranges[&id].start);
            let differs = || {
                format!(
                    "linked {} site differs from approved function {name}",
                    operation.name()
                )
            };
            let start = match site.calls.iter().find(|(_, reach)| *reach != Reach::Callback) {
                // The first adapter call of the function locates the site.
                Some(&(offset, _)) => hosted
                    .peek()
                    .and_then(|at| at.checked_sub(offset))
                    .filter(|&start| start >= boundary && site.matches(image, start, entry))
                    .ok_or_else(differs)?,
                // A site without an adapter precedes the next call.
                None => {
                    let limit = [pending, hosted.peek().copied()]
                        .into_iter()
                        .flatten()
                        .min()
                        .unwrap_or(range.end);
                    (boundary..limit)
                        .find(|&start| {
                            start + site.code.len() <= limit && site.matches(image, start, entry)
                        })
                        .ok_or_else(differs)?
                }
            };
            let window = start..start + site.code.len();
            let mut adapters = Vec::new();
            for &(offset, reach) in &site.calls {
                let at = start + offset;
                match reach {
                    Reach::Adapter(adapter) => {
                        if hosted.next() != Some(at) {
                            return Err(differs());
                        }
                        adapters.push((at, adapter));
                    }
                    Reach::Callback => {
                        if pending != Some(at) {
                            return Err(differs());
                        }
                        pending = direct.next();
                    }
                }
            }
            boundary = window.end;
            verified.push(VerifiedSite {
                function,
                range: window,
                operation,
                callback,
                adapters,
            });
        }
        if pending.is_some() || hosted.next().is_some() {
            return Err(format!(
                "linked function {name} makes a call outside its approved sites"
            ));
        }
    }
    Ok(verified)
}

/// The host sites of a bootstrap image in source order. The image is the
/// regenerated object of the program, so the checked lowering supplies each
/// site's exact instructions, and every adapter call of a bound function
/// must lie in the site of a source host operation.
fn regenerated_sites(
    bytes: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
    bound: &Bound,
) -> Result<Vec<VerifiedSite>, String> {
    let generated = crate::native::darwin_amd64_sites(bytes, program, lock, source)?;
    let mut verified = Vec::new();
    for (&function, range) in &bound.linked.ranges {
        let name = &program.functions[function].name;
        let mut source = Vec::new();
        block_calls(&program.functions[function].body, &mut source);
        let mut emitted = generated.iter().filter(|site| site.function == function);
        let mut hosted = bound.adapters.range(range.clone());
        for expected in source {
            let Some((operation, callback)) = operation(program, expected)? else {
                continue;
            };
            let differs = || {
                format!(
                    "linked {} site differs from approved function {name}",
                    operation.name()
                )
            };
            // A direct call between two host sites reaches no adapter.
            let site = loop {
                let site = emitted.next().ok_or_else(differs)?;
                if site.source == expected {
                    break site;
                }
                if self::operation(program, site.source)?.is_some() || !site.adapters.is_empty() {
                    return Err(differs());
                }
            };
            for &(at, adapter) in &site.adapters {
                if !hosted.next().is_some_and(|(&linked, reached)| {
                    linked == at && reached.name == adapter
                }) {
                    return Err(differs());
                }
            }
            verified.push(VerifiedSite {
                function,
                range: site.range.clone(),
                operation,
                callback,
                adapters: site.adapters.clone(),
            });
        }
        if hosted.next().is_some()
            || emitted.any(|site| {
                !site.adapters.is_empty()
                    || !matches!(self::operation(program, site.source), Ok(None))
            })
        {
            return Err(format!(
                "linked function {name} makes a call outside its approved sites"
            ));
        }
    }
    Ok(verified)
}

// Check each mutex predicate and update against its approved candidate
// behavior, as the ARM64 transaction check does.
fn verify_mutex_transactions(
    image: &SelfHosted<'_>,
    program: &Program,
    bound: &Bound,
    sites: &[VerifiedSite],
) -> Result<String, String> {
    let callbacks: BTreeSet<_> = sites
        .iter()
        .filter_map(|site| Some((!site.mutex_predicate()?, site.callback?)))
        .collect();
    if !callbacks.iter().any(|&(update, _)| !update) || !callbacks.iter().any(|&(update, _)| update)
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
    for (update, id) in callbacks {
        let name = &program.functions[id].name;
        let role = if update { "update" } else { "predicate" };
        crate::native_validate::memory::verify_mutex_callback_amd64(
            image.text,
            program,
            id,
            &bound.linked,
            update,
            image.lowering,
        )
        .map_err(|error| {
            format!("linked mutex {role} {name} differs from the approved candidate behavior: {error}")
        })?;
        let range = &bound.linked.ranges[&id];
        writeln!(
            report,
            "mutex {role} {name} __text+{:#x}..{:#x}",
            range.start, range.end
        )
        .unwrap();
    }
    Ok(report)
}

/// Verify the host sites of a self-hosted image and report each one. A
/// mutex verification also checks each predicate and update callback.
pub(crate) fn verify_bytes(
    bytes: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
    mutex_transactions: bool,
) -> Result<String, String> {
    let image = super::open(bytes, program, lock, source)?;
    let bound = bind_scoped(&image, program)?;
    let sites = match image.lowering {
        Lowering::SelfHosted => verify_sites(&image, program, &bound)?,
        Lowering::Bootstrap => regenerated_sites(bytes, program, lock, source, &bound)?,
    };
    if sites.is_empty() {
        return Err("the linked call graph has no audited host sites".into());
    }
    let (instructions, arguments) = match image.lowering {
        Lowering::SelfHosted => ("exact", "on the operand stack"),
        Lowering::Bootstrap => ("regenerated", "in its frame and value registers"),
    };
    let mut report = format!(
        "verified {} linked host ABI sites\ntarget {}\n\
         scope {instructions} site instructions, audited adapter instructions, and resolved Darwin dylib targets in source-bound functions\n\
         premises each site is entered with its declared source arguments {arguments}, \
         live borrows and owned regions, and sufficient aligned writable stack\n",
        sites.len(),
        Target::DarwinAmd64.name(),
    );
    let mut assumptions = BTreeSet::new();
    let mut reached = 0;
    for site in &sites {
        let name = &program.functions[site.function].name;
        if site.adapters.is_empty() {
            let Range { start, end } = site.range;
            writeln!(
                report,
                "inline site {name} __text+{start:#x}..{end:#x} {}",
                site.operation.name()
            )
            .unwrap();
        }
        // An operation keeps the assumption of its ARM64 lowering, and its
        // adapter adds the loader symbols that it reaches.
        if let Operation::External(import) = site.operation {
            assumptions.insert(import.assumption());
        }
        for &(at, adapter) in &site.adapters {
            writeln!(report, "site {name} __text+{at:#x} {adapter}").unwrap();
            let adapter = crate::darwin_amd64::named(adapter).ok_or("unknown audited adapter")?;
            assumptions.extend(
                adapter
                    .calls
                    .iter()
                    .map(|&(_, symbol)| macho_amd64::symbol_assumption(symbol)),
            );
            reached += 1;
        }
    }
    if sites.iter().any(|site| site.callback.is_some() && site.mutex_predicate().is_some()) {
        report.push_str("premise a live mutex's private predicate pointer is the immutable thunk installed by its constructor\n");
    }
    if mutex_transactions {
        report.push_str(&verify_mutex_transactions(&image, program, &bound, &sites)?);
    }
    let reaches = |adapter: &str| {
        sites
            .iter()
            .any(|site| site.adapters.iter().any(|&(_, name)| name == adapter))
    };
    host_premises(
        &mut report,
        &assumptions,
        HostSites {
            pipe_no_signal: reaches("pipe_no_signal"),
            poll_batch: reaches("darwin_poll_batch"),
            environment_find: reaches("env_darwin_find"),
            subprocess_stdio: reaches("darwin_subprocess_spawn_stdio"),
            subprocess_replace: reaches("darwin_subprocess_replace"),
        },
    );
    writeln!(
        report,
        "resolved {reached} adapter sites in the bound call graph, {} audited adapters in the full image",
        image.adapters.len(),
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
