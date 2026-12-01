// Copyright Bret Taylor

//! Adapters from the private Truss ABI to the static Linux concurrency runtime.

use super::{
    CallSite, CallTarget, Callee, Expr, Syscall, Ty, VALUE_REGISTERS, Writer, frame_prologue, indirect_type,
};
use crate::ir::{ChannelEnd, ChannelOperation, Element, MutexOperation};

const TASK_CONTEXT_BYTES: usize = 144;
const TASK_INPUT_WORD: usize = 2;
const TASK_OUTPUT_WORD: usize = 10;
const MUTEX_CONTEXT_BYTES: usize = 88;
const MUTEX_STATE_WORD: usize = 3;

pub(super) fn operation(callee: Callee) -> bool {
    matches!(
        callee,
        Callee::Spawn { .. }
            | Callee::Join { .. }
            | Callee::RequestCancellation { .. }
            | Callee::CancellationRequested
            | Callee::ParallelEach(_)
            | Callee::Mutex(_)
    )
}

impl Writer<'_> {
    pub(super) fn concurrent_call(
        &mut self,
        callee: Callee,
        args: &[Expr],
        result: Ty,
        depth: usize,
    ) -> Result<(), String> {
        self.lower_concurrent_call(callee, args, result, depth)?;
        self.site(CallSite::call(callee, args));
        Ok(())
    }

    fn lower_concurrent_call(
        &mut self,
        callee: Callee,
        args: &[Expr],
        result: Ty,
        depth: usize,
    ) -> Result<(), String> {
        let destination = self.concurrent_destination(result)?;
        match (callee, args) {
            (Callee::Spawn { worker, .. }, [input]) => {
                self.spawn_task(worker, input, destination, depth)?;
            }
            (Callee::Join { .. }, [task]) => {
                self.join_task(task, result, destination, depth)?;
            }
            (Callee::RequestCancellation { .. }, [task]) => {
                self.value(task, depth)?;
                // The aligned store publishes the flag with x86 release ordering.
                self.emit(&[
                    0x48, 0x8b, 0x00, // mov rax, [rax] (task context)
                    0x48, 0xc7, 0x40, 8, 1, 0, 0, 0, // publish cancellation
                ]);
            }
            (Callee::CancellationRequested, [token]) => {
                self.value(token, depth)?;
                self.emit(&[0x48, 0x8b, 0x00]); // acquire the cancellation flag
                self.frame_word(0x89, 0, destination);
            }
            (Callee::ParallelEach(worker), [left, right]) => {
                self.parallel_each(worker, left, right, None, destination, depth)?;
            }
            (Callee::ParallelEach(worker), [left, right, shared]) => {
                self.parallel_each(worker, left, right, Some(shared), destination, depth)?;
            }
            (Callee::Mutex(operation), [argument]) => {
                self.mutex_operation(operation, argument, destination, depth)?;
            }
            _ => return Err("invalid amd64 concurrency arguments".into()),
        }
        self.concurrent_result(result, destination);
        Ok(())
    }

    fn reserve_words(&mut self, words: usize) -> Result<i32, String> {
        let padding = self.frame_extent.next_multiple_of(8) - self.frame_extent;
        self.reserve_frame(padding + 8 * words)
    }

    fn concurrent_destination(&mut self, result: Ty) -> Result<i32, String> {
        let slot = self.reserve_words(result.words())?;
        self.clear_words(slot, result.words());
        Ok(slot)
    }

    fn clear_words(&mut self, slot: i32, words: usize) {
        if words != 0 {
            self.emit(&[0x31, 0xc0]); // xor eax, eax
            for word in 0..words {
                self.frame_word(0x89, 0, word_offset(slot, word));
            }
        }
    }

    fn concurrent_result(&mut self, ty: Ty, slot: i32) {
        if indirect_type(ty) {
            for word in 0..ty.words() {
                self.frame_word(0x8b, 0, word_offset(slot, word));
                self.stack_word(0x89, 0, word);
            }
        } else if ty.words() == 0 {
            self.emit(&[0x31, 0xc0]);
        } else {
            for (word, &register) in VALUE_REGISTERS[..ty.words()].iter().enumerate() {
                self.frame_word(0x8b, register, word_offset(slot, word));
            }
        }
    }

    fn value_to_frame(&mut self, value: &Expr, slot: i32, depth: usize) -> Result<(), String> {
        let words = value.ty.words();
        if indirect_type(value.ty) {
            let temporary = self.indirect_temporary(value, depth)?;
            for word in 0..words {
                self.stack_word(0x8b, 0, word);
                self.frame_word(0x89, 0, word_offset(slot, word));
            }
            self.adjust_stack(0xc4, temporary);
        } else {
            self.value(value, depth)?;
            for (word, &register) in VALUE_REGISTERS[..words].iter().enumerate() {
                self.frame_word(0x89, register, word_offset(slot, word));
            }
        }
        Ok(())
    }

    fn copy_frame_words(&mut self, source: i32, destination: i32, words: usize) {
        for word in 0..words {
            self.frame_word(0x8b, 0, word_offset(source, word));
            self.frame_word(0x89, 0, word_offset(destination, word));
        }
    }

    fn store_tag(&mut self, slot: i32, tag: u8) {
        self.emit(&[0xb8, tag, 0, 0, 0]);
        self.frame_word(0x89, 0, slot);
    }

    fn copy_frame_to_context(&mut self, source: i32, first: usize, words: usize) {
        for word in 0..words {
            self.frame_word(0x8b, 0, word_offset(source, word));
            self.record_word(0x89, 0, first + word);
        }
    }

    fn copy_context_to_frame(&mut self, first: usize, destination: i32, words: usize) {
        for word in 0..words {
            self.record_word(0x8b, 0, first + word);
            self.frame_word(0x89, 0, word_offset(destination, word));
        }
    }

    fn map_concurrent_context(&mut self, bytes: usize) {
        self.emit(&[0xbf]); // mov edi, context extent
        self.emit(&(bytes as u32).to_le_bytes());
        self.linked_call(CallTarget::Host(Syscall::Map));
    }

    fn unmap_concurrent_context(&mut self, slot: i32, bytes: usize) {
        self.frame_word(0x8b, 7, slot);
        self.emit(&[0xbe]); // mov esi, context extent
        self.emit(&(bytes as u32).to_le_bytes());
        self.linked_call(CallTarget::Host(Syscall::Unmap));
    }

    fn start_worker(&mut self) -> usize {
        let thunk = self.branch(&[0x48, 0x8d, 0x3d]); // lea rdi, [rip + worker thunk]
        self.linked_call(CallTarget::Host(Syscall::ThreadSpawn));
        thunk
    }

    fn spawn_task(
        &mut self,
        worker: usize,
        input: &Expr,
        destination: i32,
        depth: usize,
    ) -> Result<(), String> {
        let worker_function = self
            .program
            .functions
            .get(worker)
            .ok_or("unknown amd64 task worker")?;
        let output = worker_function.result;
        let cancellable = worker_function.parameters == 2;
        let input_words = input.ty.words();
        if !(1..=7).contains(&input_words) || output.words() > 8 {
            return Err("task exceeds the amd64 native value ABI".into());
        }
        let saved_input = self.reserve_words(input_words)?;
        let context = self.reserve_words(1)?;
        self.value_to_frame(input, saved_input, depth)?;
        self.map_concurrent_context(TASK_CONTEXT_BYTES);
        self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
        let map_failed = self.branch(&[0x0f, 0x84]);
        self.frame_word(0x89, 0, context);
        self.emit(&[0x49, 0x89, 0xc2]); // mov r10, rax
        self.copy_frame_to_context(saved_input, TASK_INPUT_WORD, input_words);
        self.frame_word(0x8b, 6, context);
        let thunk = self.start_worker();
        self.emit(&[0x48, 0x85, 0xc0]); // test returned handle
        let started = self.branch(&[0x0f, 0x85]);
        self.unmap_concurrent_context(context, TASK_CONTEXT_BYTES);
        self.here(map_failed)?;
        self.store_tag(destination, 1);
        self.copy_frame_words(saved_input, destination + 8, input_words);
        let failed = self.branch(&[0xe9]);
        self.here(started)?;
        self.frame_word(0x8b, 10, context);
        self.record_word(0x89, 0, 0);
        self.frame_word(0x8b, 0, context);
        self.frame_word(0x89, 0, destination + 8);
        let complete = self.branch(&[0xe9]);
        self.here(thunk)?;
        self.worker_thunk(worker, TASK_INPUT_WORD, input_words, output, cancellable);
        self.here(complete)?;
        self.here(failed)?;
        Ok(())
    }

    fn worker_thunk(
        &mut self,
        worker: usize,
        first_input: usize,
        input_words: usize,
        output: Ty,
        cancellable: bool,
    ) {
        self.emit(&frame_prologue(16));
        self.frame_word(0x89, 7, -8); // save the SysV context
        let hidden = usize::from(indirect_type(output));
        let extent = 16 * (input_words + hidden + usize::from(cancellable)).div_ceil(2);
        self.adjust_stack(0xec, extent);
        self.emit(&[0x49, 0x89, 0xfa]); // mov r10, rdi
        if hidden != 0 {
            self.record_word(0x8d, 0, TASK_OUTPUT_WORD); // lea rax, [r10 + output]
            self.stack_word(0x89, 0, 0);
        }
        for word in 0..input_words {
            self.record_word(0x8b, 0, first_input + word);
            self.stack_word(0x89, 0, hidden + word);
        }
        if cancellable {
            self.record_word(0x8d, 0, 1); // cancellation token
            self.stack_word(0x89, 0, hidden + input_words);
        }
        self.linked_call(CallTarget::Local(worker));
        if hidden == 0 {
            self.frame_word(0x8b, 10, -8);
            for (word, &register) in VALUE_REGISTERS[..output.words()].iter().enumerate() {
                self.record_word(0x89, register, TASK_OUTPUT_WORD + word);
            }
        }
        self.emit(&[0xc9, 0xc3]); // leave; ret
    }

    fn join_task(
        &mut self,
        task: &Expr,
        result: Ty,
        destination: i32,
        depth: usize,
    ) -> Result<(), String> {
        let context = self.reserve_words(1)?;
        self.value_to_frame(task, context, depth)?;
        self.frame_word(0x8b, 10, context);
        self.record_word(0x8b, 7, 0); // runtime handle
        self.linked_call(CallTarget::Host(Syscall::ThreadJoin));
        self.frame_word(0x8b, 10, context);
        self.copy_context_to_frame(TASK_OUTPUT_WORD, destination, result.words());
        self.unmap_concurrent_context(context, TASK_CONTEXT_BYTES);
        Ok(())
    }

    fn parallel_each(
        &mut self,
        worker: usize,
        left: &Expr,
        right: &Expr,
        shared: Option<&Expr>,
        destination: i32,
        depth: usize,
    ) -> Result<(), String> {
        let words = if shared.is_some() { 4 } else { 2 };
        let left_arguments = self.reserve_words(words)?;
        let right_arguments = self.reserve_words(words)?;
        let handle = self.reserve_words(1)?;
        self.value_to_frame(left, left_arguments, depth)?;
        self.value_to_frame(right, right_arguments, depth)?;
        if let Some(shared) = shared {
            self.value_to_frame(shared, left_arguments + 16, depth)?;
            self.copy_frame_words(left_arguments + 16, right_arguments + 16, 2);
        }
        self.frame_word(0x8d, 6, left_arguments);
        let thunk = self.start_worker();
        self.emit(&[0x48, 0x85, 0xc0]); // test returned handle
        let failed = self.branch(&[0x0f, 0x84]);
        self.frame_word(0x89, 0, handle);
        let extent = 16 * words.div_ceil(2);
        self.adjust_stack(0xec, extent);
        for word in 0..words {
            self.frame_word(0x8b, 0, word_offset(right_arguments, word));
            self.stack_word(0x89, 0, word);
        }
        self.linked_call(CallTarget::Local(worker));
        self.adjust_stack(0xc4, extent);
        self.frame_word(0x8b, 7, handle);
        self.linked_call(CallTarget::Host(Syscall::ThreadJoin));
        self.store_tag(destination, 1);
        let complete = self.branch(&[0xe9]);
        self.here(thunk)?;
        self.worker_thunk(worker, 0, words, Ty::Unit, false);
        self.here(failed)?;
        self.here(complete)
    }

    pub(super) fn channel(
        &mut self,
        operation: &ChannelOperation,
        result: Ty,
        depth: usize,
    ) -> Result<(), String> {
        self.lower_channel(operation, result, depth)?;
        self.site(CallSite::channel(operation));
        Ok(())
    }

    fn lower_channel(
        &mut self,
        operation: &ChannelOperation,
        result: Ty,
        depth: usize,
    ) -> Result<(), String> {
        let destination = self.concurrent_destination(result)?;
        match operation {
            ChannelOperation::Allocate {
                element, capacity, ..
            } => {
                self.scalar(capacity, depth)?;
                self.emit(&[0x48, 0x89, 0xc7]); // mov rdi, rax (capacity)
                self.emit(&[0xbe]); // mov esi, stride
                self.emit(&channel_stride(*element)?.to_le_bytes());
                self.linked_call(CallTarget::Host(Syscall::ChannelCreate));
                self.emit(&[0x48, 0x85, 0xc0]); // test mapped base
                let failed = self.branch(&[0x0f, 0x84]);
                self.frame_word(0x89, 0, destination + 8);
                self.frame_word(0x89, 2, destination + 16);
                self.frame_word(0x89, 0, destination + 24);
                self.frame_word(0x89, 2, destination + 32);
                let done = self.branch(&[0xe9]);
                self.here(failed)?;
                self.frame_word(0x89, 2, destination + 8);
                self.store_tag(destination, 1);
                self.here(done)?;
            }
            ChannelOperation::Send {
                sender,
                element,
                value,
            } => {
                let slot = self.local(*sender)?.0;
                self.value_to_frame(value, destination + 8, depth)?;
                self.channel_transfer_args(slot, destination + 8, *element)?;
                self.linked_call(CallTarget::Host(Syscall::ChannelSend));
                self.frame_word(0x89, 0, destination);
                self.emit(&[0x48, 0x85, 0xc0]); // a rejected send returns the offered value
                let rejected = self.branch(&[0x0f, 0x85]);
                self.clear_words(destination + 8, value.ty.words());
                self.here(rejected)?;
            }
            ChannelOperation::Receive { receiver, element } => {
                let slot = self.local(*receiver)?.0;
                self.channel_transfer_args(slot, destination + 8, *element)?;
                self.linked_call(CallTarget::Host(Syscall::ChannelReceive));
                self.frame_word(0x89, 0, destination);
            }
            ChannelOperation::RequestClose { receiver, .. } => {
                let slot = self.local(*receiver)?.0;
                self.frame_word(0x8b, 0, slot);
                self.channel_close_flag(24);
            }
            ChannelOperation::CloseSender(owner) => {
                self.value(owner, depth)?;
                self.channel_close_flag(16);
            }
            ChannelOperation::CloseReceiver(owner) => {
                let Ty::ChannelEndpoint {
                    end: ChannelEnd::Receiver,
                    element,
                } = owner.ty
                else {
                    return Err("invalid amd64 channel receiver".into());
                };
                let saved = self.reserve_words(2)?;
                self.value_to_frame(owner, saved, depth)?;
                self.frame_word(0x8b, 7, saved);
                self.frame_word(0x8b, 6, saved + 8);
                self.emit(&[0xba]); // mov edx, stride
                self.emit(&channel_stride(element)?.to_le_bytes());
                self.linked_call(CallTarget::Host(Syscall::ChannelReclaim));
                self.frame_word(0x89, 0, destination); // ReceiverClosed (0) or ReceiverBusy (1)
                self.emit(&[0x48, 0x85, 0xc0]);
                let reclaimed = self.branch(&[0x0f, 0x84]);
                self.copy_frame_words(saved, destination + 8, 2);
                self.here(reclaimed)?;
            }
        }
        self.concurrent_result(result, destination);
        Ok(())
    }

    fn channel_transfer_args(
        &mut self,
        endpoint: i32,
        payload: i32,
        element: Element,
    ) -> Result<(), String> {
        self.frame_word(0x8b, 7, endpoint);
        self.frame_word(0x8b, 6, endpoint + 8);
        self.frame_word(0x8d, 2, payload);
        self.emit(&[0xb9]); // mov ecx, stride
        self.emit(&channel_stride(element)?.to_le_bytes());
        Ok(())
    }

    fn channel_close_flag(&mut self, offset: u8) {
        // x86-64's ordered, aligned store release-publishes the close flag.
        self.emit(&[0x48, 0xc7, 0x40, offset, 1, 0, 0, 0]);
    }

    fn mutex_operation(
        &mut self,
        operation: MutexOperation,
        argument: &Expr,
        destination: i32,
        depth: usize,
    ) -> Result<(), String> {
        let Ty::Aggregate { id, words: 1 } = operation.handle() else {
            return Err("invalid amd64 mutex handle type".into());
        };
        let words = self
            .program
            .mutex_states
            .get(&id)
            .ok_or("unknown amd64 mutex state")?
            .words();
        if let MutexOperation::Create { invariant, .. } = operation {
            return self.create_mutex(invariant, argument, destination, depth);
        }
        let context = self.reserve_words(1)?;
        self.value(argument, depth)?;
        if matches!(operation, MutexOperation::Release { .. }) {
            self.frame_word(0x89, 0, context);
            return self.release_mutex(context);
        }
        self.emit(&[0x48, 0x8b, 0x00]); // mov rax, [rax] (borrowed handle)
        self.frame_word(0x89, 0, context);
        self.frame_word(0x8b, 7, context);
        self.linked_call(CallTarget::Host(Syscall::MutexTryLock));
        self.emit(&[0x48, 0x85, 0xc0]);
        let locked = self.branch(&[0x0f, 0x85]);
        if matches!(operation, MutexOperation::Update { .. }) {
            self.store_tag(destination, 1); // Busy
        }
        let busy = self.branch(&[0xe9]);
        self.here(locked)?;
        match operation {
            MutexOperation::Share { .. } => self.share_mutex(context, destination)?,
            MutexOperation::Update { callback, .. } => {
                self.update_mutex(context, callback, words, destination)?;
            }
            MutexOperation::Snapshot { .. } => {
                self.frame_word(0x8b, 10, context);
                self.copy_context_to_frame(MUTEX_STATE_WORD, destination + 8, words);
                self.mutex_unlock(context);
                self.store_tag(destination, 1); // Some
            }
            _ => unreachable!(),
        }
        self.here(busy)
    }

    fn create_mutex(
        &mut self,
        invariant: usize,
        initial: &Expr,
        destination: i32,
        depth: usize,
    ) -> Result<(), String> {
        let words = initial.ty.words();
        let state = self.reserve_words(words)?;
        self.value_to_frame(initial, state, depth)?;
        self.adjust_stack(0xec, 16);
        self.frame_word(0x8d, 0, state);
        self.stack_word(0x89, 0, 0);
        self.linked_call(CallTarget::Local(invariant));
        self.adjust_stack(0xc4, 16);
        self.emit(&[0x48, 0x85, 0xc0]);
        let invalid = self.branch(&[0x0f, 0x84]);
        self.map_concurrent_context(MUTEX_CONTEXT_BYTES);
        self.emit(&[0x48, 0x85, 0xc0]);
        let exhausted = self.branch(&[0x0f, 0x84]);
        self.frame_word(0x89, 0, destination + 8);
        self.emit(&[0x49, 0x89, 0xc2]); // mov r10, rax
        self.emit(&[0x49, 0xc7, 0x42, 8, 1, 0, 0, 0]); // owners = 1
        let thunk = self.branch(&[0x48, 0x8d, 0x05]); // lea rax, [rip + invariant thunk]
        self.record_word(0x89, 0, 2);
        self.copy_frame_to_context(state, MUTEX_STATE_WORD, words);
        let success = self.branch(&[0xe9]);
        self.here(exhausted)?;
        self.store_tag(destination + 8, 1);
        self.here(invalid)?;
        self.store_tag(destination, 1);
        let failed = self.branch(&[0xe9]);
        self.here(thunk)?;
        // Bridge the SysV pointer to Truss's private stack argument ABI.
        // One push aligns the stack and places the argument at the top.
        self.emit(&[0x57]); // push rdi
        self.linked_call(CallTarget::Local(invariant));
        self.emit(&[0x48, 0x83, 0xc4, 8, 0xc3]); // add rsp, 8; ret
        self.here(success)?;
        self.here(failed)
    }

    fn mutex_unlock(&mut self, context: i32) {
        self.frame_word(0x8b, 7, context);
        self.linked_call(CallTarget::Host(Syscall::MutexUnlock));
    }

    fn share_mutex(&mut self, context: i32, destination: i32) -> Result<(), String> {
        self.frame_word(0x8b, 10, context);
        self.emit(&[0x49, 0x83, 0x7a, 8, 0xff]); // cmp qword [r10 + 8], -1
        let full = self.branch(&[0x0f, 0x84]);
        self.emit(&[0x49, 0xff, 0x42, 8]); // inc qword [r10 + 8]
        self.frame_word(0x89, 10, destination + 8);
        self.store_tag(destination, 1);
        self.here(full)?;
        self.mutex_unlock(context);
        Ok(())
    }

    fn update_mutex(
        &mut self,
        context: i32,
        callback: usize,
        words: usize,
        destination: i32,
    ) -> Result<(), String> {
        let candidate = self.reserve_words(words)?;
        self.frame_word(0x8b, 10, context);
        self.copy_context_to_frame(MUTEX_STATE_WORD, candidate, words);
        self.adjust_stack(0xec, 16);
        self.frame_word(0x8d, 0, candidate);
        self.stack_word(0x89, 0, 0);
        self.linked_call(CallTarget::Local(callback));
        self.adjust_stack(0xc4, 16);
        self.frame_word(0x8d, 7, candidate);
        self.frame_word(0x8b, 10, context);
        self.emit(&[0x41, 0xff, 0x52, 16]); // call qword [r10 + 16] (immutable predicate)
        self.emit(&[0x48, 0x85, 0xc0]);
        let rejected = self.branch(&[0x0f, 0x84]);
        self.frame_word(0x8b, 10, context);
        self.copy_frame_to_context(candidate, MUTEX_STATE_WORD, words);
        let updated = self.branch(&[0xe9]);
        self.here(rejected)?;
        self.store_tag(destination, 2);
        self.here(updated)?;
        self.mutex_unlock(context);
        Ok(())
    }

    fn release_mutex(&mut self, context: i32) -> Result<(), String> {
        self.frame_word(0x8b, 7, context);
        self.linked_call(CallTarget::Host(Syscall::MutexLock));
        self.frame_word(0x8b, 10, context);
        self.emit(&[0x49, 0x83, 0x6a, 8, 1]); // sub qword [r10 + 8], 1
        self.trap_if(0x82); // a live handle implies a nonzero owner count
        let last = self.branch(&[0x0f, 0x84]);
        self.mutex_unlock(context);
        let done = self.branch(&[0xe9]);
        self.here(last)?;
        self.mutex_unlock(context);
        self.unmap_concurrent_context(context, MUTEX_CONTEXT_BYTES);
        self.here(done)
    }
}

fn word_offset(slot: i32, word: usize) -> i32 {
    slot + 8 * word as i32
}

fn channel_stride(element: Element) -> Result<u32, String> {
    element
        .bytes()
        .map(|bytes| bytes as u32)
        .ok_or_else(|| "invalid amd64 channel stride".into())
}
