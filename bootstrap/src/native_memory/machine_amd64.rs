// Copyright Bret Taylor

//! Symbolically execute linked x86-64 bodies and their admitted direct calls.
//!
//! The scalar machine supplies the frame, the operand stack, and the scalar
//! instructions. This layer adds the borrowed region: record fields at
//! constant offsets from a record address, bytes at affine offsets in a
//! byte view, and calls that narrow those views for their callees.

use std::{collections::BTreeMap, ops::Range};

use super::{
    Argument, Boundary, Budget, CallEvent, Check, Execution, Linear, MAX_CALL_DEPTH,
    MAX_REGION_BYTES, Path, SliceWrites, Writes, bits, check_width, disjoint_slice_views, load,
    machine::View,
    multiply, number, store,
};
use crate::{
    macho_amd64::Lowering,
    amd64_decode::{
        Binary, Instruction, Kind, Memory, Place, RAX, RCX, RDI, RDX, RSI, Source,
    },
    ir::{Element, Function, Program, Ty},
    native_validate::{
        LinkedCall, MAX_PATHS, MAX_STEPS, Register,
        amd64::{Flags, Machine, Next, Value, advance, decode},
        contract,
    },
    verify_image::LinkedFunctions,
};

const RESULTS: [u8; 8] = [RAX, RDX, RCX, RSI, RDI, 8, 9, 10];

#[derive(Clone)]
struct Native {
    core: Machine,
    writes: Writes,
    slice_writes: SliceWrites,
    views: Vec<View>,
    calls: Vec<CallEvent>,
}

impl Native {
    fn frame(
        lowering: Lowering,
        arguments: Vec<Value>,
        path: Path,
        views: Vec<View>,
        slice_writes: SliceWrites,
    ) -> Self {
        Self {
            core: Machine::entry(lowering, path, arguments),
            writes: Writes::new(),
            slice_writes,
            views,
            calls: vec![],
        }
    }

    fn finish(self, result: Option<Vec<Linear>>) -> Execution {
        Execution {
            path: self.core.path,
            result,
            writes: self.writes,
            slice_writes: self.slice_writes,
            calls: self.calls,
        }
    }

    fn with_core(&self, core: Machine) -> Self {
        Self {
            core,
            ..self.clone()
        }
    }

    fn value(&self, register: u8) -> &Value {
        &self.core.registers[usize::from(register)]
    }

    fn check_slice_access(&self, view: usize, offset: &Linear, read: bool) -> Check<()> {
        let view = self
            .views
            .get(view)
            .ok_or("native byte access lacks a borrowed view")?;
        if read && !view.read {
            return Err("native byte read exceeds the function's declared borrow effects".into());
        }
        if !read && (!view.mutable || !view.write) {
            return Err("native byte store exceeds the function's declared borrow effects".into());
        }
        if !view.permits(&self.core.path, offset, &number(1))? {
            return Err("native byte access may exceed the initialized slice extent".into());
        }
        Ok(())
    }
}

fn argument(register: Register) -> Check<Value> {
    match register {
        Register::Scalar(value) => Ok(Value::Word(value)),
        Register::BorrowedAddress(offset) => Ok(Value::Borrowed(offset)),
        Register::SliceAddress { view, offset } => Ok(Value::Slice { view, offset }),
        _ => Err("native memory entry has an unsupported argument".into()),
    }
}

pub(super) fn execute(
    text: &[u8],
    range: Range<usize>,
    parameters: Vec<Register>,
    path: Path,
    result: Ty,
    boundary: &mut Boundary,
    entry: Option<(&Program, &LinkedFunctions, usize)>,
    lowering: Lowering,
) -> Check<Vec<Execution>> {
    let views = match (&parameters[..], entry) {
        (
            [
                Register::SliceAddress { view: 0, offset },
                Register::Scalar(length),
                ..,
            ],
            Some((program, _, id)),
        ) => {
            let function = program.functions.get(id).ok_or("invalid native entry")?;
            let Some(Ty::Slice {
                element: Element::Unsigned(8),
                mutable,
            }) = function.locals.first()
            else {
                return Err("native memory entry lacks an approved byte slice type".into());
            };
            vec![View::parameter(
                function,
                0,
                offset.clone(),
                length.clone(),
                *mutable,
            )]
        }
        ([Register::BorrowedAddress(0), ..], Some((program, _, id)))
            if boundary.symbolic_bytes() =>
        {
            let function = program.functions.get(id).ok_or("invalid native entry")?;
            if !matches!(function.locals.first(), Some(Ty::RecordRef { .. })) {
                return Err("native memory entry lacks an approved record type".into());
            }
            vec![]
        }
        (_, None) => vec![],
        _ => return Err("native memory entry requires its approved byte slice or record".into()),
    };
    let arguments = parameters
        .into_iter()
        .map(argument)
        .collect::<Check<Vec<_>>>()?;
    let initial = Native::frame(lowering, arguments, path, views, SliceWrites::default());
    let mut run = Run {
        text,
        graph: entry.map(|(program, linked, _)| (program, linked)),
        boundary,
        budget: Budget(MAX_STEPS),
    };
    run.frame(range, entry.map(|(_, _, id)| id), initial, result, 0)
}

struct Run<'a, 'b> {
    text: &'a [u8],
    graph: Option<(&'a Program, &'a LinkedFunctions)>,
    boundary: &'b mut Boundary,
    budget: Budget,
}

#[derive(Default)]
struct CallOutcomes {
    resumed: Vec<Native>,
    trapped: Vec<Execution>,
}

// The constant offset of an access through a borrowed record address, as the
// self-hosted lowering lays the record out: its first word is its highest.
// The bootstrap's first word is its lowest.
fn record_offset(state: &Native, memory: Memory) -> Option<i64> {
    match (memory.index, state.value(memory.base?)) {
        (None, Value::Borrowed(base)) => {
            let offset = base.checked_add(memory.displacement)?;
            match state.core.lowering {
                Lowering::SelfHosted => Some(offset),
                Lowering::Bootstrap => offset.checked_neg(),
            }
        }
        _ => None,
    }
}

// The registers that return a result's words.
fn results(lowering: Lowering) -> &'static [u8] {
    match lowering {
        Lowering::SelfHosted => &RESULTS,
        Lowering::Bootstrap => &RESULTS[..5],
    }
}

impl Run<'_, '_> {
    fn frame(
        &mut self,
        range: Range<usize>,
        function: Option<usize>,
        initial: Native,
        result: Ty,
        depth: usize,
    ) -> Check<Vec<Execution>> {
        if depth >= MAX_CALL_DEPTH {
            return Err("native memory call depth exceeds checker capacity".into());
        }
        if result.words() > results(initial.core.lowering).len() {
            return Err("native memory result exceeds the return-register capacity".into());
        }
        let sites: BTreeMap<usize, usize> = match (self.graph, function) {
            (Some((_, linked)), Some(id)) => linked
                .calls
                .get(&id)
                .ok_or("native memory function lacks approved call bindings")?
                .iter()
                .map(|site: &LinkedCall| (range.start + site.offset, site.function))
                .collect(),
            _ => BTreeMap::new(),
        };
        let (instructions, index) = decode(self.text, &range)?;
        // The record leaf requires forward flow. The scoped linked evaluator
        // checks loop iterations against the shared execution budget.
        if self.graph.is_none() {
            for &(at, instruction) in &instructions {
                if let Kind::Jump(target) | Kind::Branch { target, .. } = instruction.kind
                    && target <= at
                {
                    return Err("native memory leaf contains a backward branch".into());
                }
            }
        }
        let mut active = vec![(0, initial)];
        let mut outcomes = Vec::new();
        while let Some((pc, state)) = active.pop() {
            self.budget.step()?;
            let &(at, instruction) = instructions
                .get(pc)
                .ok_or("native memory execution falls through the function")?;
            if let Some(states) = self.memory(pc, instruction, &state)? {
                active.extend(states);
            } else {
                match advance(&index, pc, at, instruction, state.core.clone())? {
                    Next::States(states) => active.extend(
                        states
                            .into_iter()
                            .map(|(pc, core)| (pc, state.with_core(core))),
                    ),
                    Next::Return(core) => {
                        if !core.restores_entry() {
                            return Err(
                                "native memory function fails to restore its frame and return address"
                                    .into(),
                            );
                        }
                        let words = results(core.lowering)[..result.words()]
                            .iter()
                            .map(|&register| core.read(register))
                            .collect::<Check<Vec<_>>>()?;
                        outcomes.push(state.with_core(core).finish(Some(words)));
                    }
                    Next::Trap(core) => outcomes.push(state.with_core(core).finish(None)),
                    Next::Call(core) => {
                        let &id = sites
                            .get(&at)
                            .ok_or("native memory call is not bound to approved source")?;
                        let CallOutcomes { resumed, trapped } =
                            self.call(state.with_core(core), id, depth + 1)?;
                        active.extend(resumed.into_iter().map(|state| (pc + 1, state)));
                        outcomes.extend(trapped);
                    }
                }
            }
            if active.len() + outcomes.len() > MAX_PATHS {
                return Err("native memory validation path budget exhausted".into());
            }
        }
        Ok(outcomes)
    }

    // An instruction that reads, writes, or forms an address in the borrowed
    // region. Any other instruction belongs to the scalar machine.
    fn memory(
        &mut self,
        pc: usize,
        instruction: Instruction,
        state: &Native,
    ) -> Check<Option<Vec<(usize, Native)>>> {
        let next = |state: Native| Ok(Some(vec![(pc + 1, state)]));
        match instruction.kind {
            // A record field load or store.
            Kind::Move {
                width: 64,
                destination: Place::Register(register),
                source: Source::Place(Place::Memory(memory)),
            } if record_offset(state, memory).is_some() => {
                let mut state = state.clone();
                let offset = record_offset(&state, memory).unwrap();
                let value = load(self.boundary, &mut state.core.path, &state.writes, offset, 8)?;
                state.core.write(register, Value::Word(value))?;
                next(state)
            }
            Kind::Move {
                width: 64,
                destination: Place::Memory(memory),
                source: Source::Place(Place::Register(register)),
            } if record_offset(state, memory).is_some() => {
                let mut state = state.clone();
                let offset = record_offset(&state, memory).unwrap();
                let value = state.core.read(register)?;
                store(
                    self.boundary,
                    &state.core.path,
                    &mut state.writes,
                    offset,
                    8,
                    value,
                )?;
                next(state)
            }
            // A byte load or store at a checked index.
            Kind::Extend {
                width: 32,
                from: 8,
                signed: false,
                destination,
                source:
                    Place::Memory(Memory {
                        base: Some(base),
                        index: Some((index, 1)),
                        displacement: 0,
                    }),
            } => self.byte(pc, state, base, index, destination, true).map(Some),
            Kind::Move {
                width: 8,
                destination:
                    Place::Memory(Memory {
                        base: Some(base),
                        index: Some((index, 1)),
                        displacement: 0,
                    }),
                source: Source::Place(Place::Register(register)),
            } => self.byte(pc, state, base, index, register, false).map(Some),
            // A constant adjustment of a record address.
            Kind::Binary {
                operation: operation @ (Binary::Add | Binary::Subtract),
                width: 64,
                destination: Place::Register(register),
                source: Source::Immediate(amount),
            } if matches!(state.value(register), Value::Borrowed(_)) => {
                let Value::Borrowed(offset) = *state.value(register) else {
                    unreachable!()
                };
                let amount = if operation == Binary::Add { amount } else { -amount };
                let offset = offset
                    .checked_add(amount)
                    .filter(|offset| (-MAX_REGION_BYTES..=MAX_REGION_BYTES).contains(offset))
                    .ok_or("native borrowed-address adjustment exceeds checker capacity")?;
                let mut state = state.clone();
                state.core.write(register, Value::Borrowed(offset))?;
                state.core.flags = None;
                next(state)
            }
            // The address of a later word of a record.
            Kind::LoadAddress {
                destination,
                address: Memory { base: Some(base), index: None, displacement },
            } if matches!(state.value(base), Value::Borrowed(_)) => {
                let Value::Borrowed(offset) = *state.value(base) else {
                    unreachable!()
                };
                let offset = offset
                    .checked_add(displacement)
                    .filter(|offset| (-MAX_REGION_BYTES..=MAX_REGION_BYTES).contains(offset))
                    .ok_or("native borrowed-address adjustment exceeds checker capacity")?;
                let mut state = state.clone();
                state.core.write(destination, Value::Borrowed(offset))?;
                next(state)
            }
            // The start of a narrowed byte view.
            Kind::LoadAddress {
                destination,
                address:
                    Memory {
                        base: Some(base),
                        index: Some((index, 1)),
                        displacement: 0,
                    },
            } if matches!(state.value(base), Value::Slice { .. } | Value::Borrowed(_)) => {
                let index = state.core.read(index)?;
                let value = match state.value(base) {
                    Value::Slice { view, offset } => Value::Slice {
                        view: *view,
                        offset: offset.clone().add(index)?,
                    },
                    _ => return Err("native view of a record requires a constant offset".into()),
                };
                let mut state = state.clone();
                state.core.write(destination, value)?;
                next(state)
            }
            // A product that fits in 64 bits has a zero upper half and no
            // truncation in its lower half.
            Kind::Multiply {
                width: 64,
                operand: Place::Register(register),
            } => {
                let product = multiply(state.core.read(RAX)?, state.core.read(register)?)?;
                check_width(&state.core.path, &product, 64)?;
                let mut state = state.clone();
                state.core.flags = Some(Flags::Logic(product.clone()));
                state.core.write(RAX, Value::Word(product))?;
                state.core.write(RDX, Value::Word(number(0)))?;
                next(state)
            }
            Kind::SignedMultiply {
                width: 64,
                destination,
                source: Place::Register(register),
                immediate: Some(factor),
            } => {
                let product = multiply(state.core.read(register)?, number(i128::from(factor)))?;
                check_width(&state.core.path, &product, 63)?;
                let mut state = state.clone();
                state.core.flags = None;
                state.core.write(destination, Value::Word(product))?;
                next(state)
            }
            _ => Ok(None),
        }
    }

    fn byte(
        &mut self,
        pc: usize,
        state: &Native,
        base: u8,
        index: u8,
        register: u8,
        read: bool,
    ) -> Check<Vec<(usize, Native)>> {
        let index = state.core.read(index)?;
        let (offset, symbolic) = match state.value(base) {
            Value::Slice { view, offset } => {
                let offset = offset.clone().add(index)?;
                state.check_slice_access(*view, &offset, read)?;
                (offset, true)
            }
            Value::Borrowed(base) => (
                index.add(number(i128::from(*base)))?,
                self.boundary.symbolic_bytes(),
            ),
            _ => return Err("native byte access lacks a borrowed base".into()),
        };
        let mut states = Vec::new();
        if symbolic {
            if read {
                for (path, value) in self.boundary.read_slice(
                    state.core.path.clone(),
                    &state.slice_writes,
                    offset,
                )? {
                    let mut candidate = state.with_core(state.core.with_path(path));
                    candidate.core.write(register, Value::Word(value))?;
                    states.push((pc + 1, candidate));
                }
            } else {
                let mut state = state.clone();
                // The store writes the low byte. Reject a value that would
                // need a truncation the affine domain cannot represent.
                let value = state.core.read(register)?;
                self.boundary.store_slice(
                    &state.core.path,
                    &mut state.slice_writes,
                    offset,
                    value,
                )?;
                states.push((pc + 1, state));
            }
        } else {
            for (path, offset) in self.boundary.byte_offsets(&state.core.path, offset)? {
                let mut candidate = state.with_core(state.core.with_path(path));
                if read {
                    let value = load(
                        self.boundary,
                        &mut candidate.core.path,
                        &candidate.writes,
                        offset,
                        1,
                    )?;
                    candidate.core.write(register, Value::Word(value))?;
                } else {
                    let value = candidate.core.read(register)?;
                    store(
                        self.boundary,
                        &candidate.core.path,
                        &mut candidate.writes,
                        offset,
                        1,
                        value,
                    )?;
                }
                states.push((pc + 1, candidate));
            }
        }
        Ok(states)
    }

    fn call(&mut self, caller: Native, id: usize, depth: usize) -> Check<CallOutcomes> {
        let (program, linked) = self
            .graph
            .ok_or("native memory leaf makes an unexpected call")?;
        let function = program
            .functions
            .get(id)
            .ok_or("unknown native memory callee")?;
        let range = linked
            .ranges
            .get(&id)
            .ok_or("native memory call has no approved function range")?;
        if !caller.core.aligned() {
            return Err("native memory call has a misaligned stack".into());
        }
        let CallInputs {
            words,
            views,
            arguments,
        } = call_inputs(&caller, function, self.boundary)?;
        // The callee starts with a separate local frame and can reach caller
        // storage only through its checked slice arguments. The caller's
        // views remain suspended until the callee returns.
        let frame = Native::frame(
            caller.core.lowering,
            words,
            caller.core.path.clone(),
            views,
            caller.slice_writes.clone(),
        );
        let mut outcomes = CallOutcomes::default();
        for mut outcome in self.frame(range.clone(), Some(id), frame, function.result, depth)? {
            let mut continuation = caller.clone();
            continuation.core.path = outcome.path;
            continuation.slice_writes = outcome.slice_writes;
            continuation.calls.push(CallEvent {
                function: id,
                depth,
                arguments: arguments.clone(),
                result: outcome.result.clone(),
            });
            continuation.calls.append(&mut outcome.calls);
            match outcome.result {
                Some(words) => {
                    continuation.core.finish_call();
                    for (&register, word) in results(continuation.core.lowering).iter().zip(words) {
                        continuation.core.write(register, Value::Word(word))?;
                    }
                    outcomes.resumed.push(continuation);
                }
                None => outcomes.trapped.push(continuation.finish(None)),
            }
        }
        Ok(outcomes)
    }
}

struct CallInputs {
    words: Vec<Value>,
    views: Vec<View>,
    arguments: Vec<Argument>,
}

fn call_inputs(caller: &Native, function: &Function, boundary: &Boundary) -> Check<CallInputs> {
    let types = function
        .locals
        .get(..function.parameters)
        .ok_or("invalid native memory callee signature")?;
    let total: usize = types.iter().map(|ty| ty.words()).sum();
    if function.host_io || total > 8 {
        return Err("native memory callee is outside the byte-slice call convention".into());
    }
    let scalar = |word: usize| match caller.core.argument(word, total)? {
        Value::Word(value) => Ok(value),
        _ => Err(String::from("native call lacks a scalar argument word")),
    };
    let mut words = Vec::new();
    let mut arguments = Vec::new();
    let mut proof_parameters = Vec::new();
    let mut views = Vec::<View>::new();
    for (id, &ty) in types.iter().enumerate() {
        let first = words.len();
        if let Ty::Slice {
            element: Element::Unsigned(8),
            mutable,
        } = ty
        {
            let (offset, parent) = match caller.core.argument(first, total)? {
                Value::Slice { view, offset } => (
                    offset,
                    Some(
                        caller
                            .views
                            .get(view)
                            .ok_or("native call has no parent slice authority")?,
                    ),
                ),
                // Direct record addresses exist only in the frame that owns the
                // root borrow. Nested frames receive narrowed views instead.
                Value::Borrowed(offset) if boundary.symbolic_bytes() => {
                    (number(i128::from(offset)), None)
                }
                _ => return Err("native call slice argument lacks approved provenance".into()),
            };
            let length = scalar(first + 1)?;
            let view = View::parameter(function, id, offset, length, mutable);
            let permitted = if let Some(parent) = parent {
                (!view.mutable || parent.mutable)
                    && (!view.read || parent.read)
                    && (!view.write || parent.write)
                    && parent.permits(&caller.core.path, &view.offset, &view.length)?
            } else {
                boundary.check_view(&caller.core.path, &view.offset, &view.length)?;
                (!view.read || boundary.read) && (!view.write || boundary.write)
            };
            if !permitted {
                return Err(
                    "native call slice argument exceeds its caller's bounds or effects".into(),
                );
            }
            for previous in &views {
                if (view.mutable || previous.mutable)
                    && !disjoint_slice_views(
                        &caller.core.path,
                        &previous.offset,
                        &previous.length,
                        &view.offset,
                        &view.length,
                    )?
                {
                    return Err("native call contains overlapping exclusive slice borrows".into());
                }
            }
            words.push(Value::Slice {
                view: views.len(),
                offset: view.offset.clone(),
            });
            words.push(Value::Word(view.length.clone()));
            proof_parameters.push(contract::Parameter::Slice(view.length.clone()));
            arguments.push(Argument::Slice {
                offset: view.offset.clone(),
                length: view.length.clone(),
                mutable,
            });
            views.push(view);
            continue;
        }
        if !matches!(
            ty,
            Ty::Bool | Ty::Unsigned(_) | Ty::Aggregate { .. } | Ty::FrameResult(_)
        ) {
            return Err("native memory callee has an unsupported parameter layout".into());
        }
        let mut value = Vec::new();
        for index in 0..ty.words() {
            let word = scalar(first + index)?;
            if let Some(width) = bits(ty) {
                check_width(&caller.core.path, &word, width)?;
            }
            words.push(Value::Word(word.clone()));
            value.push(word);
        }
        proof_parameters.push(match bits(ty) {
            Some(_) => contract::Parameter::Scalar(value[0].clone()),
            None => contract::Parameter::Other,
        });
        arguments.push(Argument::Words(value));
    }
    contract::check_call_requirements(
        &caller.core.path,
        &function.proof.requires,
        &proof_parameters,
    )?;
    Ok(CallInputs {
        words,
        views,
        arguments,
    })
}
