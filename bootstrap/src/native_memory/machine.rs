// Copyright Bret Taylor

//! Symbolically execute linked ARM64 bodies and their admitted direct calls.

use std::ops::Range;

use super::{
    Argument, Boundary, Budget, CallEvent, Check, Execution, Linear, MAX_CALL_DEPTH,
    MAX_REGION_BYTES, Path, Relation, SliceWrites, Writes, bits,
    byte_count::{self, ByteCount},
    check_width, disjoint_slice_views, implies, load, multiply, number, restrict, store,
};
use crate::{
    ir::{Element, Function, Program, Ty},
    native_modulo::residue_paths,
    native_validate::{
        BranchMode, Instruction, LinkedCall, MAX_NATIVE_WORDS, MAX_PATHS, MAX_STEPS, Machine,
        Operand, Register, contract, decode_linked_branching, flag_condition, machine_arithmetic,
        machine_branch, machine_data, machine_select,
    },
    verify_image::LinkedFunctions,
};

#[derive(Clone, Copy)]
enum Decoded {
    Core(Instruction),
    ByteCount(ByteCount),
    ByteCountInterior,
    Byte {
        register: u8,
        base: u8,
        index: u8,
        load: bool,
    },
    Multiply {
        dst: u8,
        left: u8,
        right: u8,
        high: bool,
    },
}

fn decode_body(
    text: &[u8],
    range: Range<usize>,
    sites: &[LinkedCall],
    branches: BranchMode,
) -> Check<Vec<Decoded>> {
    if sites.iter().any(|call| call.record_probe.is_some()) {
        return Err(
            "symbolic borrowed validation does not admit an inline cyclic record probe".into(),
        );
    }
    let trap = text
        .len()
        .checked_sub(4)
        .ok_or("missing native shared trap")?;
    if !range.start.is_multiple_of(4)
        || !range.end.is_multiple_of(4)
        || range.end > trap
        || !trap.is_multiple_of(4)
        || text[trap..] != 0xd420_0000u32.to_le_bytes()
    {
        return Err("invalid native memory function range or shared trap".into());
    }
    let words = text
        .get(range.clone())
        .ok_or("invalid native memory function range")?
        .as_chunks::<4>()
        .0;
    if words.is_empty() || words.len() > MAX_NATIVE_WORDS {
        return Err("invalid native memory function size".into());
    }
    let trap = (trap - range.start) / 4;
    words
        .iter()
        .zip(byte_count::slots(words))
        .enumerate()
        .map(|(pc, (word, slot))| {
            match slot {
                byte_count::Slot::Count(count) => return Ok(Decoded::ByteCount(count)),
                byte_count::Slot::Interior => return Ok(Decoded::ByteCountInterior),
                byte_count::Slot::Scalar => {}
            }
            let word = u32::from_le_bytes(*word);
            let dst = (word & 31) as u8;
            let left = ((word >> 5) & 31) as u8;
            let right = ((word >> 16) & 31) as u8;
            if word & 0xfc00_0000 == 0x9400_0000 {
                let site = sites
                    .iter()
                    .find(|site| site.offset == pc * 4)
                    .ok_or("native memory call is not bound to approved source")?;
                return Ok(Decoded::Core(Instruction::Call(site.function)));
            }
            let opcode = word & 0xffe0_fc00;
            let decoded = match opcode {
                0x3860_7800 | 0x3820_7800 => Decoded::Byte {
                    register: dst,
                    base: left,
                    index: right,
                    load: word & 0x0040_0000 != 0,
                },
                0x9b00_7c00 | 0x9bc0_7c00 => Decoded::Multiply {
                    dst,
                    left,
                    right,
                    high: opcode == 0x9bc0_7c00,
                },
                _ => Decoded::Core(
                    decode_linked_branching(word, pc, words.len(), Some(trap), branches).map_err(
                        |error| {
                            format!(
                                "native memory offset {:#x}, instruction {word:#010x}: {error}",
                                pc * 4
                            )
                        },
                    )?,
                ),
            };
            Ok(decoded)
        })
        .collect()
}

#[derive(Clone)]
pub(super) struct View {
    pub(super) offset: Linear,
    pub(super) length: Linear,
    pub(super) mutable: bool,
    pub(super) read: bool,
    pub(super) write: bool,
}

impl View {
    pub(super) fn parameter(
        function: &Function,
        id: usize,
        offset: Linear,
        length: Linear,
        mutable: bool,
    ) -> Self {
        Self {
            offset,
            length,
            mutable,
            read: function.reads.contains(&id),
            write: function.proof.writes.contains(&id),
        }
    }

    pub(super) fn permits(&self, path: &Path, offset: &Linear, length: &Linear) -> Check<bool> {
        let relative = offset.clone().sub(self.offset.clone())?;
        let end = relative.clone().add(length.clone())?;
        Ok(implies(path, &relative)?
            && implies(path, length)?
            && implies(path, &self.length.clone().sub(end)?)?)
    }
}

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
        parameters: Vec<Register>,
        path: Path,
        views: Vec<View>,
        slice_writes: SliceWrites,
    ) -> Check<Self> {
        if parameters.len() > 8 {
            return Err("native memory function exceeds its argument-register capacity".into());
        }
        let mut registers = Machine::entry_registers();
        for (register, value) in registers.iter_mut().zip(parameters) {
            *register = value;
        }
        Ok(Self {
            core: Machine {
                registers,
                sp: 0,
                stack: Default::default(),
                flags: None,
                path,
                calls: vec![],
            },
            writes: Writes::new(),
            slice_writes,
            views,
            calls: vec![],
        })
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

    fn external_base(&self, register: u8) -> Check<Option<i64>> {
        if register == 31 {
            return Ok(None);
        }
        Ok(match self.core.read(register)? {
            Register::BorrowedAddress(offset) => Some(offset),
            _ => None,
        })
    }

    fn access(
        &mut self,
        boundary: &Boundary,
        offset: i64,
        width: i64,
        register: u8,
        read: bool,
    ) -> Check<()> {
        if read {
            let read = load(boundary, &mut self.core.path, &self.writes, offset, width)?;
            self.core.write(register, Register::Scalar(read))
        } else {
            // The admitted byte instruction writes the low byte. Reject
            // inputs that would need a truncation the affine domain cannot
            // represent, including pointers and narrow symbolic overflows.
            let value = self
                .core
                .scalar(register, if width == 1 { 8 } else { 64 })?;
            store(
                boundary,
                &self.core.path,
                &mut self.writes,
                offset,
                width,
                value,
            )
        }
    }

    fn slice_address(&self, register: u8) -> Check<Option<(usize, Linear)>> {
        if register == 31 {
            return Ok(None);
        }
        Ok(match self.core.read(register)? {
            Register::SliceAddress { view, offset } => Some((view, offset)),
            _ => None,
        })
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

pub(super) fn execute(
    text: &[u8],
    range: Range<usize>,
    parameters: Vec<Register>,
    path: Path,
    result: Ty,
    boundary: &mut Boundary,
    entry: Option<(&Program, &LinkedFunctions, usize)>,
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
    let initial = Native::frame(parameters, path, views, SliceWrites::default())?;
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

impl Run<'_, '_> {
    fn count_bytes(&mut self, state: Native, operation: ByteCount) -> Check<Vec<Native>> {
        let (view, address) = state
            .slice_address(operation.base)?
            .ok_or("native SIMD byte read lacks a borrowed slice")?;
        let index = state.core.scalar(operation.index, 64)?;
        let start = address.add(index)?;
        let marker = state.core.scalar(operation.marker, 8)?;
        let mut paths = vec![(state.core.path.clone(), 0)];
        for lane in 0..operation.lanes {
            let mut next = Vec::new();
            let address = start.clone().add(number(lane as i128))?;
            for (path, count) in paths {
                self.budget.step()?;
                let mut candidate = state.clone();
                candidate.core.path = path;
                candidate.check_slice_access(view, &address, true)?;
                for (path, byte) in self.boundary.read_slice(
                    candidate.core.path,
                    &candidate.slice_writes,
                    address.clone(),
                )? {
                    let difference = byte.sub(marker.clone())?;
                    for (relation, matches) in [(Relation::Eq, 1), (Relation::Ne, 0)] {
                        next.extend(
                            restrict(&path, &difference, relation)?
                                .into_iter()
                                .map(|path| (path, count + matches)),
                        );
                    }
                    if next.len() > MAX_PATHS {
                        return Err("native SIMD byte count exceeds checker path budget".into());
                    }
                }
            }
            paths = next;
        }
        paths
            .into_iter()
            .map(|(path, count)| {
                let mut candidate = state.clone();
                candidate.core.path = path;
                candidate.core.write(0, Register::Scalar(number(count)))?;
                Ok(candidate)
            })
            .collect()
    }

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
        if result.words() > 8 {
            return Err("native memory result exceeds the return-register capacity".into());
        }
        let sites = match (self.graph, function) {
            (Some((_, linked)), Some(id)) => linked
                .calls
                .get(&id)
                .ok_or("native memory function lacks approved call bindings")?
                .as_slice(),
            _ => &[],
        };
        // The scoped linked evaluator checks loop iterations against the
        // shared execution budget. The record leaf still requires forward flow.
        let branches = if self.graph.is_some() {
            BranchMode::AllowBackEdges
        } else {
            BranchMode::ForwardOnly
        };
        let instructions = decode_body(self.text, range, sites, branches)?;
        let mut active = vec![(0, initial)];
        let mut outcomes = Vec::new();
        while let Some((pc, mut state)) = active.pop() {
            self.budget.step()?;
            let instruction = *instructions
                .get(pc)
                .ok_or("native memory execution falls through the function")?;
            match instruction {
                Decoded::ByteCount(operation) => {
                    let states = self.count_bytes(state, operation)?;
                    active.extend(
                        states
                            .into_iter()
                            .map(|state| (pc + operation.words, state)),
                    );
                }
                Decoded::ByteCountInterior => {
                    return Err("native branch enters a SIMD byte-count bundle".into());
                }
                Decoded::Core(Instruction::Return) => {
                    if !state.core.restores_entry() {
                        return Err("native memory function fails to restore the ABI frame and callee-saved registers".into());
                    }
                    let words = (0..result.words())
                        .map(|id| state.core.scalar(id as u8, 64))
                        .collect::<Check<Vec<_>>>()?;
                    outcomes.push(state.finish(Some(words)));
                }
                Decoded::Core(Instruction::Trap) => {
                    outcomes.push(state.finish(None));
                }
                Decoded::Core(Instruction::Call(id)) => {
                    let CallOutcomes { resumed, trapped } = self.call(state, id, depth + 1)?;
                    active.extend(resumed.into_iter().map(|state| (pc + 1, state)));
                    outcomes.extend(trapped);
                }
                Decoded::Core(Instruction::Branch { target, test }) => {
                    for truth in [false, true] {
                        for path in machine_branch(&state.core, test, truth)? {
                            let mut candidate = state.clone();
                            candidate.core.path = path;
                            active.push((if truth { target } else { pc + 1 }, candidate));
                        }
                    }
                }
                Decoded::Core(Instruction::Select {
                    dst,
                    yes,
                    no,
                    width,
                    condition,
                }) => {
                    for core in machine_select(&state.core, dst, yes, no, width, condition)? {
                        active.push((
                            pc + 1,
                            Native {
                                core,
                                ..state.clone()
                            },
                        ));
                    }
                }
                Decoded::Core(Instruction::Arithmetic {
                    dst,
                    left,
                    right,
                    width,
                    sub,
                    flags,
                }) => {
                    if let Some((view, offset)) = state.slice_address(left)? {
                        if width != 64
                            || flags
                            || (dst == 31 && matches!(right, Operand::Immediate(_)))
                        {
                            return Err("unsupported native borrowed-address arithmetic".into());
                        }
                        let delta = match right {
                            Operand::Immediate(value) => number(value),
                            Operand::Register(register) => state.core.scalar(register, 64)?,
                        };
                        // The offset retains its provenance. A later access or
                        // reborrow must land in the representable input extent.
                        let offset = if sub {
                            offset.sub(delta)?
                        } else {
                            offset.add(delta)?
                        };
                        state
                            .core
                            .write(dst, Register::SliceAddress { view, offset })?;
                        active.push((pc + 1, state));
                    } else if let Some(offset) = state.external_base(left)? {
                        if width != 64
                            || flags
                            || (dst == 31 && matches!(right, Operand::Immediate(_)))
                        {
                            return Err("unsupported native borrowed-address arithmetic".into());
                        }
                        let delta = match right {
                            Operand::Immediate(value) => value,
                            Operand::Register(register) => {
                                let value = state.core.scalar(register, 64)?;
                                if !value.terms.is_empty() {
                                    return Err(
                                        "native borrowed-address adjustment is not constant".into(),
                                    );
                                }
                                value.constant
                            }
                        };
                        let delta = if sub { -delta } else { delta };
                        let offset = i128::from(offset) + delta;
                        if !(-i128::from(MAX_REGION_BYTES)..=i128::from(MAX_REGION_BYTES))
                            .contains(&offset)
                        {
                            return Err(
                                "native borrowed-address adjustment exceeds checker capacity"
                                    .into(),
                            );
                        }
                        state
                            .core
                            .write(dst, Register::BorrowedAddress(offset as i64))?;
                        active.push((pc + 1, state));
                    } else {
                        let Native {
                            core,
                            writes,
                            slice_writes,
                            views,
                            calls,
                        } = state;
                        for core in machine_arithmetic(core, dst, left, right, width, sub, flags)? {
                            active.push((
                                pc + 1,
                                Native {
                                    core,
                                    writes: writes.clone(),
                                    slice_writes: slice_writes.clone(),
                                    views: views.clone(),
                                    calls: calls.clone(),
                                },
                            ));
                        }
                    }
                }
                Decoded::Core(Instruction::Set { dst, condition }) => {
                    for truth in [false, true] {
                        for path in flag_condition(&state.core, condition, truth)? {
                            let mut candidate = state.clone();
                            candidate.core.path = path;
                            candidate
                                .core
                                .write(dst, Register::Scalar(number(i128::from(truth))))?;
                            active.push((pc + 1, candidate));
                        }
                    }
                }
                Decoded::Core(Instruction::AndLow(mask)) => {
                    let value = state.core.scalar(mask.src, mask.width)?;
                    for (path, residue) in
                        residue_paths(&state.core.path, &value, 1_i128 << mask.bits)?
                    {
                        let mut candidate = state.clone();
                        candidate.core.path = path;
                        candidate.core.write(mask.dst, Register::Scalar(residue))?;
                        active.push((pc + 1, candidate));
                    }
                }
                Decoded::Core(Instruction::Stack {
                    register,
                    base,
                    offset,
                    load: read,
                }) => {
                    if let Some(base) = state.external_base(base)? {
                        state.access(self.boundary, base + offset, 8, register, read)?;
                    } else {
                        machine_data(
                            Instruction::Stack {
                                register,
                                base,
                                offset,
                                load: read,
                            },
                            &mut state.core,
                        )?;
                    }
                    active.push((pc + 1, state));
                }
                Decoded::Byte {
                    register,
                    base,
                    index,
                    load: read,
                } => {
                    let index = state.core.scalar(index, 64)?;
                    let (offset, symbolic) = match state.core.read(base)? {
                        Register::SliceAddress { view, offset } => {
                            let offset = offset.add(index)?;
                            state.check_slice_access(view, &offset, read)?;
                            (offset, true)
                        }
                        Register::BorrowedAddress(base) => (
                            index.add(number(i128::from(base)))?,
                            self.boundary.symbolic_bytes(),
                        ),
                        _ => return Err("native byte access lacks a borrowed base".into()),
                    };
                    if symbolic {
                        if read {
                            for (path, value) in self.boundary.read_slice(
                                state.core.path.clone(),
                                &state.slice_writes,
                                offset,
                            )? {
                                let mut candidate = state.clone();
                                candidate.core.path = path;
                                candidate.core.write(register, Register::Scalar(value))?;
                                active.push((pc + 1, candidate));
                            }
                        } else {
                            let value = state.core.scalar(register, 8)?;
                            self.boundary.store_slice(
                                &state.core.path,
                                &mut state.slice_writes,
                                offset,
                                value,
                            )?;
                            active.push((pc + 1, state));
                        }
                    } else {
                        for (path, offset) in
                            self.boundary.byte_offsets(&state.core.path, offset)?
                        {
                            let mut candidate = state.clone();
                            candidate.core.path = path;
                            candidate.access(self.boundary, offset, 1, register, read)?;
                            active.push((pc + 1, candidate));
                        }
                    }
                }
                Decoded::Multiply {
                    dst,
                    left,
                    right,
                    high,
                } => {
                    let product =
                        multiply(state.core.scalar(left, 64)?, state.core.scalar(right, 64)?)?;
                    // A product that fits in 64 bits has an exactly zero upper
                    // half and no truncation in its lower half. Reject products
                    // requiring a nonlinear or wrapping representation.
                    check_width(&state.core.path, &product, 64)?;
                    let product = if high { number(0) } else { product };
                    state.core.write(dst, Register::Scalar(product))?;
                    active.push((pc + 1, state));
                }
                Decoded::Core(instruction) => {
                    machine_data(instruction, &mut state.core)?;
                    active.push((pc + 1, state));
                }
            }
            if active.len() + outcomes.len() > MAX_PATHS {
                return Err("native memory validation path budget exhausted".into());
            }
        }
        Ok(outcomes)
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
        let CallInputs {
            registers,
            views,
            arguments,
        } = call_inputs(&caller, function, self.boundary)?;
        // The callee starts with a separate local frame and can reach caller
        // storage only through its checked slice arguments. The caller's
        // views remain suspended until the callee returns.
        let frame = Native::frame(
            registers,
            caller.core.path.clone(),
            views,
            caller.slice_writes.clone(),
        )?;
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
                    continuation.core.finish_call(None);
                    for (register, word) in words.into_iter().enumerate() {
                        continuation
                            .core
                            .write(register as u8, Register::Scalar(word))?;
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
    registers: Vec<Register>,
    views: Vec<View>,
    arguments: Vec<Argument>,
}

fn call_inputs(caller: &Native, function: &Function, boundary: &Boundary) -> Check<CallInputs> {
    let types = function
        .locals
        .get(..function.parameters)
        .ok_or("invalid native memory callee signature")?;
    if function.host_io || types.iter().map(|ty| ty.words()).sum::<usize>() > 8 {
        return Err("native memory callee is outside the byte-slice register ABI".into());
    }
    let mut registers = Vec::new();
    let mut arguments = Vec::new();
    let mut proof_parameters = Vec::new();
    let mut views = Vec::<View>::new();
    for (id, &ty) in types.iter().enumerate() {
        let register = registers.len() as u8;
        if let Ty::Slice {
            element: Element::Unsigned(8),
            mutable,
        } = ty
        {
            let (offset, parent) = match caller.core.read(register)? {
                Register::SliceAddress { view, offset } => (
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
                Register::BorrowedAddress(offset) if boundary.symbolic_bytes() => {
                    (number(i128::from(offset)), None)
                }
                _ => return Err("native call slice argument lacks approved provenance".into()),
            };
            let length = caller.core.scalar(register + 1, 64)?;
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
            registers.push(Register::SliceAddress {
                view: views.len(),
                offset: view.offset.clone(),
            });
            registers.push(Register::Scalar(view.length.clone()));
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
        let mut words = Vec::new();
        for index in 0..ty.words() {
            let word = caller.core.scalar(register + index as u8, 64)?;
            if let Some(width) = bits(ty) {
                check_width(&caller.core.path, &word, width)?;
            }
            registers.push(Register::Scalar(word.clone()));
            words.push(word);
        }
        proof_parameters.push(match bits(ty) {
            Some(_) => contract::Parameter::Scalar(words[0].clone()),
            None => contract::Parameter::Other,
        });
        arguments.push(Argument::Words(words));
    }
    contract::check_call_requirements(
        &caller.core.path,
        &function.proof.requires,
        &proof_parameters,
    )?;
    Ok(CallInputs {
        registers,
        views,
        arguments,
    })
}
