// Copyright Bret Taylor

//! Exact-byte validation of a function with one borrowed byte slice or record.
//!
//! The call boundary supplies a live region disjoint from the callee stack,
//! with the approved C1 layout, initialization and borrow permissions. The
//! abstract machine keeps addresses separate from data and checks each
//! effective address, including the access width, on every feasible path.
//! The byte-slice verifier also follows admitted linked direct calls.

use std::{collections::BTreeMap, ops::Range};

use crate::{
    ir::{Element, Function, Program, Ty},
    linked::PureImage,
    verify_image::LinkedFunctions,
};

use super::{
    Budget, Check, Linear, MAX_STEPS, Path, Register, Relation, bits, contract, equal, implies,
    join_paths, limit, modulus, possible, restrict,
};

#[path = "native_memory/buffer_model.rs"]
mod buffer_model;
#[path = "native_memory/byte_count.rs"]
mod byte_count;
#[path = "native_memory/byte_fingerprint.rs"]
pub(crate) mod byte_fingerprint;
#[path = "native_memory/byte_fingerprint_amd64.rs"]
pub(crate) mod byte_fingerprint_amd64;
#[path = "native_memory/cache_step.rs"]
mod cache_step;
#[path = "native_memory/machine.rs"]
mod machine;
#[path = "native_memory/machine_amd64.rs"]
mod machine_amd64;
#[path = "native_memory/program.rs"]
mod program;
#[path = "native_memory/record_probe.rs"]
pub(crate) mod record_probe;
#[path = "native_memory/record_probe_amd64.rs"]
pub(crate) mod record_probe_amd64;
#[path = "native_memory/source.rs"]
mod source;
#[path = "native_memory/word_fill.rs"]
pub(crate) mod word_fill;
#[path = "native_memory/word_fill_amd64.rs"]
pub(crate) mod word_fill_amd64;

pub(crate) use program::{MAX_ALLOCATION_BYTES, MAX_HEAP_REQUESTS};
pub use program::{verify_heap, verify_heap_amd64, verify_program, verify_program_amd64};

pub(crate) fn verify_buffer_model(program: &Program, model: &crate::ir::BufferModel) -> Check<()> {
    buffer_model::verify(program, model)
}

const MAX_REGION_BYTES: i64 = 64;
const MEMORY_SYMBOL_START: usize = 8;
const SLICE_SYMBOL_START: usize = MEMORY_SYMBOL_START + 2 * MAX_REGION_BYTES as usize;
const MAX_SLICE_READS: usize = 24;
const MAX_SLICE_WRITES: usize = 24;
const MAX_CALL_DEPTH: usize = 16;

#[derive(Clone, Copy)]
struct Cell {
    width: i64,
    bits: u8,
}

enum RegionLayout {
    Slice(Linear),
    Record {
        words: u8,
        cells: BTreeMap<i64, Cell>,
        arrays: Option<Vec<Range<i64>>>,
    },
}

struct Boundary {
    layout: RegionLayout,
    read: bool,
    write: bool,
    slice_reads: BTreeMap<Linear, Linear>,
}

impl Boundary {
    fn symbolic_bytes(&self) -> bool {
        matches!(
            self.layout,
            RegionLayout::Slice(_)
                | RegionLayout::Record {
                    arrays: Some(_),
                    ..
                }
        )
    }

    fn check_view(&self, path: &Path, offset: &Linear, length: &Linear) -> Check<()> {
        if implies(path, length)? {
            let end = offset.clone().add(length.clone())?;
            match &self.layout {
                RegionLayout::Slice(extent) => {
                    if implies(path, offset)? && implies(path, &extent.clone().sub(end)?)? {
                        return Ok(());
                    }
                }
                RegionLayout::Record {
                    arrays: Some(arrays),
                    ..
                } => {
                    for array in arrays {
                        if implies(path, &offset.clone().sub(number(i128::from(array.start)))?)?
                            && implies(path, &number(i128::from(array.end)).sub(end.clone())?)?
                        {
                            return Ok(());
                        }
                    }
                }
                RegionLayout::Record { arrays: None, .. } => {}
            }
        }
        Err("slice view may exceed the initialized input extent".into())
    }

    fn initial_byte(&mut self, path: &mut Path, offset: Linear) -> Check<Linear> {
        let next = self.slice_reads.len();
        let read = match self.slice_reads.entry(offset) {
            std::collections::btree_map::Entry::Occupied(read) => read.get().clone(),
            std::collections::btree_map::Entry::Vacant(read) => {
                if next >= MAX_SLICE_READS {
                    return Err("native slice read budget exhausted".into());
                }
                read.insert(Linear::symbol(SLICE_SYMBOL_START + next))
                    .clone()
            }
        };
        constrain_width(path, &read, 8)?;
        Ok(read)
    }

    fn read_slice(
        &mut self,
        path: Path,
        writes: &SliceWrites,
        offset: Linear,
    ) -> Check<Vec<(Path, Linear)>> {
        if !self.read {
            return Err("byte read exceeds the root slice permission".into());
        }
        self.check_view(&path, &offset, &number(1))?;
        self.slice_value(path, writes, &offset)
    }

    fn store_slice(
        &self,
        path: &Path,
        writes: &mut SliceWrites,
        offset: Linear,
        value: Linear,
    ) -> Check<()> {
        if !self.write {
            return Err("byte store exceeds the root slice permission".into());
        }
        self.check_view(path, &offset, &number(1))?;
        check_width(path, &value, 8)?;
        if writes.len() >= MAX_SLICE_WRITES {
            return Err("native slice write budget exhausted".into());
        }
        writes.push((offset, value));
        Ok(())
    }

    // The last store at the requested offset wins. Partition each unresolved
    // alias so even an index that depends on input bytes gets the correct value.
    fn slice_value(
        &mut self,
        path: Path,
        writes: &SliceWrites,
        offset: &Linear,
    ) -> Check<Vec<(Path, Linear)>> {
        let mut pending = vec![path];
        let mut values = Vec::new();
        for (address, value) in writes.iter().rev() {
            if pending.is_empty() {
                break;
            }
            let delta = offset.clone().sub(address.clone())?;
            let mut earlier = Vec::new();
            for path in pending {
                values.extend(
                    restrict(&path, &delta, Relation::Eq)?
                        .into_iter()
                        .map(|path| (path, value.clone())),
                );
                earlier.extend(restrict(&path, &delta, Relation::Ne)?);
                if values.len() + earlier.len() > super::MAX_PATHS {
                    return Err("native slice alias path budget exhausted".into());
                }
            }
            pending = earlier;
        }
        for mut path in pending {
            let value = self.initial_byte(&mut path, offset.clone())?;
            values.push((path, value));
        }
        Ok(values)
    }

    fn reconcile_reads(&self, path: &mut Path) -> Check<()> {
        // Any concrete input determines these symbols by evaluating the
        // affine offsets against its bytes. Keeping unproved aliases
        // independent overapproximates those assignments.
        for (index, (left_offset, left_byte)) in self.slice_reads.iter().enumerate() {
            for (right_offset, right_byte) in self.slice_reads.iter().skip(index + 1) {
                if equal(path, left_offset, right_offset)? {
                    let delta = left_byte.clone().sub(right_byte.clone())?;
                    for fact in [delta.clone(), delta.scale(-1)?] {
                        if !path.contains(&fact) {
                            path.push(fact);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn declare(&mut self, offset: i64, cell: Cell) -> Check<()> {
        let RegionLayout::Record { words, cells, .. } = &mut self.layout else {
            return Err("source record projection requires a record parameter".into());
        };
        if offset < -8 * i64::from(*words - 1) || offset + cell.width > 8 {
            return Err("source memory field exceeds the approved record layout".into());
        }
        for (&start, existing) in cells.iter() {
            if start == offset && existing.width == cell.width && existing.bits == cell.bits {
                return Ok(());
            }
            if start < offset + cell.width && offset < start + existing.width {
                return Err("overlapping typed fields in the approved record layout".into());
            }
        }
        cells.insert(offset, cell);
        Ok(())
    }

    fn declare_array(&mut self, offset: i64, len: usize) -> Check<()> {
        let end = offset
            .checked_add(i64::try_from(len).map_err(|_| "record byte array length overflow")?)
            .ok_or("record byte array offset overflow")?;
        for byte in offset..end {
            self.declare(byte, Cell { width: 1, bits: 8 })?;
        }
        if let RegionLayout::Record {
            arrays: Some(arrays),
            ..
        } = &mut self.layout
        {
            let range = offset..end;
            if !arrays.contains(&range) {
                arrays.push(range);
            }
        }
        Ok(())
    }

    fn cell(&self, offset: i64, width: i64, write: bool) -> Check<Cell> {
        if (write && !self.write) || (!write && !self.read) {
            return Err("memory access exceeds the function's declared borrow effects".into());
        }
        match &self.layout {
            RegionLayout::Slice(_) => Err("slice accesses require the symbolic byte view".into()),
            RegionLayout::Record { cells, .. } => {
                let cell = cells
                    .get(&offset)
                    .ok_or("access is outside an approved record field")?;
                if cell.width != width {
                    return Err("access width differs from the approved record layout".into());
                }
                Ok(*cell)
            }
        }
    }

    fn byte_offsets(&self, path: &Path, offset: Linear) -> Check<Vec<(Path, i64)>> {
        if offset.terms.is_empty() {
            return Ok(vec![(
                path.clone(),
                i64::try_from(offset.constant).map_err(|_| "memory index is out of range")?,
            )]);
        }
        let RegionLayout::Record { cells, .. } = &self.layout else {
            return Err("symbolic slice index exceeds the native memory verifier subset".into());
        };
        let offsets: Vec<_> = cells
            .iter()
            .filter(|(_, cell)| cell.width == 1)
            .map(|(&offset, _)| offset)
            .collect();
        let (Some(&first), Some(&last)) = (offsets.first(), offsets.last()) else {
            return Err("symbolic byte access has no approved record storage".into());
        };
        // Check coverage before partitioning. Every feasible integer in the
        // closed interval gets checked, including holes between array fields.
        if !implies(path, &offset.clone().sub(number(i128::from(first)))?)?
            || !implies(path, &number(i128::from(last)).sub(offset.clone())?)?
        {
            return Err("symbolic byte access may exceed the approved record storage".into());
        }
        let mut positions = Vec::new();
        for position in first..=last {
            let at = offset.clone().sub(number(i128::from(position)))?;
            positions.extend(
                restrict(path, &at, Relation::Eq)?
                    .into_iter()
                    .map(|path| (path, position)),
            );
        }
        Ok(positions)
    }
}

type Writes = BTreeMap<i64, Linear>;
type SliceWrites = Vec<(Linear, Linear)>;

fn disjoint_slice_views(
    path: &Path,
    left_offset: &Linear,
    left_length: &Linear,
    right_offset: &Linear,
    right_length: &Linear,
) -> Check<bool> {
    let zero = number(0);
    Ok(equal(path, left_length, &zero)?
        || equal(path, right_length, &zero)?
        || implies(
            path,
            &right_offset
                .clone()
                .sub(left_offset.clone())?
                .sub(left_length.clone())?,
        )?
        || implies(
            path,
            &left_offset
                .clone()
                .sub(right_offset.clone())?
                .sub(right_length.clone())?,
        )?)
}

fn number(value: i128) -> Linear {
    Linear::constant(value)
}

fn multiply(left: Linear, right: Linear) -> Check<Linear> {
    if right.terms.is_empty() {
        left.scale(right.constant)
    } else if left.terms.is_empty() {
        right.scale(left.constant)
    } else {
        Err("native memory validation requires affine multiplication".into())
    }
}

fn input_cell(offset: i64) -> Linear {
    Linear::symbol(MEMORY_SYMBOL_START + (offset + MAX_REGION_BYTES) as usize)
}

fn constrain_width(path: &mut Path, value: &Linear, width: u8) -> Check<()> {
    let max = number(modulus(width) - 1).sub(value.clone())?;
    for fact in [value.clone(), max] {
        if !path.contains(&fact) {
            path.push(fact);
        }
    }
    Ok(())
}

fn check_width(path: &Path, value: &Linear, width: u8) -> Check<()> {
    if !implies(path, value)? || !implies(path, &number(modulus(width) - 1).sub(value.clone())?)? {
        return Err("value may exceed its declared width".into());
    }
    Ok(())
}

fn load(
    boundary: &Boundary,
    path: &mut Path,
    writes: &Writes,
    offset: i64,
    width: i64,
) -> Check<Linear> {
    let cell = boundary.cell(offset, width, false)?;
    if let Some(value) = writes.get(&offset) {
        return Ok(value.clone());
    }
    let value = input_cell(offset);
    constrain_width(path, &value, cell.bits)?;
    Ok(value)
}

fn store(
    boundary: &Boundary,
    path: &Path,
    writes: &mut Writes,
    offset: i64,
    width: i64,
    value: Linear,
) -> Check<()> {
    let cell = boundary.cell(offset, width, true)?;
    check_width(path, &value, cell.bits)?;
    writes.insert(offset, value);
    Ok(())
}

struct Execution {
    path: Path,
    result: Option<Vec<Linear>>,
    writes: Writes,
    slice_writes: SliceWrites,
    calls: Vec<CallEvent>,
}

impl Execution {
    fn wrote(&self) -> bool {
        !self.writes.is_empty() || !self.slice_writes.is_empty()
    }
}

#[derive(Clone)]
struct CallEvent {
    function: usize,
    depth: usize,
    arguments: Vec<Argument>,
    result: Option<Vec<Linear>>,
}

#[derive(Clone)]
enum Argument {
    Words(Vec<Linear>),
    Slice {
        offset: Linear,
        length: Linear,
        mutable: bool,
    },
}

impl Argument {
    fn parameter(&self, ty: Ty) -> contract::Parameter {
        match (self, ty) {
            (Self::Words(words), ty) if bits(ty).is_some() => {
                contract::Parameter::Scalar(words[0].clone())
            }
            (Self::Words(_), _) => contract::Parameter::Other,
            (Self::Slice { length, .. }, _) => contract::Parameter::Slice(length.clone()),
        }
    }
}

fn equal_words(path: &Path, expected: &[Linear], actual: &[Linear]) -> Check<bool> {
    if expected.len() != actual.len() {
        return Ok(false);
    }
    for (expected, actual) in expected.iter().zip(actual) {
        if !equal(path, expected, actual)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn compare_calls(path: &Path, expected: &[CallEvent], actual: &[CallEvent]) -> Check<()> {
    if expected.len() != actual.len() {
        return Err("native slice call count differs from the typed core".into());
    }
    for (expected, actual) in expected.iter().zip(actual) {
        if expected.function != actual.function
            || expected.depth != actual.depth
            || expected.arguments.len() != actual.arguments.len()
        {
            return Err("native slice call tree or signature differs from the typed core".into());
        }
        for (expected, actual) in expected.arguments.iter().zip(&actual.arguments) {
            let matches = match (expected, actual) {
                (Argument::Words(expected), Argument::Words(actual)) => {
                    equal_words(path, expected, actual)?
                }
                (
                    Argument::Slice {
                        offset: expected_offset,
                        length: expected_length,
                        mutable: expected_mutable,
                    },
                    Argument::Slice {
                        offset: actual_offset,
                        length: actual_length,
                        mutable: actual_mutable,
                    },
                ) => {
                    expected_mutable == actual_mutable
                        && equal(path, expected_offset, actual_offset)?
                        && equal(path, expected_length, actual_length)?
                }
                _ => false,
            };
            if !matches {
                return Err("native slice call arguments differ from the typed core".into());
            }
        }
        let returns = match (&expected.result, &actual.result) {
            (None, None) => true,
            (Some(expected), Some(actual)) => equal_words(path, expected, actual)?,
            _ => false,
        };
        if !returns {
            return Err("native slice callee return or trap differs from the typed core".into());
        }
    }
    Ok(())
}

fn compare(
    source: &[Execution],
    native: &[Execution],
    boundary: &mut Boundary,
    check_calls: bool,
    check_writes: bool,
) -> Check<()> {
    if source.is_empty() || native.is_empty() {
        return Err("native memory validation found no feasible execution path".into());
    }
    let mut budget = Budget(MAX_STEPS);
    let mut paired = false;
    for expected in source {
        for actual in native {
            budget.step()?;
            let mut path = join_paths(&expected.path, &actual.path);
            if !possible(&path)? {
                continue;
            }
            boundary.reconcile_reads(&mut path)?;
            if !possible(&path)? {
                continue;
            }
            paired = true;
            if check_calls {
                compare_calls(&path, &expected.calls, &actual.calls)?;
            }
            match (&expected.result, &actual.result) {
                (None, None) => {}
                (Some(expected), Some(actual)) if expected.len() == actual.len() => {
                    if !equal_words(&path, expected, actual)? {
                        return Err(
                            "native return value differs from the typed memory function".into()
                        );
                    }
                }
                _ => {
                    return Err(
                        "native return or trap behavior differs from the typed memory function"
                            .into(),
                    );
                }
            }
            if check_writes && expected.wrote() != actual.wrote() {
                return Err("native write effect differs from the typed frame guarantee".into());
            }
            for &offset in expected.writes.keys().chain(actual.writes.keys()) {
                let RegionLayout::Record { cells, .. } = &boundary.layout else {
                    return Err("immutable slice has a native write".into());
                };
                let initial = input_cell(offset);
                constrain_width(&mut path, &initial, cells[&offset].bits)?;
                let expected = expected.writes.get(&offset).unwrap_or(&initial);
                let actual = actual.writes.get(&offset).unwrap_or(&initial);
                if !equal(&path, expected, actual)? {
                    return Err("native final memory differs from the typed memory function".into());
                }
            }
            compare_slice_writes(
                &path,
                &expected.slice_writes,
                &actual.slice_writes,
                boundary,
                &mut budget,
            )?;
        }
    }
    if paired {
        Ok(())
    } else {
        Err("native memory validation found no compatible execution paths".into())
    }
}

fn compare_slice_writes(
    path: &Path,
    expected: &SliceWrites,
    actual: &SliceWrites,
    boundary: &mut Boundary,
    budget: &mut Budget,
) -> Check<()> {
    if expected == actual {
        return Ok(());
    }
    // All addresses absent from both histories still contain the input byte.
    let touched = expected
        .iter()
        .chain(actual)
        .map(|(offset, _)| offset)
        .collect::<std::collections::BTreeSet<_>>();
    for offset in touched {
        for (path, expected) in boundary.slice_value(path.clone(), expected, offset)? {
            for (mut path, actual) in boundary.slice_value(path, actual, offset)? {
                budget.step()?;
                boundary.reconcile_reads(&mut path)?;
                if possible(&path)? && !equal(&path, &expected, &actual)? {
                    return Err(
                        "native final slice memory differs from the typed memory function".into(),
                    );
                }
            }
        }
    }
    Ok(())
}

#[derive(Debug)]
pub enum Premise {
    ByteSlice,
    MutableByteSlice,
    ReadOnlyRecord,
    MutableRecord,
}

fn admits_record(function: &Function) -> bool {
    !function.host_io
        && function.proof.requires.is_empty()
        && function.locals.len() <= 80
        && (1..=8).contains(&function.parameters)
        && function.result.words() <= 8
        && matches!(function.locals.first(), Some(Ty::RecordRef { .. }))
        && function
            .locals
            .get(1..function.parameters)
            .is_some_and(|rest| rest.iter().all(|&ty| bits(ty).is_some()))
}

pub(crate) fn has_frame_guarantee(function: &Function) -> bool {
    function
        .proof
        .ensures
        .as_ref()
        .is_some_and(|(_, predicate)| predicate.refers_to_frame(0))
}

pub(crate) fn is_byte_slice(function: &Function) -> bool {
    function.parameters != 0
        && matches!(
            function.locals.first(),
            Some(Ty::Slice {
                element: Element::Unsigned(8),
                ..
            })
        )
}

#[derive(Clone, Copy)]
pub(crate) enum SliceSpec {
    CacheStep,
}

/// The linked instructions that a symbolic execution interprets.
#[derive(Clone, Copy)]
enum Linked<'a> {
    Arm64(&'a [u8]),
    Amd64(&'a [u8], crate::macho_amd64::Lowering),
}

impl Linked<'_> {
    fn execute(
        self,
        range: Range<usize>,
        parameters: Vec<Register>,
        path: Path,
        result: Ty,
        boundary: &mut Boundary,
        entry: Option<(&Program, &LinkedFunctions, usize)>,
    ) -> Check<Vec<Execution>> {
        match self {
            Self::Arm64(text) => {
                machine::execute(text, range, parameters, path, result, boundary, entry)
            }
            Self::Amd64(text, lowering) => machine_amd64::execute(
                text, range, parameters, path, result, boundary, entry, lowering,
            ),
        }
    }
}

pub(crate) fn verify_linked_slice(
    image: &PureImage<'_>,
    program: &Program,
    id: usize,
    linked: &LinkedFunctions,
    spec: Option<SliceSpec>,
) -> Check<Premise> {
    verify_slice_body(Linked::Arm64(image.text), program, id, linked, spec)
}

/// Check a byte-slice function of an x86-64 macOS image of either lowering.
pub(crate) fn verify_linked_slice_amd64(
    text: &[u8],
    program: &Program,
    id: usize,
    linked: &LinkedFunctions,
    spec: Option<SliceSpec>,
    lowering: crate::macho_amd64::Lowering,
) -> Check<Premise> {
    verify_slice_body(Linked::Amd64(text, lowering), program, id, linked, spec)
}

fn verify_slice_body(
    image: Linked<'_>,
    program: &Program,
    id: usize,
    linked: &LinkedFunctions,
    spec: Option<SliceSpec>,
) -> Check<Premise> {
    let function = program
        .functions
        .get(id)
        .ok_or("unknown typed native memory function")?;
    let types = function
        .locals
        .get(..function.parameters)
        .ok_or("missing parameter types")?;
    if !is_byte_slice(function)
        || function.host_io
        || function.locals.len() > 80
        || types.len() > 7
        || types[1..].iter().any(|&ty| bits(ty).is_none())
        || function.result.words() > 8
    {
        return Err("typed function is outside the byte-slice verifier subset".into());
    }
    let mutable = types[0].borrow_mutability() == Some(true);
    if spec.is_some()
        && (mutable
            || types[1..] != [Ty::Unsigned(64); 3]
            || !matches!(function.result, Ty::Aggregate { words: 4, .. })
            || !function.proof.requires.is_empty())
    {
        return Err("cache-step specification requires the four-field decoder ABI".into());
    }
    let range = linked
        .ranges
        .get(&id)
        .ok_or("selected function has no linked body")?;
    let length = Linear::symbol(0);
    let mut path = Path::new();
    constrain_width(&mut path, &length, 64)?;
    let mut locals = vec![None; function.locals.len()];
    locals[0] = Some(source::Value::View(source::View {
        offset: number(0),
        length: length.clone(),
        mutable,
        read: function.reads.contains(&0),
        write: function.proof.writes.contains(&0),
    }));
    let mut registers = vec![
        Register::SliceAddress {
            view: 0,
            offset: number(0),
        },
        Register::Scalar(length.clone()),
    ];
    let mut arguments = vec![contract::Parameter::Slice(length.clone())];
    let mut inputs = vec![length.clone()];
    for (id, &ty) in types.iter().enumerate().skip(1) {
        let input = Linear::symbol(id);
        constrain_width(
            &mut path,
            &input,
            bits(ty).ok_or("expected scalar argument")?,
        )?;
        inputs.push(input.clone());
        arguments.push(contract::Parameter::Scalar(input.clone()));
        registers.push(Register::Scalar(input.clone()));
        locals[id] = Some(source::Value::number(input));
    }
    let mut boundary = Boundary {
        layout: RegionLayout::Slice(length),
        read: function.reads.contains(&0),
        write: mutable && function.proof.writes.contains(&0),
        slice_reads: BTreeMap::new(),
    };
    let paths = contract::assume_call_requirements(path, &function.proof.requires, &arguments)?;
    if paths.is_empty() {
        return Err("native memory function has no feasible input premise".into());
    }
    for path in paths {
        let source = source::execute(
            function,
            locals.clone(),
            path.clone(),
            &mut boundary,
            &program.functions,
        )?;
        let native = image.execute(
            range.clone(),
            registers.clone(),
            path.clone(),
            function.result,
            &mut boundary,
            Some((program, linked, id)),
        )?;
        if let Some(SliceSpec::CacheStep) = spec {
            let expected = cache_step::execute(&inputs, path, &mut boundary)?;
            compare(&expected, &source, &mut boundary, false, false)
                .map_err(|error| format!("typed decoder disagrees with the Lean model: {error}"))?;
            compare(&expected, &native, &mut boundary, false, false).map_err(|error| {
                format!("native decoder disagrees with the Lean model: {error}")
            })?;
        }
        compare(
            &source,
            &native,
            &mut boundary,
            true,
            has_frame_guarantee(function),
        )?;
    }
    Ok(if mutable {
        Premise::MutableByteSlice
    } else {
        Premise::ByteSlice
    })
}

/// Check the precise range bound to an independently elaborated function.
/// The caller must establish the borrowed region premise before invoking it.
pub fn verify_record(
    image: &PureImage<'_>,
    program: &Program,
    id: usize,
    range: Range<usize>,
    linked: &LinkedFunctions,
) -> Check<Premise> {
    verify_record_body(Linked::Arm64(image.text), program, id, range, linked, false)
}

/// Check a record function of an x86-64 macOS image of either lowering.
pub(crate) fn verify_record_amd64(
    text: &[u8],
    program: &Program,
    id: usize,
    range: Range<usize>,
    linked: &LinkedFunctions,
    lowering: crate::macho_amd64::Lowering,
) -> Check<Premise> {
    verify_record_body(Linked::Amd64(text, lowering), program, id, range, linked, false)
}

pub(crate) fn verify_mutex_callback(
    image: &PureImage<'_>,
    program: &Program,
    id: usize,
    linked: &LinkedFunctions,
    update: bool,
) -> Check<()> {
    verify_callback_body(Linked::Arm64(image.text), program, id, linked, update)
}

/// Check a mutex callback of an x86-64 macOS image of either lowering.
pub(crate) fn verify_mutex_callback_amd64(
    text: &[u8],
    program: &Program,
    id: usize,
    linked: &LinkedFunctions,
    update: bool,
    lowering: crate::macho_amd64::Lowering,
) -> Check<()> {
    verify_callback_body(Linked::Amd64(text, lowering), program, id, linked, update)
}

fn verify_callback_body(
    image: Linked<'_>,
    program: &Program,
    id: usize,
    linked: &LinkedFunctions,
    update: bool,
) -> Check<()> {
    let function = program.functions.get(id).ok_or("unknown mutex callback")?;
    let expected = if update { Ty::Unit } else { Ty::Bool };
    if function.parameters != 1
        || function.result != expected
        || !function.proof.terminates
        || !matches!(function.locals.first(),
            Some(Ty::RecordRef { words: 1..=7, mutable, .. }) if *mutable == update)
    {
        return Err("invalid approved mutex callback ABI".into());
    }
    let range = linked
        .ranges
        .get(&id)
        .ok_or("mutex callback has no linked body")?;
    verify_record_body(image, program, id, range.clone(), linked, true)?;
    Ok(())
}

fn verify_record_body(
    image: Linked<'_>,
    program: &Program,
    id: usize,
    range: Range<usize>,
    linked: &LinkedFunctions,
    require_return: bool,
) -> Check<Premise> {
    let function = program
        .functions
        .get(id)
        .ok_or("unknown typed native memory function")?;
    if !admits_record(function) {
        return Err(
            "typed function is outside the admitted native memory-validation subset".into(),
        );
    }
    let read = function.reads.contains(&0);
    let mutable = function.locals[0].borrow_mutability() == Some(true);
    let write = mutable && function.proof.writes.contains(&0);
    let composed = !function.calls.is_empty();
    let mut path = Path::new();
    let (layout, first, mut parameters, premise) = match function.locals[0] {
        Ty::RecordRef { words, .. } if (1..=MAX_REGION_BYTES as u8 / 8).contains(&words) => (
            RegionLayout::Record {
                words,
                cells: BTreeMap::new(),
                arrays: composed.then(Vec::new),
            },
            source::Value::Record,
            vec![Register::BorrowedAddress(0)],
            if mutable {
                Premise::MutableRecord
            } else {
                Premise::ReadOnlyRecord
            },
        ),
        _ => return Err("unsupported borrowed parameter layout".into()),
    };
    let mut boundary = Boundary {
        layout,
        read,
        write,
        slice_reads: BTreeMap::new(),
    };
    let mut locals = vec![None; function.locals.len()];
    locals[0] = Some(first);
    for (id, local) in locals
        .iter_mut()
        .enumerate()
        .take(function.parameters)
        .skip(1)
    {
        let value = Linear::symbol(id);
        let width =
            bits(function.locals[id]).ok_or("invalid native memory scalar argument type")?;
        constrain_width(&mut path, &value, width)?;
        *local = Some(source::Value::number(value.clone()));
        parameters.push(Register::Scalar(value));
    }
    if parameters.len() > 8 {
        return Err("native memory function exceeds the argument-register capacity".into());
    }
    let source = source::execute(
        function,
        locals,
        path.clone(),
        &mut boundary,
        &program.functions,
    )?;
    let native = image.execute(
        range,
        parameters,
        path,
        function.result,
        &mut boundary,
        composed.then_some((program, linked, id)),
    )?;
    if require_return
        && source
            .iter()
            .chain(&native)
            .any(|path| path.result.is_none())
    {
        return Err("mutex callback can trap for an admitted candidate".into());
    }
    compare(
        &source,
        &native,
        &mut boundary,
        composed,
        has_frame_guarantee(function),
    )?;
    Ok(premise)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_a_native_write_that_preserves_the_original_byte() {
        let mut boundary = Boundary {
            layout: RegionLayout::Slice(number(1)),
            read: true,
            write: true,
            slice_reads: BTreeMap::new(),
        };
        let mut path = Path::new();
        let initial = boundary.initial_byte(&mut path, number(0)).unwrap();
        let returns = |slice_writes| Execution {
            path: path.clone(),
            result: Some(vec![number(0)]),
            writes: Writes::new(),
            slice_writes,
            calls: Vec::new(),
        };
        let source = [returns(Vec::new())];
        let native = [returns(vec![(number(0), initial)])];
        compare(&source, &native, &mut boundary, false, false).unwrap();
        assert!(
            compare(&source, &native, &mut boundary, false, true)
                .unwrap_err()
                .contains("typed frame guarantee")
        );
    }

    #[test]
    fn symbolic_slice_reads_agree_on_paths_where_addresses_coincide() {
        let mut boundary = Boundary {
            layout: RegionLayout::Slice(number(2)),
            read: true,
            write: false,
            slice_reads: BTreeMap::new(),
        };
        let left = Linear::symbol(0);
        let right = Linear::symbol(1);
        let mut path = Path::new();
        constrain_width(&mut path, &left, 1).unwrap();
        constrain_width(&mut path, &right, 1).unwrap();
        let a = boundary.initial_byte(&mut path, left.clone()).unwrap();
        let b = boundary.initial_byte(&mut path, right.clone()).unwrap();
        boundary.reconcile_reads(&mut path).unwrap();
        assert!(!equal(&path, &a, &b).unwrap());
        path.push(left.clone().sub(right.clone()).unwrap());
        path.push(right.sub(left).unwrap());
        boundary.reconcile_reads(&mut path).unwrap();
        assert!(equal(&path, &a, &b).unwrap());
    }

    #[test]
    fn compares_symbolic_writes_in_last_store_order() {
        let mut boundary = Boundary {
            layout: RegionLayout::Slice(number(2)),
            read: false,
            write: true,
            slice_reads: BTreeMap::new(),
        };
        let left = Linear::symbol(0);
        let right = Linear::symbol(1);
        let mut path = Path::new();
        constrain_width(&mut path, &left, 1).unwrap();
        constrain_width(&mut path, &right, 1).unwrap();
        let expected = vec![(left.clone(), number(11)), (right.clone(), number(22))];
        let actual = expected.iter().cloned().rev().collect();
        let mut budget = Budget(MAX_STEPS);
        assert!(
            compare_slice_writes(&path, &expected, &actual, &mut boundary, &mut budget)
                .unwrap_err()
                .contains("final slice memory")
        );
        path.push(right.sub(left).unwrap().sub(number(1)).unwrap());
        compare_slice_writes(&path, &expected, &actual, &mut boundary, &mut budget).unwrap();
    }

    #[test]
    fn readonly_slice_call_comparison_preserves_the_caller_tree() {
        let call = |function, depth| CallEvent {
            function,
            depth,
            arguments: Vec::new(),
            result: Some(Vec::new()),
        };
        let siblings = [call(1, 1), call(2, 1)];
        let nested = [call(1, 1), call(2, 2)];
        assert!(compare_calls(&Path::new(), &siblings, &nested).is_err());
    }
}
