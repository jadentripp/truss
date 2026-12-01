// Copyright Bret Taylor

//! Concrete translation validation for a closed entry point.
//!
//! The two executions share no values or addresses. The source execution
//! supplies an expected call tree, including each borrow's identity and
//! bytes before and after the call. The ARM64 execution must realize that
//! tree through its actual BL sites and ABI registers.

use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use crate::{
    darwin_amd64::Adapter,
    host::Import,
    ir::{Program, Ty},
    linked::PureImage,
    macho_amd64::Lowering,
    native_validate::{Check, LinkedCall},
};

#[path = "program/amd64.rs"]
mod amd64;
#[path = "program/machine.rs"]
mod machine;
#[path = "program/source.rs"]
mod source;

const MAX_STEPS: usize = 65_536;
const MAX_DEPTH: usize = 32;
pub(crate) const MAX_ALLOCATION_BYTES: usize = 256;
pub(crate) const MAX_HEAP_REQUESTS: usize = 16;
const HEAP_OWNER: usize = usize::MAX;
const EMPTY_ALLOCATION: usize = usize::MAX;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Place {
    owner: usize,
    allocation: usize,
    start: usize,
    allocation_width: usize,
    width: usize,
    mutable: bool,
}

struct Borrow {
    place: Place,
    before: Vec<u8>,
    after: Vec<u8>,
}

#[derive(Clone)]
struct Region {
    place: Option<Place>,
    bytes: Vec<u8>,
}

#[derive(Clone)]
enum StorageWord {
    Scalar(u64),
    Pointer(Region),
}

impl StorageWord {
    fn allocation(&self) -> Option<usize> {
        match self {
            Self::Pointer(region) => region.place.as_ref().map(|place| place.allocation),
            Self::Scalar(_) => None,
        }
    }
}

enum Argument {
    Words(Vec<u64>),
    Borrow(Borrow),
    Region(Region),
    Storage(Vec<StorageWord>),
}

#[derive(Clone)]
enum Outcome {
    Words(Vec<u64>),
    Region(Region),
    Storage(Vec<StorageWord>),
}

impl Outcome {
    fn allocations(&self) -> impl Iterator<Item = usize> + '_ {
        let (region, storage): (Option<usize>, &[StorageWord]) = match self {
            Self::Words(_) => (None, &[]),
            Self::Region(region) => (region.place.as_ref().map(|place| place.allocation), &[]),
            Self::Storage(words) => (None, words),
        };
        region
            .into_iter()
            .chain(storage.iter().filter_map(StorageWord::allocation))
    }
}

enum HostEvent {
    Map {
        size: u64,
        result: Region,
        typed: bool,
    },
    Unmap(Region),
}

enum Event {
    Call(Box<Call>),
    Host(HostEvent),
    Access(HeapAccess),
}

struct HeapAccess {
    allocation: usize,
    offset: usize,
    bytes: Vec<u8>,
    write: bool,
}

#[derive(Clone, Copy)]
enum MappingPlan {
    Succeed,
    FailRequest(usize),
}

struct Call {
    serial: usize,
    function: usize,
    args: Vec<Argument>,
    events: Vec<Event>,
    result: Option<Outcome>,
}

pub fn verify_program(
    image: &PureImage<'_>,
    program: &Program,
    ranges: &BTreeMap<usize, Range<usize>>,
    calls: &BTreeMap<usize, Vec<LinkedCall>>,
) -> Check<BTreeSet<usize>> {
    check_entry(program)?;
    let expected = source::execute(program, None)?;
    machine::execute(
        image.text,
        program,
        ranges,
        calls,
        &BTreeMap::new(),
        &expected.root,
    )
}

/// Validate a closed entry point of an x86-64 macOS image of either lowering.
pub fn verify_program_amd64(
    text: &[u8],
    program: &Program,
    ranges: &BTreeMap<usize, Range<usize>>,
    calls: &BTreeMap<usize, Vec<LinkedCall>>,
    lowering: Lowering,
) -> Check<BTreeSet<usize>> {
    check_entry(program)?;
    let expected = source::execute(program, None)?;
    amd64::execute(text, program, ranges, calls, &BTreeMap::new(), &expected.root, lowering)
}

pub struct HeapScenario {
    pub failed_request: Option<usize>,
    pub mappings: usize,
    pub releases: usize,
    pub typed_accesses: usize,
    pub exit: u64,
}

pub struct HeapExecution {
    pub scenarios: Vec<HeapScenario>,
    pub functions: BTreeSet<usize>,
}

fn typed_accesses(call: &Call) -> usize {
    call.events
        .iter()
        .map(|event| match event {
            Event::Access(_) => 1,
            Event::Call(nested) => typed_accesses(nested),
            Event::Host(_) => 0,
        })
        .sum()
}

pub fn verify_heap(
    image: &PureImage<'_>,
    program: &Program,
    ranges: &BTreeMap<usize, Range<usize>>,
    calls: &BTreeMap<usize, Vec<LinkedCall>>,
    imports: &BTreeMap<usize, Import>,
) -> Check<HeapExecution> {
    heap_scenarios(program, |expected| {
        machine::execute(image.text, program, ranges, calls, imports, expected)
    })
}

/// Validate each mapping scenario of a self-hosted x86-64 macOS image, whose
/// mapping calls reach the audited adapters at the given call offsets.
pub fn verify_heap_amd64(
    text: &[u8],
    program: &Program,
    ranges: &BTreeMap<usize, Range<usize>>,
    calls: &BTreeMap<usize, Vec<LinkedCall>>,
    adapters: &BTreeMap<usize, &'static Adapter>,
    lowering: Lowering,
) -> Check<HeapExecution> {
    heap_scenarios(program, |expected| {
        amd64::execute(text, program, ranges, calls, adapters, expected, lowering)
    })
}

fn heap_scenarios(
    program: &Program,
    native: impl Fn(&Call) -> Check<BTreeSet<usize>>,
) -> Check<HeapExecution> {
    check_entry(program)?;
    let baseline = source::execute(program, Some(MappingPlan::Succeed))?;
    if baseline.requests == 0 {
        return Err("closed heap verification requires at least one mapping request".into());
    }
    let requests = baseline.requests;
    let mut outcomes = Vec::with_capacity(requests + 1);
    let mut functions = BTreeSet::new();
    for request in 0..=requests {
        let execution;
        let expected = if request == 0 {
            &baseline
        } else {
            execution = source::execute(program, Some(MappingPlan::FailRequest(request)))?;
            &execution
        };
        functions.extend(
            native(&expected.root).map_err(|error| format!("heap scenario {request}: {error}"))?,
        );
        let Some(Outcome::Words(exit)) = &expected.root.result else {
            return Err(format!("heap scenario {request} does not return from main"));
        };
        let [exit] = exit.as_slice() else {
            return Err("heap scenario returned a non-scalar exit value".into());
        };
        outcomes.push(HeapScenario {
            failed_request: (request != 0).then_some(request),
            mappings: expected.mappings,
            releases: expected.releases,
            typed_accesses: typed_accesses(&expected.root),
            exit: *exit,
        });
    }
    Ok(HeapExecution {
        scenarios: outcomes,
        functions,
    })
}

fn check_entry(program: &Program) -> Check<()> {
    let entry = program
        .functions
        .get(program.executable_entry()?)
        .ok_or("unknown approved process entry")?;
    if entry.parameters != 0 || entry.result != Ty::Unsigned(8) {
        return Err("native closed verification requires main() -> UInt8".into());
    }
    Ok(())
}
