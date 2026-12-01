// Copyright Bret Taylor

//! Symbolic translation validation for acyclic, pure scalar functions.
//!
//! The admitted source has scalar parameters and results, locals, constants,
//! checked affine arithmetic/conversions, comparisons and forward branches.
//! Under the private ABI (zero-extended scalar input words, aligned caller
//! stack with mapped space for the frame, saved frame/link registers), every
//! execution of the exact bytes must return the same scalar or trap as the
//! typed core. Machine paths may access
//! only initialized, allocated local stack words and must restore the ABI on
//! return. Linked scalar validation also checks acyclic direct calls. It
//! compares each reachable call and its arguments before introducing a fresh
//! symbolic return value. Unsupported syntax, instructions and proof budgets
//! fail closed.

#[path = "native_memory.rs"]
pub mod memory;
#[path = "native_return_frame.rs"]
pub(crate) mod return_frame;
#[path = "native_return_frame_amd64.rs"]
pub(crate) mod return_frame_amd64;

use std::{collections::BTreeMap, ops::Range};

use crate::{
    ir::{Binary, Block, Callee, Expr, ExprKind, Function, Stmt, Ty},
    linear::{Linear, implies},
    native_modulo::{LowMask, decode_low_mask, power_of_two},
};

#[path = "native_contract.rs"]
mod contract;

#[path = "native_validate_amd64.rs"]
mod amd64;
#[path = "native_integer.rs"]
mod integer;

#[path = "native_rotate.rs"]
pub(crate) mod rotate;


type Check<T> = Result<T, String>;
type Path = Vec<Linear>;
const MAX_NODES: usize = 80;
const MAX_STEPS: usize = 32_768;
const MAX_PATHS: usize = 128;
const MAX_NATIVE_WORDS: usize = 2048;
const MAX_FRAME_BYTES: i64 = 4096;
const MAX_CALLS: usize = 32;

pub fn admits(function: &Function) -> bool {
    admits_body(function, false)
}

fn admits_body(function: &Function, linked: bool) -> bool {
    let mut remaining = MAX_NODES;
    function.parameters <= 8
        && function.parameters <= function.locals.len()
        && function.locals.len() <= MAX_NODES
        && (linked || function.proof.requires.is_empty())
        && function.locals.iter().all(|&ty| scalar_bits(ty).is_some())
        && (function.result == Ty::Unit || scalar_bits(function.result).is_some())
        && admitted_block(&function.body, &mut remaining, linked)
}

fn consume_node(remaining: &mut usize) -> bool {
    if *remaining == 0 {
        return false;
    }
    *remaining -= 1;
    true
}

fn admitted_block(block: &Block, remaining: &mut usize, linked: bool) -> bool {
    consume_node(remaining)
        && block.statements.iter().all(|statement| {
            consume_node(remaining)
                && match statement {
                    Stmt::Set(_, expression)
                    | Stmt::Eval(expression)
                    | Stmt::Return(expression) => admitted_expr(expression, remaining, linked),
                    Stmt::Assert(_) | Stmt::ApplyLemma { .. } | Stmt::ScopeCheck(_) => true,
                    _ => false,
                }
        })
        && block
            .tail
            .as_ref()
            .is_none_or(|expression| admitted_expr(expression, remaining, linked))
}

fn admitted_expr(expression: &Expr, remaining: &mut usize, linked: bool) -> bool {
    consume_node(remaining)
        && (expression.ty == Ty::Unit || scalar_bits(expression.ty).is_some())
        && match &expression.kind {
            ExprKind::Unit | ExprKind::Number(_) | ExprKind::Local(_) => true,
            ExprKind::Cast { value, .. } | ExprKind::Reinterpret(value) => {
                admitted_expr(value, remaining, linked)
            }
            ExprKind::WrappingInteger {
                op: Binary::Add | Binary::Subtract,
                left,
                right,
            } => admitted_expr(left, remaining, linked) && admitted_expr(right, remaining, linked),
            ExprKind::Binary {
                op, left, right, ..
            } => {
                let admitted = match op {
                    Binary::Multiply => false,
                    _ if op.bitwise() => false,
                    Binary::Divide | Binary::Modulo if matches!(left.ty, Ty::Signed(_)) => {
                        matches!(right.kind, ExprKind::Number(_))
                    }
                    Binary::Divide => false,
                    Binary::Modulo => {
                        linked
                            && matches!(&right.kind, ExprKind::Number(divisor)
                            if *divisor >= 2 && divisor.is_power_of_two())
                    }
                    _ => true,
                };
                admitted
                    && admitted_expr(left, remaining, linked)
                    && admitted_expr(right, remaining, linked)
            }
            ExprKind::If {
                condition,
                then_body,
                else_body,
            } => {
                admitted_expr(condition, remaining, linked)
                    && admitted_block(then_body, remaining, linked)
                    && else_body
                        .as_ref()
                        .is_none_or(|block| admitted_block(block, remaining, linked))
            }
            ExprKind::Call {
                callee: Callee::Function(_),
                args,
            } => linked && args.iter().all(|arg| admitted_expr(arg, remaining, linked)),
            _ => false,
        }
}

fn signed_block(block: &Block) -> bool {
    block.statements.iter().any(|stmt| match stmt {
        Stmt::Set(_, expr) | Stmt::Eval(expr) | Stmt::Return(expr) => signed_expr(expr),
        _ => false,
    }) || block.tail.as_deref().is_some_and(signed_expr)
}

fn signed_expr(expr: &Expr) -> bool {
    matches!(expr.ty, Ty::Signed(_))
        || match &expr.kind {
            ExprKind::Cast { value, .. } | ExprKind::Reinterpret(value) => signed_expr(value),
            ExprKind::Binary { left, right, .. } => signed_expr(left) || signed_expr(right),
            ExprKind::Call { args, .. } => args.iter().any(signed_expr),
            ExprKind::WrappingInteger { .. } => true,
            ExprKind::If {
                condition,
                then_body,
                else_body,
            } => {
                signed_expr(condition)
                    || signed_block(then_body)
                    || else_body.as_ref().is_some_and(signed_block)
            }
            _ => false,
        }
}

fn bits(ty: Ty) -> Option<u8> {
    match ty {
        Ty::Bool => Some(1),
        Ty::Unsigned(bits @ (8 | 16 | 32 | 64)) => Some(bits),
        _ => None,
    }
}

fn scalar_bits(ty: Ty) -> Option<u8> {
    match ty {
        Ty::Signed(bits @ (8 | 16 | 32 | 64)) => Some(bits),
        _ => bits(ty),
    }
}

fn modulus(bits: u8) -> i128 {
    1_i128 << bits
}

pub fn validate(function: &Function, encoded: &[u8]) -> Check<()> {
    validate_body(function, encoded, None, &[], &[])
}

pub struct LinkedCall {
    pub offset: usize,
    pub function: usize,
    pub(crate) rotate: Option<rotate::Literal>,
    pub(crate) record_probe: Option<memory::record_probe::Inline>,
}

impl LinkedCall {
    pub(crate) fn direct(offset: usize, function: usize) -> Self {
        Self {
            offset,
            function,
            rotate: None,
            record_probe: None,
        }
    }

    // For an inline probe, offset names the executable entry. Its linked
    // reference sits at a separate, unreachable instruction in that bundle.
    pub(crate) fn reference_offset(&self) -> usize {
        self.offset
            + self
                .record_probe
                .map_or(0, |_| memory::record_probe::INLINE_TARGET)
    }
}

pub fn validate_composed(
    function: &Function,
    text: &[u8],
    range: Range<usize>,
    calls: &[LinkedCall],
    functions: &[Function],
) -> Check<()> {
    let trap = text.len().checked_sub(4).ok_or("missing native trap")?;
    if !range.start.is_multiple_of(4)
        || range.end > trap
        || !trap.is_multiple_of(4)
        || text[trap..] != 0xd420_0000u32.to_le_bytes()
    {
        return Err("invalid native function range or shared trap".into());
    }
    let encoded = text
        .get(range.clone())
        .ok_or("invalid native function range")?;
    validate_body(
        function,
        encoded,
        Some((trap - range.start) / 4),
        calls,
        functions,
    )
}

fn validate_body(
    function: &Function,
    encoded: &[u8],
    shared_trap: Option<usize>,
    calls: &[LinkedCall],
    functions: &[Function],
) -> Check<()> {
    if !admits_body(function, shared_trap.is_some()) {
        return Err("typed function is outside the admitted native-validation subset".into());
    }
    let signed = function.locals.iter().any(|ty| matches!(ty, Ty::Signed(_)))
        || matches!(function.result, Ty::Signed(_))
        || signed_block(&function.body);
    let machine = decode_body(encoded, shared_trap, calls, signed)?;
    validate_executions(function, functions, |path, parameters| {
        execute_machine(&machine, path, parameters, function.result, functions, signed)
    })
}

/// Validate a scalar function of an x86-64 macOS image of either lowering.
pub fn validate_composed_amd64(
    function: &Function,
    text: &[u8],
    range: Range<usize>,
    calls: &[LinkedCall],
    functions: &[Function],
    lowering: crate::macho_amd64::Lowering,
) -> Check<()> {
    if !admits_body(function, true) {
        return Err("typed function is outside the admitted native-validation subset".into());
    }
    validate_executions(function, functions, |path, parameters| {
        amd64::execute(text, &range, calls, path, parameters, function.result, functions, lowering)
    })
}

// Compare every feasible typed-core execution with every feasible native one.
fn validate_executions(
    function: &Function,
    functions: &[Function],
    mut execute: impl FnMut(Path, Vec<Linear>) -> Check<Vec<Execution>>,
) -> Check<()> {
    let mut path = Path::new();
    let parameters: Vec<_> = function.locals[..function.parameters]
        .iter()
        .enumerate()
        .map(|(id, &ty)| {
            let value = Linear::symbol(id);
            path.push(value.clone());
            path.push(Linear::constant(modulus(scalar_bits(ty).unwrap()) - 1).sub(value.clone())?);
            Ok(value)
        })
        .collect::<Check<_>>()?;
    let mut locals = vec![None; function.locals.len()];
    for (local, value) in locals.iter_mut().zip(&parameters) {
        *local = Some(value.clone());
    }
    let mut source_run = SourceRun {
        budget: Budget(MAX_STEPS),
        functions,
        input_words: parameters.len(),
    };
    let mut source = Vec::new();
    let mut native = Vec::new();
    for path in assume_requirements(&path, function, &parameters)? {
        source.extend(
            source_block(
                &function.body,
                SourceState {
                    locals: locals.clone(),
                    path: path.clone(),
                    calls: Vec::new(),
                },
                &mut source_run,
            )?
            .into_iter()
            .map(|step| Execution {
                path: step.state.path,
                calls: step.state.calls,
                outcome: match step.flow {
                    Flow::Value(value) | Flow::Return(value) => Outcome::Return(value),
                    Flow::Trap => Outcome::Trap,
                },
            }),
        );
        native.extend(execute(path, parameters.clone())?);
        limit(&source)?;
        limit(&native)?;
    }
    if source.is_empty() || native.is_empty() {
        return Err("native validation found no feasible execution path".into());
    }
    let mut comparisons = Budget(MAX_STEPS);
    for source in &source {
        for native in &native {
            comparisons.step()?;
            compare_calls(source, native, &mut comparisons)?;
            let path = join_paths(&source.path, &native.path);
            if !possible(&path)? {
                continue;
            }
            match (&source.outcome, &native.outcome) {
                (Outcome::Trap, Outcome::Trap) | (Outcome::Return(None), Outcome::Return(None)) => {
                }
                (Outcome::Return(Some(source)), Outcome::Return(Some(native))) => {
                    if !equal(&path, source, native)? {
                        return Err("native return value differs from the typed core".into());
                    }
                }
                _ => {
                    return Err("native return or trap behavior differs from the typed core".into());
                }
            }
        }
    }
    Ok(())
}

fn decode_body(
    encoded: &[u8],
    shared_trap: Option<usize>,
    calls: &[LinkedCall],
    signed: bool,
) -> Check<Vec<Instruction>> {
    if calls.iter().any(|call| call.record_probe.is_some()) {
        return Err(
            "symbolic scalar validation does not admit an inline cyclic record probe".into(),
        );
    }
    let (words, remainder) = encoded.as_chunks::<4>();
    if !remainder.is_empty() || words.is_empty() || words.len() > MAX_NATIVE_WORDS {
        return Err("invalid native function size or alignment".into());
    }
    words
        .iter()
        .enumerate()
        .map(|(index, &word)| {
            let word = u32::from_le_bytes(word);
            if word & 0xfc00_0000 == 0x9400_0000
                && let Some(call) = calls.iter().find(|call| call.offset == index * 4)
            {
                return Ok(Instruction::Call(call.function));
            }
            if signed && let Some(mask) = decode_low_mask(word) {
                return Ok(Instruction::AndLow(mask));
            }
            decode_linked(word, index, words.len(), shared_trap).map_err(|error| {
                format!(
                    "native offset {:#x}, instruction {word:#010x}: {error}",
                    index * 4
                )
            })
        })
        .collect()
}

struct Budget(usize);

impl Budget {
    fn step(&mut self) -> Check<()> {
        self.0 = self
            .0
            .checked_sub(1)
            .ok_or("native validation step budget exhausted")?;
        Ok(())
    }
}

fn limit<T>(paths: &[T]) -> Check<()> {
    if paths.len() > MAX_PATHS {
        Err("native validation path budget exhausted".into())
    } else {
        Ok(())
    }
}

fn possible(path: &Path) -> Check<bool> {
    Ok(!implies(path, &Linear::constant(-1))?)
}

fn constrain(mut path: Path, inequality: Linear) -> Check<Option<Path>> {
    if inequality.terms.is_empty() {
        return Ok((inequality.constant >= 0).then_some(path));
    }
    if !path.contains(&inequality) {
        path.push(inequality);
    }
    Ok(possible(&path)?.then_some(path))
}

#[derive(Clone, Copy)]
enum Relation {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Relation {
    fn negate(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
        }
    }
}

fn restrict(path: &Path, value: &Linear, relation: Relation) -> Check<Vec<Path>> {
    let strict = |value: Linear| value.sub(Linear::constant(1));
    let opposite = || value.clone().scale(-1);
    let paths = match relation {
        Relation::Eq => match constrain(path.clone(), value.clone())? {
            Some(path) => vec![constrain(path, opposite()?)?],
            None => vec![],
        },
        Relation::Ne => vec![
            constrain(path.clone(), strict(value.clone())?)?,
            constrain(path.clone(), strict(opposite()?)?)?,
        ],
        Relation::Lt => vec![constrain(path.clone(), strict(opposite()?)?)?],
        Relation::Le => vec![constrain(path.clone(), opposite()?)?],
        Relation::Gt => vec![constrain(path.clone(), strict(value.clone())?)?],
        Relation::Ge => vec![constrain(path.clone(), value.clone())?],
    };
    Ok(paths.into_iter().flatten().collect())
}

enum Outcome {
    Return(Option<Linear>),
    Trap,
}

#[derive(Clone)]
struct CallEvent {
    function: usize,
    arguments: Vec<Linear>,
    prefix: Path,
}

struct Execution {
    path: Path,
    calls: Vec<CallEvent>,
    outcome: Outcome,
}

fn join_paths(left: &Path, right: &Path) -> Path {
    let mut path = left.clone();
    for fact in right {
        if !path.contains(fact) {
            path.push(fact.clone());
        }
    }
    path
}

fn equal(path: &Path, left: &Linear, right: &Linear) -> Check<bool> {
    let diff = left.clone().sub(right.clone())?;
    Ok(implies(path, &diff)? && implies(path, &diff.scale(-1)?)?)
}

fn compare_calls(source: &Execution, native: &Execution, budget: &mut Budget) -> Check<()> {
    for index in 0..source.calls.len().max(native.calls.len()) {
        budget.step()?;
        let expected = source.calls.get(index);
        let actual = native.calls.get(index);
        // A later branch on an abstract return must not make a mismatched
        // earlier call appear unreachable.
        let path = join_paths(
            expected.map_or(&source.path, |call| &call.prefix),
            actual.map_or(&native.path, |call| &call.prefix),
        );
        if !possible(&path)? {
            continue;
        }
        let (Some(expected), Some(actual)) = (expected, actual) else {
            return Err("native execution makes or skips a typed-core call".into());
        };
        if expected.function != actual.function
            || expected.arguments.len() != actual.arguments.len()
        {
            return Err("native call target or arity differs from the typed core".into());
        }
        for (expected, actual) in expected.arguments.iter().zip(&actual.arguments) {
            if !equal(&path, expected, actual)? {
                return Err("native call passes a different scalar argument".into());
            }
        }
    }
    Ok(())
}

fn call_result(
    path: &mut Path,
    input_words: usize,
    index: usize,
    result: Ty,
) -> Check<Option<Linear>> {
    if index >= MAX_CALLS {
        return Err("native validation call budget exhausted".into());
    }
    if result == Ty::Unit {
        return Ok(None);
    }
    let width = scalar_bits(result).ok_or("native call result is outside the scalar ABI")?;
    let returned = Linear::symbol(input_words + index);
    path.push(returned.clone());
    path.push(Linear::constant(modulus(width) - 1).sub(returned.clone())?);
    Ok(Some(returned))
}

struct SourceRun<'a> {
    budget: Budget,
    functions: &'a [Function],
    input_words: usize,
}

impl SourceRun<'_> {
    fn step(&mut self) -> Check<()> {
        self.budget.step()
    }
}

#[derive(Clone)]
struct SourceState {
    locals: Vec<Option<Linear>>,
    path: Path,
    calls: Vec<CallEvent>,
}

enum Flow {
    Value(Option<Linear>),
    Return(Option<Linear>),
    Trap,
}

struct SourceStep {
    state: SourceState,
    flow: Flow,
}

impl SourceStep {
    fn value(state: SourceState, value: Option<Linear>) -> Self {
        Self {
            state,
            flow: Flow::Value(value),
        }
    }
}

fn scalar(value: Option<Linear>) -> Check<Linear> {
    value.ok_or_else(|| "source expression requires a scalar".into())
}

fn then_source(
    steps: Vec<SourceStep>,
    mut next: impl FnMut(SourceState, Option<Linear>) -> Check<Vec<SourceStep>>,
) -> Check<Vec<SourceStep>> {
    let mut output = Vec::new();
    for step in steps {
        match step.flow {
            Flow::Value(value) => output.extend(next(step.state, value)?),
            Flow::Return(_) | Flow::Trap => output.push(step),
        }
        limit(&output)?;
    }
    Ok(output)
}

fn source_block(
    block: &Block,
    state: SourceState,
    budget: &mut SourceRun<'_>,
) -> Check<Vec<SourceStep>> {
    let mut steps = vec![SourceStep::value(state, None)];
    for statement in &block.statements {
        budget.step()?;
        steps = then_source(steps, |state, _| {
            let expression = match statement {
                Stmt::Set(_, expr) | Stmt::Eval(expr) | Stmt::Return(expr) => expr,
                Stmt::Assert(_) | Stmt::ApplyLemma { .. } | Stmt::ScopeCheck(_) => {
                    return Ok(vec![SourceStep::value(state, None)]);
                }
                _ => return Err("unsupported source statement in native validation".into()),
            };
            let values = source_expr(expression, state, budget)?;
            then_source(values, |mut state, value| {
                let flow = match statement {
                    Stmt::Set(id, _) => {
                        let local = state.locals.get_mut(*id).ok_or("unknown source local")?;
                        *local = Some(scalar(value)?);
                        Flow::Value(None)
                    }
                    Stmt::Eval(_) => Flow::Value(None),
                    Stmt::Return(_) => Flow::Return(value),
                    _ => unreachable!(),
                };
                Ok(vec![SourceStep { state, flow }])
            })
        })?;
    }
    then_source(steps, |state, _| match &block.tail {
        Some(tail) => source_expr(tail, state, budget),
        None => Ok(vec![SourceStep::value(state, None)]),
    })
}

fn source_expr(
    expression: &Expr,
    state: SourceState,
    budget: &mut SourceRun<'_>,
) -> Check<Vec<SourceStep>> {
    budget.step()?;
    let quotient_id = 8 + MAX_CALLS + MAX_NATIVE_WORDS + budget.budget.0;
    match &expression.kind {
        ExprKind::Unit => Ok(vec![SourceStep::value(state, None)]),
        ExprKind::Number(value) => {
            let bits = scalar_bits(expression.ty).ok_or("source literal lacks a scalar type")?;
            let value = i128::from(*value);
            if value >= modulus(bits) {
                return Err("source literal exceeds its type".into());
            }
            Ok(vec![SourceStep::value(
                state,
                Some(Linear::constant(value)),
            )])
        }
        ExprKind::Local(id) => {
            let value = state
                .locals
                .get(*id)
                .and_then(Clone::clone)
                .ok_or("uninitialized source local")?;
            Ok(vec![SourceStep::value(state, Some(value))])
        }
        ExprKind::Cast { value, checked } => {
            let source_ty = value.ty;
            let values = source_expr(value, state, budget)?;
            then_source(values, |state, value| {
                let value = scalar(value)?;
                let mut steps = Vec::new();
                for (path, value) in integer::value_paths(&state.path, &value, source_ty)? {
                    steps.extend(source_fit(
                        SourceState {
                            path,
                            ..state.clone()
                        },
                        value,
                        expression.ty,
                        *checked,
                    )?);
                }
                Ok(steps)
            })
        }
        ExprKind::Reinterpret(value) => source_expr(value, state, budget),
        ExprKind::WrappingInteger { op, left, right } => {
            let values = source_expr(left, state, budget)?;
            then_source(values, |state, left| {
                let left = scalar(left)?;
                let values = source_expr(right, state, budget)?;
                then_source(values, |state, right| {
                    let right = scalar(right)?;
                    let value = match op {
                        Binary::Add => left.clone().add(right)?,
                        Binary::Subtract => left.clone().sub(right)?,
                        _ => return Err("unsupported native wrapping arithmetic".into()),
                    };
                    source_wrap(state, value, expression.ty)
                })
            })
        }
        ExprKind::Binary {
            op,
            left,
            right,
            checked,
        } => {
            let operand_ty = left.ty;
            let values = source_expr(left, state, budget)?;
            then_source(values, |state, left| {
                let left = scalar(left)?;
                if matches!(op, Binary::And | Binary::Or) {
                    return source_boolean(*op, &left, right, state, budget);
                }
                let values = source_expr(right, state, budget)?;
                then_source(values, |state, right| {
                    let right = scalar(right)?;
                    if matches!(operand_ty, Ty::Signed(_)) {
                        return signed_binary(
                            state,
                            &left,
                            &right,
                            operand_ty,
                            *op,
                            (*checked, quotient_id),
                        );
                    }
                    match op {
                        Binary::Add => {
                            source_fit(state, left.clone().add(right)?, expression.ty, *checked)
                        }
                        Binary::Subtract => {
                            source_fit(state, left.clone().sub(right)?, expression.ty, *checked)
                        }
                        Binary::Modulo => {
                            let divisor = power_of_two(&right)
                                .ok_or("source modulo lacks a constant power-of-two divisor")?;
                            let width = divisor.trailing_zeros() as u8;
                            Ok(
                                integer::low_word_paths(&state.path, &left, width, quotient_id)?
                                    .into_iter()
                                    .map(|(path, value)| {
                                        SourceStep::value(
                                            SourceState {
                                                path,
                                                ..state.clone()
                                            },
                                            Some(value),
                                        )
                                    })
                                    .collect(),
                            )
                        }
                        _ => {
                            let relation = match op {
                                Binary::Equal => Relation::Eq,
                                Binary::NotEqual => Relation::Ne,
                                Binary::Less => Relation::Lt,
                                Binary::LessEqual => Relation::Le,
                                Binary::Greater => Relation::Gt,
                                Binary::GreaterEqual => Relation::Ge,
                                _ => return Err("unsupported source binary operation".into()),
                            };
                            let difference = left.clone().sub(right)?;
                            let mut steps = Vec::new();
                            for truth in [false, true] {
                                let relation = if truth { relation } else { relation.negate() };
                                for path in restrict(&state.path, &difference, relation)? {
                                    let state = SourceState {
                                        path,
                                        ..state.clone()
                                    };
                                    steps.push(SourceStep::value(
                                        state,
                                        Some(Linear::constant(i128::from(truth))),
                                    ));
                                }
                            }
                            Ok(steps)
                        }
                    }
                })
            })
        }
        ExprKind::If {
            condition,
            then_body,
            else_body,
        } => {
            let conditions = source_expr(condition, state, budget)?;
            then_source(conditions, |state, value| {
                let condition = scalar(value)?;
                let mut steps = Vec::new();
                for (relation, block) in [
                    (Relation::Ne, Some(then_body)),
                    (Relation::Eq, else_body.as_ref()),
                ] {
                    for path in restrict(&state.path, &condition, relation)? {
                        let state = SourceState {
                            path,
                            ..state.clone()
                        };
                        match block {
                            Some(block) => steps.extend(source_block(block, state, budget)?),
                            None => steps.push(SourceStep::value(state, None)),
                        }
                        limit(&steps)?;
                    }
                }
                Ok(steps)
            })
        }
        ExprKind::Call {
            callee: Callee::Function(id),
            args,
        } => source_call(*id, args, state, budget),
        _ => Err("unsupported source expression in native validation".into()),
    }
}

fn source_call(
    id: usize,
    expressions: &[Expr],
    state: SourceState,
    run: &mut SourceRun<'_>,
) -> Check<Vec<SourceStep>> {
    let callee = run.functions.get(id).ok_or("unknown source call target")?;
    let mut pending = vec![(state, Vec::new())];
    let mut output = Vec::new();
    for expression in expressions {
        let mut next = Vec::new();
        for (state, arguments) in pending {
            for step in source_expr(expression, state, run)? {
                match step.flow {
                    Flow::Value(value) => {
                        let mut arguments = arguments.clone();
                        arguments.push(scalar(value)?);
                        next.push((step.state, arguments));
                    }
                    Flow::Return(_) | Flow::Trap => output.push(step),
                }
            }
            limit(&next)?;
            limit(&output)?;
        }
        pending = next;
    }
    for (mut state, arguments) in pending {
        check_requirements(&state.path, callee, &arguments)?;
        let prefix = state.path.clone();
        let value = call_result(
            &mut state.path,
            run.input_words,
            state.calls.len(),
            callee.result,
        )?;
        state.calls.push(CallEvent {
            function: id,
            arguments,
            prefix,
        });
        output.push(SourceStep::value(state, value));
        limit(&output)?;
    }
    Ok(output)
}

fn requirement_parameters(
    path: &Path,
    function: &Function,
    arguments: &[Linear],
) -> Check<Vec<(Path, Vec<Linear>)>> {
    let mut states = vec![(path.clone(), Vec::new())];
    for (&ty, argument) in function.locals.iter().zip(arguments) {
        let mut pending = Vec::new();
        for (path, values) in states {
            for (path, argument) in integer::value_paths(&path, argument, ty)? {
                let mut values = values.clone();
                values.push(argument);
                pending.push((path, values));
                limit(&pending)?;
            }
        }
        states = pending;
    }
    Ok(states)
}

fn assume_requirements(path: &Path, function: &Function, arguments: &[Linear]) -> Check<Vec<Path>> {
    if function.proof.requires.is_empty() {
        return Ok(vec![path.clone()]);
    }
    let mut paths = Vec::new();
    for (path, arguments) in requirement_parameters(path, function, arguments)? {
        paths.extend(contract::assume_requirements(
            path,
            &function.proof.requires,
            &arguments,
        )?);
        limit(&paths)?;
    }
    Ok(paths)
}

fn check_requirements(path: &Path, function: &Function, arguments: &[Linear]) -> Check<()> {
    if !function.proof.requires.is_empty() {
        for (path, arguments) in requirement_parameters(path, function, arguments)? {
            contract::check_requirements(&path, &function.proof.requires, &arguments)?;
        }
    }
    Ok(())
}

fn signed_binary(
    state: SourceState,
    left: &Linear,
    right: &Linear,
    ty: Ty,
    op: Binary,
    (checked, quotient_id): (bool, usize),
) -> Check<Vec<SourceStep>> {
    let mut steps = Vec::new();
    for (path, left) in integer::value_paths(&state.path, left, ty)? {
        for (path, right) in integer::value_paths(&path, right, ty)? {
            let next = SourceState {
                path,
                ..state.clone()
            };
            if op == Binary::Add {
                steps.extend(source_fit(next, left.clone().add(right)?, ty, checked)?);
                continue;
            }
            if matches!(op, Binary::Divide | Binary::Modulo) {
                if !right.terms.is_empty() {
                    return Err("signed native division requires a constant divisor".into());
                }
                if right.constant == 0 {
                    steps.push(SourceStep {
                        state: next,
                        flow: Flow::Trap,
                    });
                    continue;
                }
                for (path, quotient, residue) in
                    integer::quotient_paths(&next.path, &left, right.constant, quotient_id, true)?
                {
                    let value = if op == Binary::Divide {
                        quotient
                    } else {
                        residue
                    };
                    steps.extend(source_fit(
                        SourceState {
                            path,
                            ..next.clone()
                        },
                        value,
                        ty,
                        checked,
                    )?);
                }
                continue;
            }
            let difference = left.clone().sub(right)?;
            if op == Binary::Subtract {
                steps.extend(source_fit(next, difference, ty, checked)?);
                continue;
            }
            let relation = match op {
                Binary::Equal => Relation::Eq,
                Binary::NotEqual => Relation::Ne,
                Binary::Less => Relation::Lt,
                Binary::LessEqual => Relation::Le,
                Binary::Greater => Relation::Gt,
                Binary::GreaterEqual => Relation::Ge,
                _ => return Err("unsupported signed native binary operation".into()),
            };
            for truth in [false, true] {
                let relation = if truth { relation } else { relation.negate() };
                for path in restrict(&next.path, &difference, relation)? {
                    steps.push(SourceStep::value(
                        SourceState {
                            path,
                            ..next.clone()
                        },
                        Some(Linear::constant(i128::from(truth))),
                    ));
                }
            }
        }
    }
    limit(&steps)?;
    Ok(steps)
}

fn source_wrap(state: SourceState, value: Linear, ty: Ty) -> Check<Vec<SourceStep>> {
    let width = scalar_bits(ty).ok_or("wrapping arithmetic requires an integer width")?;
    Ok(wrapping_paths(&state.path, &value, width)?
        .into_iter()
        .map(|(path, residue)| {
            SourceStep::value(
                SourceState {
                    path,
                    ..state.clone()
                },
                Some(residue),
            )
        })
        .collect())
}

fn wrapping_paths(path: &Path, value: &Linear, width: u8) -> Check<Vec<(Path, Linear)>> {
    let modulus = modulus(width);
    let mut paths = Vec::new();
    // The sum/difference of two canonical raw input words can wrap at most once.
    for adjustment in [modulus, 0, -modulus] {
        let residue = value.clone().add(Linear::constant(adjustment))?;
        let ceiling = Linear::constant(modulus - 1).sub(residue.clone())?;
        if let Some(path) = constrain(path.clone(), residue.clone())?
            && let Some(path) = constrain(path, ceiling)?
        {
            paths.push((path, residue));
        }
    }
    Ok(paths)
}

fn source_boolean(
    op: Binary,
    left: &Linear,
    right: &Expr,
    state: SourceState,
    budget: &mut SourceRun<'_>,
) -> Check<Vec<SourceStep>> {
    let mut steps = Vec::new();
    for truth in [false, true] {
        let relation = if truth { Relation::Ne } else { Relation::Eq };
        for path in restrict(&state.path, left, relation)? {
            let state = SourceState {
                path,
                ..state.clone()
            };
            if truth == (op == Binary::And) {
                steps.extend(source_expr(right, state, budget)?);
            } else {
                steps.push(SourceStep::value(
                    state,
                    Some(Linear::constant(i128::from(truth))),
                ));
            }
            limit(&steps)?;
        }
    }
    Ok(steps)
}

fn source_fit(state: SourceState, value: Linear, ty: Ty, checked: bool) -> Check<Vec<SourceStep>> {
    let width = scalar_bits(ty).ok_or("source arithmetic requires a scalar width")?;
    let (min, max) = if matches!(ty, Ty::Signed(_)) {
        (-modulus(width - 1), modulus(width - 1) - 1)
    } else {
        (0, modulus(width) - 1)
    };
    let floor = value.clone().sub(Linear::constant(min))?;
    let ceiling = Linear::constant(max).sub(value.clone())?;
    let mut steps = Vec::new();
    if let Some(path) = constrain(state.path.clone(), floor.clone())?
        && let Some(path) = constrain(path, ceiling.clone())?
    {
        for (path, value) in integer::encode_paths(&path, &value, ty)? {
            steps.push(SourceStep::value(
                SourceState {
                    path,
                    ..state.clone()
                },
                Some(value),
            ));
        }
    }
    for bound in [&floor, &ceiling] {
        for path in restrict(&state.path, bound, Relation::Lt)? {
            if !checked {
                return Err("unchecked typed-core arithmetic exceeds its declared width".into());
            }
            steps.push(SourceStep {
                state: SourceState {
                    path,
                    ..state.clone()
                },
                flow: Flow::Trap,
            });
        }
    }
    Ok(steps)
}

#[derive(Clone, Copy)]
enum BranchTest {
    Always,
    Flags(u8),
    Zero {
        register: u8,
        width: u8,
        nonzero: bool,
    },
}

#[derive(Clone, Copy)]
enum Operand {
    Immediate(i128),
    Register(u8),
}

#[derive(Clone, Copy)]
enum Instruction {
    StackPair {
        first: u8,
        second: u8,
        load: bool,
    },
    Call(usize),
    Return,
    Trap,
    Move {
        dst: u8,
        src: u8,
        width: u8,
    },
    Wide {
        dst: u8,
        value: i128,
        shift: u8,
        keep: bool,
        width: u8,
    },
    Arithmetic {
        dst: u8,
        left: u8,
        right: Operand,
        width: u8,
        sub: bool,
        flags: bool,
    },
    Shift {
        dst: u8,
        src: u8,
        shift: u8,
        width: u8,
    },
    ShiftAdd {
        dst: u8,
        left: u8,
        right: u8,
        shift: u8,
    },
    ShiftLeft {
        dst: u8,
        src: u8,
        shift: u8,
        width: u8,
    },
    AndLow(LowMask),
    SignExtend {
        dst: u8,
        src: u8,
        width: u8,
    },
    SignedDivide {
        dst: u8,
        left: u8,
        right: u8,
    },
    MultiplySubtract {
        dst: u8,
        left: u8,
        right: u8,
        addend: u8,
    },
    Select {
        dst: u8,
        yes: u8,
        no: u8,
        width: u8,
        condition: u8,
    },
    Stack {
        register: u8,
        base: u8,
        offset: i64,
        load: bool,
    },
    StackOperand {
        register: u8,
        load: bool,
    },
    Set {
        dst: u8,
        condition: u8,
    },
    Branch {
        target: usize,
        test: BranchTest,
    },
}

#[derive(Clone, Copy)]
enum BranchMode {
    ForwardOnly,
    AllowBackEdges,
}

fn decode_linked(
    word: u32,
    pc: usize,
    length: usize,
    shared_trap: Option<usize>,
) -> Check<Instruction> {
    decode_linked_branching(word, pc, length, shared_trap, BranchMode::ForwardOnly)
}

fn decode_linked_branching(
    word: u32,
    pc: usize,
    length: usize,
    shared_trap: Option<usize>,
    branches: BranchMode,
) -> Check<Instruction> {
    if shared_trap.is_some()
        && let Some(mask) = decode_low_mask(word)
    {
        return Ok(Instruction::AndLow(mask));
    }
    if word & 0xfc00_0000 == 0x1400_0000 && shared_trap.is_some() {
        let displacement = ((word << 6) as i32 >> 6) as isize;
        if pc.checked_add_signed(displacement) == shared_trap {
            return Ok(Instruction::Trap);
        }
    }
    decode(word, pc, length, branches)
}

fn decode(word: u32, pc: usize, length: usize, branches: BranchMode) -> Check<Instruction> {
    let dst = (word & 31) as u8;
    let left = ((word >> 5) & 31) as u8;
    let right = ((word >> 16) & 31) as u8;
    let rotation = ((word >> 16) & 63) as u8;
    let width = if word >> 31 == 1 { 64 } else { 32 };
    let bit = |position: u32| word & (1_u32 << position) != 0_u32;
    let condition = |value| match value {
        0..=3 | 6..=13 => Ok(value),
        _ => Err("unsupported native flag condition".to_owned()),
    };
    let target = |shift, bits| -> Check<usize> {
        let displacement = (((word << (32 - shift - bits)) as i32) >> (32 - bits)) as isize;
        let index = pc
            .checked_add_signed(displacement)
            .ok_or("native branch target is out of range")?;
        if index >= length {
            return Err("native branch target is outside the validated function".into());
        }
        if index <= pc && matches!(branches, BranchMode::ForwardOnly) {
            return Err("native branch must go forward within the validated function".into());
        }
        Ok(index)
    };

    let instruction = match word {
        _ if matches!(word & 0xffff_83e0, 0xa9bf_03e0 | 0xa8c1_03e0) => {
            let second = ((word >> 10) & 31) as u8;
            let frame_header = dst == 29 && second == 30;
            let callee_saved = (19..=28).contains(&dst) && (19..=28).contains(&second);
            if !(frame_header || callee_saved && dst != second) {
                return Err("invalid callee-saved register pair".into());
            }
            Instruction::StackPair {
                first: dst,
                second,
                load: bit(22),
            }
        }
        0xd65f_03c0 => Instruction::Return,
        0xd420_0000 => Instruction::Trap,
        _ if word & 0x7fe0_ffe0 == 0x2a00_03e0 => Instruction::Move {
            dst,
            src: right,
            width,
        },
        _ if matches!(word & 0x7f80_0000, 0x5280_0000 | 0x7280_0000) => {
            let shift = (((word >> 21) & 3) * 16) as u8;
            if shift >= width {
                return Err("wide move shift exceeds register width".into());
            }
            Instruction::Wide {
                dst,
                value: i128::from((word >> 5) & 0xffff),
                shift,
                keep: bit(29),
                width,
            }
        }
        _ if word & 0x1f80_0000 == 0x1100_0000 => {
            let immediate = i128::from((word >> 10) & 0xfff) << if bit(22) { 12 } else { 0 };
            Instruction::Arithmetic {
                dst,
                left,
                right: Operand::Immediate(immediate),
                width,
                sub: bit(30),
                flags: bit(29),
            }
        }
        _ if word & 0xffe0_0000 == 0x8b00_0000 && word & 0xfc00 != 0 => Instruction::ShiftAdd {
            dst,
            left,
            right,
            shift: ((word >> 10) & 63) as u8,
        },
        _ if word & 0x1fe0_fc00 == 0x0b00_0000 => Instruction::Arithmetic {
            dst,
            left,
            right: Operand::Register(right),
            width,
            sub: bit(30),
            flags: bit(29),
        },
        _ if word & 0xffff_0000 == 0x9340_0000 => {
            let width = ((word >> 10) & 63) as u8 + 1;
            Instruction::SignExtend {
                dst,
                src: left,
                width,
            }
        }
        _ if word & 0xffe0_fc00 == 0x9ac0_0c00 => Instruction::SignedDivide { dst, left, right },
        _ if word & 0xffe0_8000 == 0x9b00_8000 => Instruction::MultiplySubtract {
            dst,
            left,
            right,
            addend: ((word >> 10) & 31) as u8,
        },
        _ if word & 0x7fe0_0c00 == 0x1a80_0000 => Instruction::Select {
            dst,
            yes: left,
            no: right,
            width,
            condition: condition(((word >> 12) & 15) as u8)?,
        },
        _ if (word & 0xffc0_0000 == 0xd340_0000 || word & 0xffe0_8000 == 0x5300_0000)
            && rotation == ((word >> 10) & 63) as u8 + 1 =>
        {
            Instruction::ShiftLeft {
                dst,
                src: left,
                shift: width - rotation,
                width,
            }
        }
        _ if word & 0xffc0_fc00 == 0xd340_fc00 || word & 0xffe0_fc00 == 0x5300_7c00 => {
            Instruction::Shift {
                dst,
                src: left,
                shift: ((word >> 16) & 63) as u8,
                width,
            }
        }
        _ if matches!(word & 0xffc0_0000, 0xf900_0000 | 0xf940_0000) => Instruction::Stack {
            register: dst,
            base: left,
            offset: i64::from((word >> 10) & 0xfff) * 8,
            load: bit(22),
        },
        _ if matches!(word & 0xffe0_0c00, 0xf800_0000 | 0xf840_0000) => {
            let offset = i64::from((word << 11) as i32 >> 23);
            if left != 29 || offset >= 0 || offset % 8 != 0 {
                return Err(
                    "unscaled native local access requires an aligned negative frame offset".into(),
                );
            }
            Instruction::Stack {
                register: dst,
                base: left,
                offset,
                load: bit(22),
            }
        }
        _ if matches!(word & !31, 0xf81f_0fe0 | 0xf841_07e0) => Instruction::StackOperand {
            register: dst,
            load: bit(22),
        },
        _ if word & 0x7fff_0fe0 == 0x1a9f_07e0 => Instruction::Set {
            dst,
            condition: condition((((word >> 12) & 15) as u8) ^ 1)?,
        },
        _ if word & 0xfc00_0000 == 0x1400_0000 => Instruction::Branch {
            target: target(0, 26)?,
            test: BranchTest::Always,
        },
        _ if word & 0xff00_0010 == 0x5400_0000 => Instruction::Branch {
            target: target(5, 19)?,
            test: BranchTest::Flags(condition((word & 15) as u8)?),
        },
        _ if word & 0x7e00_0000 == 0x3400_0000 => Instruction::Branch {
            target: target(5, 19)?,
            test: BranchTest::Zero {
                register: dst,
                width,
                nonzero: bit(24),
            },
        },
        _ => return Err("unsupported AArch64 instruction".into()),
    };
    Ok(instruction)
}

#[derive(Clone)]
enum Register {
    Uninitialized,
    Scalar(Linear),
    Shifted(Linear, u8),
    Address(i64),
    BorrowedAddress(i64),
    SliceAddress { view: usize, offset: Linear },
    BorrowedPointer { address: i64, permission: usize },
    CallerFrame,
    ReturnAddress,
    CalleeSaved(u8),
}

#[derive(Clone)]
struct Flags {
    result: Linear,
    carry: bool,
    left: Linear,
    right: Linear,
    width: u8,
    subtract: bool,
}

#[derive(Clone)]
struct Machine {
    registers: Vec<Register>,
    sp: i64,
    stack: BTreeMap<i64, Register>,
    flags: Option<Flags>,
    path: Path,
    calls: Vec<CallEvent>,
}

impl Machine {
    fn entry_registers() -> Vec<Register> {
        let mut registers = vec![Register::Uninitialized; 31];
        for register in 19..=28 {
            registers[usize::from(register)] = Register::CalleeSaved(register);
        }
        registers[29] = Register::CallerFrame;
        registers[30] = Register::ReturnAddress;
        registers
    }

    fn restores_entry(&self) -> bool {
        self.sp == 0
            && matches!(self.registers[29], Register::CallerFrame)
            && matches!(self.registers[30], Register::ReturnAddress)
            && (19..=28).all(|register| {
                matches!(self.registers[usize::from(register)], Register::CalleeSaved(saved)
                    if saved == register)
            })
    }

    fn finish_call(&mut self, value: Option<Linear>) {
        self.registers[..18].fill(Register::Uninitialized);
        if let Some(value) = value {
            self.registers[0] = Register::Scalar(value);
        }
        self.registers[30] = Register::Uninitialized;
        self.flags = None;
    }

    fn read(&self, id: u8) -> Check<Register> {
        match id {
            31 => Ok(Register::Scalar(Linear::constant(0))),
            18 => Err("native function uses the reserved X18 register".into()),
            _ => match &self.registers[usize::from(id)] {
                Register::Uninitialized => Err(format!("native read of uninitialized x{id}")),
                value => Ok(value.clone()),
            },
        }
    }

    fn write(&mut self, id: u8, value: Register) -> Check<()> {
        match id {
            31 => {}
            18 => {
                return Err("native function clobbers the reserved X18 register".into());
            }
            _ => self.registers[usize::from(id)] = value,
        }
        Ok(())
    }

    fn set_sp(&mut self, new: i64) -> Check<()> {
        if !(-MAX_FRAME_BYTES..=0).contains(&new) || new % 16 != 0 {
            return Err("native stack pointer is outside the aligned local frame".into());
        }
        self.stack.retain(|address, _| *address >= new);
        self.sp = new;
        Ok(())
    }

    fn stack_address(&self, offset: i64) -> Check<i64> {
        let address = self
            .sp
            .checked_add(offset)
            .ok_or("native stack address overflow")?;
        if address < self.sp || address > -8 || address % 8 != 0 {
            return Err("native stack access lies outside allocated local storage".into());
        }
        Ok(address)
    }

    fn load(&self, offset: i64) -> Check<Register> {
        self.stack
            .get(&self.stack_address(offset)?)
            .cloned()
            .ok_or_else(|| "native stack load reads an uninitialized word".into())
    }

    fn store(&mut self, offset: i64, value: Register) -> Check<()> {
        let address = self.stack_address(offset)?;
        self.stack.insert(address, value);
        Ok(())
    }

    fn scalar(&self, id: u8, width: u8) -> Check<Linear> {
        let value = match self.read(id)? {
            Register::Scalar(value) => value,
            Register::Shifted(value, shift) => {
                let divisor = modulus(shift);
                if value
                    .terms
                    .values()
                    .any(|coefficient| coefficient % divisor != 0)
                {
                    return Err("non-affine native shift used as a value".into());
                }
                Linear {
                    constant: value.constant.div_euclid(divisor),
                    terms: value
                        .terms
                        .into_iter()
                        .map(|(id, c)| (id, c / divisor))
                        .collect(),
                }
            }
            _ => {
                return Err(
                    "native scalar operation reads an address or saved ABI register".into(),
                );
            }
        };
        if width < 64 {
            let max = modulus(width) - 1;
            if value.terms.is_empty() {
                return Ok(Linear::constant(value.constant & max));
            }
            if !implies(&self.path, &Linear::constant(max).sub(value.clone())?)? {
                return Err("native partial-register read requires a non-affine truncation".into());
            }
        }
        Ok(value)
    }
}

fn execute_machine(
    instructions: &[Instruction],
    path: Path,
    parameters: Vec<Linear>,
    result: Ty,
    functions: &[Function],
    signed: bool,
) -> Check<Vec<Execution>> {
    let input_words = parameters.len();
    let mut registers = Machine::entry_registers();
    for (register, value) in registers.iter_mut().zip(parameters) {
        *register = Register::Scalar(value);
    }
    let initial = Machine {
        registers,
        sp: 0,
        stack: BTreeMap::new(),
        flags: None,
        path,
        calls: Vec::new(),
    };
    let mut active = vec![(0, initial)];
    let mut outcomes = Vec::new();
    let mut budget = Budget(MAX_STEPS);
    while let Some((pc, mut state)) = active.pop() {
        budget.step()?;
        let instruction = *instructions
            .get(pc)
            .ok_or("native execution falls through the function")?;
        match instruction {
            Instruction::Return => {
                if !state.restores_entry() {
                    return Err(
                        "native return fails to restore the ABI frame and callee-saved registers"
                            .into(),
                    );
                }
                let value = scalar_bits(result)
                    .map(|_| state.scalar(0, 64))
                    .transpose()?;
                outcomes.push(Execution {
                    path: state.path,
                    calls: state.calls,
                    outcome: Outcome::Return(value),
                });
            }
            Instruction::Trap => outcomes.push(Execution {
                path: state.path,
                calls: state.calls,
                outcome: Outcome::Trap,
            }),
            Instruction::Call(id) => {
                let callee = functions.get(id).ok_or("unknown native call target")?;
                if callee.parameters > 8 || state.sp % 16 != 0 {
                    return Err("native call violates the scalar ABI".into());
                }
                let arguments = (0..callee.parameters)
                    .map(|register| state.scalar(register as u8, 64))
                    .collect::<Check<Vec<_>>>()?;
                check_requirements(&state.path, callee, &arguments)?;
                let prefix = state.path.clone();
                let value = call_result(
                    &mut state.path,
                    input_words,
                    state.calls.len(),
                    callee.result,
                )?;
                state.calls.push(CallEvent {
                    function: id,
                    arguments,
                    prefix,
                });
                state.finish_call(value);
                active.push((pc + 1, state));
            }
            Instruction::Branch { target, test } => {
                for truth in [false, true] {
                    for path in machine_branch(&state, test, truth)? {
                        let next = if truth { target } else { pc + 1 };
                        active.push((
                            next,
                            Machine {
                                path,
                                ..state.clone()
                            },
                        ));
                    }
                }
            }
            Instruction::Arithmetic {
                dst,
                left,
                right,
                width,
                sub,
                flags,
            } => {
                for state in machine_arithmetic(state, dst, left, right, width, sub, flags)? {
                    active.push((pc + 1, state));
                }
            }
            Instruction::AndLow(mask) => {
                let value = state.scalar(mask.src, mask.width)?;
                let paths =
                    integer::low_word_paths(&state.path, &value, mask.bits, 8 + MAX_CALLS + pc)?;
                for (path, residue) in paths {
                    let mut state = Machine {
                        path,
                        ..state.clone()
                    };
                    let scaled = residue.scale(modulus(mask.shift))?;
                    state.write(mask.dst, Register::Scalar(scaled))?;
                    active.push((pc + 1, state));
                }
            }
            Instruction::SignExtend { dst, src, width } if signed => {
                let word = state.scalar(src, 64)?;
                for (path, residue) in
                    integer::low_word_paths(&state.path, &word, width, 8 + MAX_CALLS + pc)?
                {
                    for (path, value) in integer::signed_paths(&path, &residue, width)? {
                        for (path, word) in integer::encode_paths(&path, &value, Ty::Signed(64))? {
                            let mut branch = Machine {
                                path,
                                ..state.clone()
                            };
                            branch.write(dst, Register::Scalar(word))?;
                            active.push((pc + 1, branch));
                        }
                    }
                }
            }
            Instruction::SignedDivide { dst, left, right } if signed => {
                let dividend = state.scalar(left, 64)?;
                let divisor = state.scalar(right, 64)?;
                if !divisor.terms.is_empty() {
                    return Err("native signed division requires a constant divisor".into());
                }
                let divisor = i128::from(divisor.constant as i64);
                if divisor == 0 {
                    state.write(dst, Register::Scalar(Linear::constant(0)))?;
                    active.push((pc + 1, state));
                    continue;
                }
                for (path, dividend) in integer::signed_paths(&state.path, &dividend, 64)? {
                    for (path, quotient, _) in integer::quotient_paths(
                        &path,
                        &dividend,
                        divisor,
                        8 + MAX_CALLS + pc,
                        false,
                    )? {
                        // The low word of INT64_MIN / -1 is also SDIV's architectural result.
                        for (path, value) in
                            integer::encode_paths(&path, &quotient, Ty::Signed(64))?
                        {
                            let mut branch = Machine {
                                path,
                                ..state.clone()
                            };
                            branch.write(dst, Register::Scalar(value))?;
                            active.push((pc + 1, branch));
                        }
                    }
                }
            }
            Instruction::MultiplySubtract {
                dst,
                left,
                right,
                addend,
            } if signed => {
                let left = state.scalar(left, 64)?;
                let right = state.scalar(right, 64)?;
                let addend = state.scalar(addend, 64)?;
                let (constant, other) = if right.terms.is_empty() {
                    (right.constant, left)
                } else if left.terms.is_empty() {
                    (left.constant, right)
                } else {
                    return Err("native multiply-subtract requires a constant factor".into());
                };
                // Signed and unsigned multiplication agree on the low word.
                let constant = i128::from(constant as i64);
                let product_difference = addend.sub(other.scale(constant)?)?;
                for (path, value) in integer::low_word_paths(
                    &state.path,
                    &product_difference,
                    64,
                    8 + MAX_CALLS + pc,
                )? {
                    let mut branch = Machine {
                        path,
                        ..state.clone()
                    };
                    branch.write(dst, Register::Scalar(value))?;
                    active.push((pc + 1, branch));
                }
            }
            Instruction::Select {
                dst,
                yes,
                no,
                width,
                condition,
            } => {
                active.extend(
                    machine_select(&state, dst, yes, no, width, condition)?
                        .into_iter()
                        .map(|branch| (pc + 1, branch)),
                );
            }
            Instruction::Set { dst, condition } => {
                for truth in [false, true] {
                    for path in flag_condition(&state, condition, truth)? {
                        let mut state = Machine {
                            path,
                            ..state.clone()
                        };
                        state.write(dst, Register::Scalar(Linear::constant(i128::from(truth))))?;
                        active.push((pc + 1, state));
                    }
                }
            }
            _ => {
                machine_data(instruction, &mut state)?;
                active.push((pc + 1, state));
            }
        }
        if active.len() + outcomes.len() > MAX_PATHS {
            return Err("native validation path budget exhausted".into());
        }
    }
    Ok(outcomes)
}

fn machine_data(instruction: Instruction, state: &mut Machine) -> Check<()> {
    match instruction {
        Instruction::StackPair {
            first,
            second,
            load,
        } => {
            if load {
                state.write(first, state.load(0)?)?;
                state.write(second, state.load(8)?)?;
                state.set_sp(state.sp + 16)
            } else {
                state.set_sp(state.sp - 16)?;
                state.store(0, state.read(first)?)?;
                state.store(8, state.read(second)?)
            }
        }
        Instruction::Stack {
            register,
            base,
            offset,
            load,
        } => {
            let offset = if base == 31 {
                offset
            } else {
                let Register::Address(address) = state.read(base)? else {
                    return Err("native stack access uses a scalar base register".into());
                };
                address
                    .checked_sub(state.sp)
                    .and_then(|relative| relative.checked_add(offset))
                    .ok_or("native stack address overflow")?
            };
            if load {
                state.write(register, state.load(offset)?)
            } else {
                state.store(offset, state.read(register)?)
            }
        }
        Instruction::StackOperand { register, load } => {
            if load {
                state.write(register, state.load(0)?)?;
                state.set_sp(state.sp + 16)
            } else {
                state.set_sp(state.sp - 16)?;
                state.store(0, state.read(register)?)
            }
        }
        Instruction::Move { dst, src, width } => {
            let value = if width == 64 {
                state.read(src)?
            } else {
                Register::Scalar(state.scalar(src, width)?)
            };
            state.write(dst, value)
        }
        Instruction::Wide {
            dst,
            value,
            shift,
            keep,
            width,
        } => {
            let chunk = value << shift;
            let value = if keep {
                let previous = state.scalar(dst, width)?;
                if !previous.terms.is_empty() {
                    return Err("wide move updates a nonconstant native register".into());
                }
                (previous.constant & !(0xffff_i128 << shift)) | chunk
            } else {
                chunk
            };
            state.write(dst, Register::Scalar(Linear::constant(value)))
        }
        Instruction::ShiftAdd {
            dst,
            left,
            right,
            shift,
        } => {
            let left = state.scalar(left, 64)?;
            let right = state.scalar(right, 64)?;
            let result = if left.terms.is_empty() && right.terms.is_empty() {
                let word = (left.constant as u64).wrapping_add((right.constant as u64) << shift);
                Linear::constant(i128::from(word))
            } else {
                let result = left.add(right.scale(modulus(shift))?)?;
                if !implies(&state.path, &result)?
                    || !implies(
                        &state.path,
                        &Linear::constant(modulus(64) - 1).sub(result.clone())?,
                    )?
                {
                    return Err(
                        "native shifted addition requires an established nonwrapping range".into(),
                    );
                }
                result
            };
            state.write(dst, Register::Scalar(result))
        }
        Instruction::ShiftLeft {
            dst,
            src,
            shift,
            width,
        } => {
            let input = state.scalar(src, width)?;
            let maximum = modulus(width) - 1;
            let result = if input.terms.is_empty() {
                let value =
                    u64::try_from(input.constant).map_err(|_| "invalid shift input word")?;
                Linear::constant(i128::from(value << shift) & maximum)
            } else {
                let result = input.scale(modulus(shift))?;
                if !implies(&state.path, &result)?
                    || !implies(&state.path, &Linear::constant(maximum).sub(result.clone())?)?
                {
                    return Err(
                        "native left shift requires an established nonwrapping range".into(),
                    );
                }
                result
            };
            state.write(dst, Register::Scalar(result))
        }
        Instruction::Shift {
            dst,
            src,
            shift,
            width,
        } => {
            let value = state.scalar(src, width)?;
            state.write(dst, Register::Shifted(value, shift))
        }
        _ => Err("invalid native data instruction".into()),
    }
}

fn machine_arithmetic(
    mut state: Machine,
    dst: u8,
    left: u8,
    right: Operand,
    width: u8,
    sub: bool,
    flags: bool,
) -> Check<Vec<Machine>> {
    let immediate = matches!(right, Operand::Immediate(_));
    let source = if left == 31 && immediate {
        Register::Address(state.sp)
    } else {
        state.read(left)?
    };
    if let Register::Address(address) = source {
        if width != 64 || flags {
            return Err("unsupported native stack-address arithmetic".into());
        }
        let operand = match right {
            Operand::Immediate(value) => value,
            Operand::Register(register) => {
                let value = state.scalar(register, 64)?;
                if !value.terms.is_empty() {
                    return Err("native stack offset is not a constant".into());
                }
                value.constant
            }
        };
        let delta = i64::try_from(if sub { -operand } else { operand })
            .map_err(|_| "native stack offset is out of range")?;
        let address = address
            .checked_add(delta)
            .ok_or("native stack-address overflow")?;
        if dst == 31 && immediate {
            state.set_sp(address)?;
        } else {
            state.write(dst, Register::Address(address))?;
        }
        return Ok(vec![state]);
    }
    if immediate && dst == 31 && !flags {
        return Err("native stack pointer is assigned a scalar".into());
    }
    let left = state.scalar(left, width)?;
    let right = match right {
        Operand::Immediate(value) => Linear::constant(value),
        Operand::Register(register) => state.scalar(register, width)?,
    };
    let modulus = modulus(width);
    let result = if sub {
        left.clone().sub(right.clone())?
    } else {
        left.clone().add(right.clone())?
    };
    let wrap_test = if sub {
        result.clone()
    } else {
        Linear::constant(modulus - 1).sub(result.clone())?
    };
    let mut paths = Vec::new();
    for wrapped in [false, true] {
        let relation = if wrapped { Relation::Lt } else { Relation::Ge };
        for path in restrict(&state.path, &wrap_test, relation)? {
            let value = if wrapped {
                result
                    .clone()
                    .add(Linear::constant(if sub { modulus } else { -modulus }))?
            } else {
                result.clone()
            };
            let mut state = Machine {
                path,
                ..state.clone()
            };
            if flags {
                state.flags = Some(Flags {
                    result: value.clone(),
                    carry: sub != wrapped,
                    left: left.clone(),
                    right: right.clone(),
                    width,
                    subtract: sub,
                });
            }
            state.write(dst, Register::Scalar(value))?;
            paths.push(state);
        }
    }
    Ok(paths)
}

fn machine_select(
    state: &Machine,
    dst: u8,
    yes: u8,
    no: u8,
    width: u8,
    condition: u8,
) -> Check<Vec<Machine>> {
    let mut outcomes = Vec::new();
    for (source, truth) in [(yes, true), (no, false)] {
        for path in flag_condition(state, condition, truth)? {
            let mut branch = Machine {
                path,
                ..state.clone()
            };
            let value = branch.scalar(source, width)?;
            branch.write(dst, Register::Scalar(value))?;
            outcomes.push(branch);
        }
    }
    Ok(outcomes)
}

fn flag_condition(state: &Machine, condition: u8, truth: bool) -> Check<Vec<Path>> {
    let flags = state
        .flags
        .as_ref()
        .ok_or("native condition reads unset flags")?;
    if matches!(condition, 6 | 7 | 10..=13) {
        return signed_condition(&state.path, flags, condition, truth);
    }
    let constant = match condition {
        2 => Some(flags.carry),
        3 => Some(!flags.carry),
        8 if !flags.carry => Some(false),
        9 if !flags.carry => Some(true),
        _ => None,
    };
    if let Some(constant) = constant {
        return Ok((constant == truth)
            .then(|| state.path.clone())
            .into_iter()
            .collect());
    }
    let relation = match condition {
        0 | 9 => Relation::Eq,
        1 | 8 => Relation::Ne,
        _ => return Err("unsupported native flag condition".into()),
    };
    restrict(
        &state.path,
        &flags.result,
        if truth { relation } else { relation.negate() },
    )
}

fn signed_condition(path: &Path, flags: &Flags, condition: u8, truth: bool) -> Check<Vec<Path>> {
    let mut paths = Vec::new();
    for (path, left) in integer::signed_paths(path, &flags.left, flags.width)? {
        for (path, right) in integer::signed_paths(&path, &flags.right, flags.width)? {
            let result = if flags.subtract {
                left.clone().sub(right)?
            } else {
                left.clone().add(right)?
            };
            if matches!(condition, 6 | 7) {
                let boundary = modulus(flags.width - 1);
                let low = result.clone().add(Linear::constant(boundary))?;
                let high = Linear::constant(boundary - 1).sub(result)?;
                if truth == (condition == 6) {
                    paths.extend(restrict(&path, &low, Relation::Lt)?);
                    paths.extend(restrict(&path, &high, Relation::Lt)?);
                } else {
                    for path in restrict(&path, &low, Relation::Ge)? {
                        paths.extend(restrict(&path, &high, Relation::Ge)?);
                    }
                }
            } else {
                let relation = match condition {
                    10 => Relation::Ge,
                    11 => Relation::Lt,
                    12 => Relation::Gt,
                    13 => Relation::Le,
                    _ => unreachable!(),
                };
                // GE/LT compare N against V. GT/LE additionally inspect Z,
                // which observes the wrapped result. Only comparisons emitted
                // as subtraction can use those combined tests here.
                if !flags.subtract && matches!(condition, 12 | 13) {
                    return Err("signed greater/less-or-equal requires native subtraction".into());
                }
                paths.extend(restrict(
                    &path,
                    &result,
                    if truth { relation } else { relation.negate() },
                )?);
            }
        }
    }
    Ok(paths)
}

fn machine_branch(state: &Machine, test: BranchTest, truth: bool) -> Check<Vec<Path>> {
    match test {
        BranchTest::Always => Ok(truth.then(|| state.path.clone()).into_iter().collect()),
        BranchTest::Flags(condition) => flag_condition(state, condition, truth),
        BranchTest::Zero {
            register,
            width,
            nonzero,
        } => {
            let nonzero = truth == nonzero;
            let (value, relation) = match state.read(register)? {
                Register::Shifted(value, shift) if width == 64 => (
                    value.sub(Linear::constant(modulus(shift)))?,
                    if nonzero { Relation::Ge } else { Relation::Lt },
                ),
                _ => (
                    state.scalar(register, width)?,
                    if nonzero { Relation::Ne } else { Relation::Eq },
                ),
            };
            restrict(&state.path, &value, relation)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{asm, core_codegen, ir::Program};

    fn block(tail: Expr) -> Block {
        Block {
            statements: vec![],
            tail: Some(Box::new(tail)),
        }
    }

    fn function(name: &str, locals: Vec<Ty>, result: Ty, body: Block) -> Function {
        Function {
            name: name.into(),
            representation_scope: None,
            provider_specialization: None,
            parameters: locals.len(),
            locals,
            mutable_locals: vec![],
            host_io: false,
            reads: vec![],
            has_proof: false,
            proof: Default::default(),
            calls: vec![],
            result,
            borrowed_result: None,
            body,
        }
    }

    fn binary(ty: Ty, op: Binary, left: Expr, right: Expr, checked: bool) -> Expr {
        Expr::new(
            ty,
            ExprKind::Binary {
                op,
                left: Box::new(left),
                right: Box::new(right),
                checked,
            },
        )
    }

    fn guarded() -> Function {
        let ty = Ty::Unsigned(16);
        let result = Ty::Unsigned(8);
        let local = |id| Expr::new(ty, ExprKind::Local(id));
        let arith = |op| binary(ty, op, local(0), local(1), true);
        let narrow = |value| {
            Expr::new(
                result,
                ExprKind::Cast {
                    value: Box::new(value),
                    checked: true,
                },
            )
        };
        let condition = binary(Ty::Bool, Binary::Less, local(0), local(1), false);
        function(
            "guarded",
            vec![ty, ty],
            result,
            block(Expr::new(
                result,
                ExprKind::If {
                    condition: Box::new(condition),
                    then_body: block(narrow(arith(Binary::Add))),
                    else_body: Some(block(narrow(arith(Binary::Subtract)))),
                },
            )),
        )
    }

    fn compile_helper(helper: Function) -> (Function, Vec<u8>) {
        let main = function(
            "main",
            vec![],
            Ty::Unit,
            block(Expr::new(Ty::Unit, ExprKind::Unit)),
        );
        let mut program = Program {
            functions: vec![helper, main],
            entry: Some(1),
            opaque_types: BTreeMap::new(),
            resource_types: Default::default(),
            owned_aggregates: BTreeMap::new(),
            scalar_value_aggregates: Default::default(),
            flat_scalar_records: Default::default(),
            flat_scalar_variants: Default::default(),
            direct_record_fields: Default::default(),
            payload_free_enums: Default::default(),
            checked_integers: BTreeMap::new(),
            buffer_models: Vec::new(),
            proof_lemmas: Vec::new(),
            task_results: Default::default(),
            cancellation_token: None,
            mutex_states: Default::default(),
            mutex_error: None,
            mutex_update: None,
        };
        let assembly = core_codegen::generate(&program).unwrap();
        let encoded = asm::assemble(&assembly).unwrap();
        let bytes = encoded.text[..encoded.entry_offset as usize].to_vec();
        (program.functions.remove(0), bytes)
    }

    #[test]
    fn confines_scoped_backward_branches_to_the_function() {
        for word in [0x17ff_ffff, 0x54ff_ffe0, 0xb5ff_ffe7] {
            assert!(decode_linked(word, 1, 2, None).is_err());
            assert!(matches!(
                decode_linked_branching(word, 1, 2, None, BranchMode::AllowBackEdges),
                Ok(Instruction::Branch { target: 0, .. })
            ));
            assert!(decode_linked_branching(word, 0, 2, None, BranchMode::AllowBackEdges).is_err());
        }
        assert!(
            decode_linked_branching(0x1400_0001, 1, 2, None, BranchMode::AllowBackEdges).is_err()
        );
    }

    #[test]
    fn validates_actual_parametric_branches_casts_and_traps() {
        let (function, encoded) = compile_helper(guarded());
        assert!(admits(&function));
        validate(&function, &encoded).unwrap();
    }

    #[test]
    fn validates_signed_comparisons_and_rejects_unsigned_substitution() {
        let ty = Ty::Signed(8);
        let left = Expr::new(ty, ExprKind::Local(0));
        let right = Expr::new(ty, ExprKind::Local(1));
        let body = block(binary(Ty::Bool, Binary::Less, left, right, false));
        let (function, mut encoded) =
            compile_helper(function("ordered", vec![ty, ty], Ty::Bool, body));
        validate(&function, &encoded).unwrap();
        let offset = encoded
            .as_chunks::<4>()
            .0
            .iter()
            .position(|word| u32::from_le_bytes(*word) & 0x7fff_ffff == 0x1a9f_a7e0)
            .unwrap()
            * 4;
        encoded[offset + 1] = 0x27; // CSET W0, LO in place of CSET W0, LT.
        assert!(
            validate(&function, &encoded)
                .unwrap_err()
                .contains("differs from the typed core")
        );
    }

    #[test]
    fn validates_signed_narrowing_and_full_word_overflow() {
        let ty = Ty::Signed(16);
        let result = Ty::Signed(8);
        let body = block(Expr::new(
            result,
            ExprKind::Cast {
                value: Box::new(Expr::new(ty, ExprKind::Local(0))),
                checked: true,
            },
        ));
        let (narrow, encoded) = compile_helper(function("narrow", vec![ty], result, body));
        validate(&narrow, &encoded).unwrap();
        let ty = Ty::Signed(64);
        let left = Expr::new(ty, ExprKind::Local(0));
        let right = Expr::new(ty, ExprKind::Local(1));
        let body = block(binary(ty, Binary::Add, left, right, true));
        let (sum, mut encoded) = compile_helper(function("sum", vec![ty, ty], ty, body));
        validate(&sum, &encoded).unwrap();
        let offset = encoded
            .as_chunks::<4>()
            .0
            .iter()
            .position(|word| u32::from_le_bytes(*word) & 0xff00_001f == 0x5400_0007)
            .unwrap()
            * 4;
        encoded[offset] ^= 1; // B.VS in place of B.VC.
        assert!(
            validate(&sum, &encoded)
                .unwrap_err()
                .contains("differs from the typed core")
        );
    }

    #[test]
    fn validates_signed_wrapping_add() {
        let ty = Ty::Signed(8);
        let body = block(Expr::new(
            ty,
            ExprKind::WrappingInteger {
                op: Binary::Add,
                left: Box::new(Expr::new(ty, ExprKind::Local(0))),
                right: Box::new(Expr::new(ty, ExprKind::Local(1))),
            },
        ));
        let (function, encoded) = compile_helper(function("wrap", vec![ty, ty], ty, body));
        validate(&function, &encoded).unwrap();
    }

    #[test]
    fn validates_euclidean_quotient_and_residue_for_negative_operands() {
        let ty = Ty::Signed(8);
        for divisor in [-3_i8, 3] {
            for op in [Binary::Divide, Binary::Modulo] {
                let body = block(binary(
                    ty,
                    op,
                    Expr::new(ty, ExprKind::Local(0)),
                    Expr::new(ty, ExprKind::Number(u64::from(divisor as u8))),
                    true,
                ));
                let (function, encoded) = compile_helper(function("division", vec![ty], ty, body));
                validate(&function, &encoded)
                    .unwrap_or_else(|error| panic!("{divisor} {op:?}: {error}"));
            }
        }
    }

    #[test]
    fn rejects_an_operand_byte_mutation_in_actual_generated_code() {
        let (function, mut encoded) = compile_helper(guarded());
        let old = 0xeb00_0120_u32.to_le_bytes(); // SUBS x0, x9, x0
        let offset = encoded
            .as_chunks::<4>()
            .0
            .iter()
            .position(|word| word == &old)
            .unwrap()
            * 4;
        // SUBS x0, x9, x9 remains a well-formed instruction.
        encoded[offset + 2] = 9;
        let error = validate(&function, &encoded).unwrap_err();
        assert!(error.contains("differs from the typed core"), "{error}");
    }

    #[test]
    fn validates_full_word_carry_and_rejects_swapped_carry_branch() {
        let ty = Ty::Unsigned(64);
        let body = block(binary(
            ty,
            Binary::Add,
            Expr::new(ty, ExprKind::Local(0)),
            Expr::new(ty, ExprKind::Local(1)),
            true,
        ));
        let (function, mut encoded) = compile_helper(function("sum", vec![ty, ty], ty, body));
        validate(&function, &encoded).unwrap();
        let offset = encoded
            .as_chunks::<4>()
            .0
            .iter()
            .position(|word| {
                u32::from_le_bytes(*word) & 0xff00_001f == 0x5400_0003 // B.LO
            })
            .unwrap()
            * 4;
        encoded[offset] ^= 1; // B.HS
        assert!(
            validate(&function, &encoded)
                .unwrap_err()
                .contains("differs from the typed core")
        );
    }

    #[test]
    fn fails_closed_on_unsupported_native_code_and_invalid_stack_access() {
        let ty = Ty::Unsigned(8);
        let function = function(
            "zero",
            vec![],
            ty,
            block(Expr::new(ty, ExprKind::Number(0))),
        );
        let encode = |body: &str| {
            asm::assemble(&format!(".text\n.globl _main\n_main:\n{body}\n"))
                .unwrap()
                .text
        };
        assert!(
            validate(&function, &encode("bl _getchar\nret"))
                .unwrap_err()
                .contains("unsupported AArch64")
        );
        assert!(
            validate(&function, &encode("Ltop:\nb Ltop"))
                .unwrap_err()
                .contains("must go forward")
        );
        let bad_load = encode("movz x0, #0\nstr x0, [sp]\nret");
        assert!(
            validate(&function, &bad_load)
                .unwrap_err()
                .contains("outside allocated")
        );
    }
}
