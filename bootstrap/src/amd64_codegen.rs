// Copyright Bret Taylor

//! Checked Truss lowering for amd64 scalars, records, and counted sequences.

mod checked_integer;
mod concurrency;
mod darwin;
mod foreign;
mod storage;

use storage::storage_element_width;

use crate::{
    elf_amd64::{
        Call, CallTarget, MAX_TEXT, Object, SQLITE_VERSION_REQUIRES_DYNAMIC, Syscall, patch,
    },
    host::Import,
    ir::{
        Binary, Block, CALL_PARAMETER_LIMIT, Callee, Element, Expr, ExprKind, Function,
        MAX_AGGREGATE_WORDS, Program, Stmt, TagArm, Ty,
    },
    linux_sqlite_bundle::Profile,
    verify_image::CallSite,
};

const SCOPE: &str = "outside the supported amd64 subset";
const MAX_FRAME: usize = (i32::MAX as usize) & !15;
const STACK_PAGE: usize = 4096;
const MAX_INLINE_LITERAL: usize = 4096;
const MAX_DEPTH: usize = 512;
// Value words use RAX, RDX, RCX, RSI and RDI, in that order.
const VALUE_REGISTERS: [u8; 5] = [0, 2, 1, 6, 7];
const MAX_ARGUMENT_WORDS: usize = MAX_AGGREGATE_WORDS as usize;
const MAX_CALL_WORDS: usize = MAX_ARGUMENT_WORDS * CALL_PARAMETER_LIMIT;

#[derive(Clone, Copy)]
enum Tail {
    Registers,
    IndirectScratch,
    FunctionResult,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Linkage {
    Static,
    SqliteVersion,
    Sqlite(Profile),
    Tls,
    Darwin,
}

pub(crate) fn generate(program: &Program) -> Result<Object, String> {
    generate_for(program, Linkage::Static)
}

/// Lower a program for x86-64 macOS, where host operations bind to libSystem.
pub(crate) fn generate_darwin(program: &Program, debug_traps: bool) -> Result<Object, String> {
    generate_with_traps(program, Linkage::Darwin, debug_traps)
}

/// Where the lowering of one source host operation or call ends.
pub(crate) struct Site {
    /// The function that contains the site.
    pub(crate) function: usize,
    pub(crate) source: CallSite,
    /// The offset in the object text after the site's last instruction.
    pub(crate) end: usize,
}

/// The x86-64 macOS object with each site of its functions in emitted order.
pub(crate) fn generate_darwin_sites(
    program: &Program,
    debug_traps: bool,
) -> Result<(Object, Vec<Site>), String> {
    generate_sites(program, Linkage::Darwin, debug_traps)
}

pub(crate) fn generate_sqlite_version(program: &Program) -> Result<Object, String> {
    let object = generate_for(program, Linkage::SqliteVersion)?;
    let mut has_version = false;
    for call in &object.calls {
        match call.target {
            CallTarget::Local(_)
            | CallTarget::Host(Syscall::ArgumentCount | Syscall::CopyArgument) => (),
            CallTarget::SqliteVersion => has_version = true,
            target => {
                return Err(format!(
                    "unexpected amd64 SQLite version call target {target:?}"
                ));
            }
        }
    }
    if !has_version {
        return Err("amd64 SQLite version profile requires the version import".into());
    }
    Ok(object)
}

pub(crate) fn generate_sqlite(program: &Program, profile: Profile) -> Result<Object, String> {
    if profile == Profile::Version {
        return generate_sqlite_version(program);
    }
    generate_for(program, Linkage::Sqlite(profile))
}

pub(crate) fn generate_tls(
    program: &Program,
) -> Result<Object, String> {
    generate_for(program, Linkage::Tls)
}

fn generate_for(program: &Program, linkage: Linkage) -> Result<Object, String> {
    generate_with_traps(program, linkage, false)
}

fn generate_with_traps(
    program: &Program,
    linkage: Linkage,
    debug_traps: bool,
) -> Result<Object, String> {
    generate_sites(program, linkage, debug_traps).map(|(object, _)| object)
}

fn generate_sites(
    program: &Program,
    linkage: Linkage,
    debug_traps: bool,
) -> Result<(Object, Vec<Site>), String> {
    let entry = program.executable_entry()?;
    let main = &program.functions[entry];
    if main.parameters != 0 || main.result != Ty::Unsigned(8) {
        return Err("amd64 entry requires main() -> UInt8".into());
    }
    let mut writer = Writer {
        program,
        linkage,
        text: Vec::new(),
        locals: Vec::new(),
        calls: Vec::new(),
        traps: Vec::new(),
        sites: Vec::new(),
        function: 0,
        frame_extent: 0,
        indirect_result: false,
        debug_traps,
        trap_span: None,
    };
    let mut functions = Vec::with_capacity(program.functions.len());
    let mut slots = vec![None; program.functions.len()];
    let included =
        matches!(linkage, Linkage::Sqlite(_) | Linkage::Tls).then(|| entry_closure(program, entry));
    for (id, function) in program.functions.iter().enumerate() {
        if included.as_ref().is_some_and(|included| !included[id]) {
            continue;
        }
        slots[id] = Some(functions.len());
        functions.push(writer.text.len());
        writer.function = id;
        writer
            .function(function)
            .map_err(|error| format!("{error} in amd64 function {}", function.name))?;
    }
    let entry_slot = slots[entry].ok_or("missing emitted entry function")?;
    if included.is_some() {
        for call in &mut writer.calls {
            if let CallTarget::Local(id) = &mut call.target {
                *id = slots
                    .get(*id)
                    .copied()
                    .flatten()
                    .ok_or("call from checked entry closure to an unemitted function")?;
            }
        }
    }
    let trap = writer.text.len();
    if !writer.traps.is_empty() {
        writer.emit(&[0x0f, 0x0b]); // ud2 on a failing bound or checked integer operation.
        for site in writer.traps {
            patch(&mut writer.text, site..site + 4, trap)?;
        }
    }
    if writer.text.len() > MAX_TEXT {
        return Err("amd64 text exceeds the supported extent".into());
    }
    Ok((
        Object {
            text: writer.text,
            entry: functions[entry_slot],
            functions,
            calls: writer.calls,
        },
        writer.sites,
    ))
}

fn entry_closure(program: &Program, entry: usize) -> Vec<bool> {
    let mut included = vec![false; program.functions.len()];
    let mut pending = vec![entry];
    while let Some(id) = pending.pop() {
        if !included[id] {
            included[id] = true;
            pending.extend(program.functions[id].calls.iter().copied());
        }
    }
    included
}

fn scalar(ty: Ty) -> bool {
    matches!(
        ty,
        Ty::Bool | Ty::Unsigned(8 | 16 | 32 | 64) | Ty::Signed(8 | 16 | 32 | 64)
    )
}

fn sequence_element(ty: Ty) -> Option<Element> {
    match ty {
        Ty::Storage { element } => Some(element),
        _ => ty.sequence_element(),
    }
}

fn sequence_width(ty: Ty) -> Option<usize> {
    if ty == Ty::ByteRegion {
        Some(1)
    } else if matches!(ty, Ty::Array { element: Element::Record { words, .. }, .. }
        if usize::from(words) > VALUE_REGISTERS.len())
    {
        None
    } else {
        sequence_element(ty).and_then(storage_element_width)
    }
}

fn sequence_view(ty: Ty) -> bool {
    matches!(ty, Ty::Slice { .. }) && sequence_width(ty).is_some()
}

fn indirect_type(ty: Ty) -> bool {
    matches!(ty, Ty::Aggregate { words, .. }
        if usize::from(words) > VALUE_REGISTERS.len() && words <= MAX_AGGREGATE_WORDS)
}

fn append_stack_adjustment(code: &mut Vec<u8>, operation: u8, size: usize) {
    if size != 0 {
        code.extend_from_slice(&[0x48, 0x81, operation]);
        code.extend_from_slice(&(size as u32).to_le_bytes());
    }
}

fn frame_prologue(extent: usize) -> Vec<u8> {
    let mut code = vec![0x55, 0x48, 0x89, 0xe5]; // push rbp; mov rbp, rsp
    let pages = extent / STACK_PAGE;
    if pages != 0 {
        code.extend_from_slice(&[0x41, 0xbb]); // mov r11d, page count
        code.extend_from_slice(&(pages as u32).to_le_bytes());
        let probe = code.len();
        append_stack_adjustment(&mut code, 0xec, STACK_PAGE);
        code.extend_from_slice(&[0x48, 0xc7, 0x04, 0x24, 0, 0, 0, 0]); // mov qword [rsp], 0
        code.extend_from_slice(&[0x41, 0xff, 0xcb]); // dec r11d
        let repeat = i8::try_from(probe as isize - (code.len() + 2) as isize).unwrap();
        code.extend_from_slice(&[0x75, repeat as u8]); // jne probe
    }
    append_stack_adjustment(&mut code, 0xec, extent % STACK_PAGE);
    code
}

struct Writer<'a> {
    program: &'a Program,
    linkage: Linkage,
    text: Vec<u8>,
    locals: Vec<(i32, Ty)>,
    calls: Vec<Call>,
    traps: Vec<usize>,
    // Each lowered call or host operation of the functions so far.
    sites: Vec<Site>,
    // The function being lowered.
    function: usize,
    frame_extent: usize,
    indirect_result: bool,
    debug_traps: bool,
    // The source extent of the checked arithmetic being lowered.
    trap_span: Option<(u32, u32)>,
}

impl Writer<'_> {
    fn scalar_cell(&self, ty: Ty) -> bool {
        scalar(ty)
            || matches!(ty, Ty::Aggregate { id, words: 1 }
                if self.program.payload_free_enums.contains_key(&id))
    }

    fn value_type(&self, ty: Ty) -> bool {
        match ty {
            Ty::Unit | Ty::ByteRegion | Ty::FrameResult(_) | Ty::ChannelEndpoint { .. } => true,
            Ty::Storage { element } => self.storage_element_type(element),
            // Checked core validation establishes the layout, moves, and loans.
            // The word count selects the native carrier.
            Ty::Aggregate { words, .. } | Ty::RecordRef { words, .. } => {
                (1..=MAX_AGGREGATE_WORDS).contains(&words)
            }
            _ => scalar(ty),
        }
    }

    fn parameter_type(&self, ty: Ty) -> bool {
        ty != Ty::Unit
            && ty.words() <= MAX_ARGUMENT_WORDS
            && (self.value_type(ty) || sequence_view(ty))
    }

    fn function(&mut self, function: &Function) -> Result<(), String> {
        if function.parameters > function.locals.len() || function.parameters > CALL_PARAMETER_LIMIT
        {
            return Err("invalid amd64 parameter count".into());
        }
        let parameters = &function.locals[..function.parameters];
        self.indirect_result = indirect_type(function.result);
        let abi_error = || {
            format!(
                "amd64 call ABI for {} with result {:?} and parameters {parameters:?} is {SCOPE}",
                function.name, function.result
            )
        };
        if !(self.value_type(function.result)
            || function.borrowed_result.is_some() && sequence_view(function.result))
            || parameters.iter().any(|&ty| !self.parameter_type(ty))
            || parameters.iter().map(|ty| ty.words()).sum::<usize>() > MAX_CALL_WORDS
        {
            return Err(abi_error());
        }
        self.locals.clear();
        self.frame_extent = 0;
        let unsupported_local = |ty| format!("amd64 local {ty:?} is {SCOPE}");
        for &ty in &function.locals {
            let width = match ty {
                Ty::Array { len, .. } => sequence_width(ty)
                    .and_then(|width| len.checked_mul(width))
                    .map(|size| size.max(1))
                    .ok_or_else(|| unsupported_local(ty))?,
                _ if self.value_type(ty) || sequence_view(ty) => 8 * ty.words().max(1),
                _ => return Err(unsupported_local(ty)),
            };
            let slot = self.reserve_frame(width)?;
            self.locals.push((slot, ty));
        }

        let body_start = self.text.len();
        let first_call = self.calls.len();
        let first_trap = self.traps.len();
        let first_site = self.sites.len();
        let mut incoming = if self.indirect_result { 24 } else { 16 };
        for (index, &ty) in parameters.iter().enumerate() {
            let (offset, _) = self.local(index)?;
            for word in 0..ty.words() {
                self.frame_word(0x8b, 0, incoming);
                self.frame_word(0x89, 0, offset + 8 * word as i32);
                incoming += 8;
            }
        }
        self.block_with_tail(&function.body, 0, Tail::FunctionResult)?;
        self.emit(&[0xc9, 0xc3]); // leave; ret

        // An expression can add fixed storage for a borrowed array literal.
        // Insert the final prologue after those slots have been assigned. The
        // relative distances between body instructions do not change.
        let prologue = frame_prologue(self.frame_extent.next_multiple_of(16));
        for call in &mut self.calls[first_call..] {
            call.offset += prologue.len();
        }
        for trap in &mut self.traps[first_trap..] {
            *trap += prologue.len();
        }
        for site in &mut self.sites[first_site..] {
            site.end += prologue.len();
        }
        self.text.splice(body_start..body_start, prologue);
        Ok(())
    }

    fn reserve_frame(&mut self, bytes: usize) -> Result<i32, String> {
        self.frame_extent = self
            .frame_extent
            .checked_add(bytes)
            .filter(|&size| size <= MAX_FRAME)
            .ok_or("amd64 local storage exceeds the supported frame extent")?;
        Ok(-(self.frame_extent as i32))
    }

    // The private ABI places arguments in a caller-owned array above the
    // return address. Indirect calls place a destination pointer before those
    // arguments. Narrow results stay in VALUE_REGISTERS.
    fn adjust_stack(&mut self, operation: u8, size: usize) {
        append_stack_adjustment(&mut self.text, operation, size);
    }

    fn frame_word(&mut self, opcode: u8, register: u8, offset: i32) {
        self.emit(&[
            0x48 | ((register >> 3) << 2),
            opcode,
            0x85 | ((register & 7) << 3),
        ]);
        self.emit(&offset.to_le_bytes());
    }

    fn stack_word(&mut self, opcode: u8, register: u8, word: usize) {
        self.emit(&[0x48, opcode, 0x84 | (register << 3), 0x24]);
        self.emit(&(8 * word as u32).to_le_bytes());
    }
    fn copy_stack_words(&mut self, source: usize, destination: usize, words: usize) {
        for word in 0..words {
            self.stack_word(0x8b, 0, source + word);
            self.stack_word(0x89, 0, destination + word);
        }
    }

    fn record_word(&mut self, opcode: u8, register: u8, word: usize) {
        self.emit(&[0x49, opcode, 0x82 | (register << 3)]); // [r10 + disp32]
        self.emit(&(8 * word as u32).to_le_bytes());
    }

    fn emit(&mut self, bytes: &[u8]) {
        self.text.extend_from_slice(bytes);
    }

    fn limit(&self, depth: usize) -> Result<(), String> {
        if depth > MAX_DEPTH || self.text.len() > MAX_TEXT {
            return Err("amd64 lowering exceeded its nesting or text extent".into());
        }
        Ok(())
    }

    fn local(&self, index: usize) -> Result<(i32, Ty), String> {
        self.locals
            .get(index)
            .copied()
            .ok_or_else(|| "invalid amd64 local".into())
    }

    fn number(&mut self, number: u64) {
        self.emit(&[0x48, 0xb8]); // movabs rax, imm64
        self.emit(&number.to_le_bytes());
    }

    // Scratch slots consume 16 bytes so calls nested in operand evaluation
    // retain the SysV alignment at every call site.
    fn save(&mut self) {
        self.emit(&[0x50, 0x48, 0x83, 0xec, 8]); // push rax; sub rsp, 8
    }

    fn restore(&mut self, pop: u8) {
        self.emit(&[0x48, 0x83, 0xc4, 8, pop]);
    }

    fn branch(&mut self, opcode: &[u8]) -> usize {
        self.emit(opcode);
        let site = self.text.len();
        self.emit(&[0; 4]);
        site
    }

    fn here(&mut self, site: usize) -> Result<(), String> {
        let end = self.text.len();
        patch(&mut self.text, site..site + 4, end)
    }

    fn trap_if(&mut self, code: u8) {
        if let Some((start, end)) = self.trap_span {
            // A debug trap stays inline and names its source extent. Skip it
            // with the inverse short branch.
            let marker = crate::source_map::amd64_trap_marker(start, end);
            self.emit(&[0x70 | ((code ^ 1) & 0x0f), marker.len() as u8 + 2]);
            self.emit(&marker);
            self.emit(&[0x0f, 0x0b]);
            return;
        }
        let site = self.branch(&[0x0f, code]);
        self.traps.push(site);
    }

    fn linked_call(&mut self, target: CallTarget) {
        self.calls.push(Call {
            offset: self.text.len(),
            target,
        });
        self.emit(&[0xe8, 0, 0, 0, 0]);
    }

    fn block(&mut self, block: &Block, depth: usize) -> Result<(), String> {
        self.block_with_tail(block, depth, Tail::Registers)
    }

    fn block_with_tail(&mut self, block: &Block, depth: usize, tail: Tail) -> Result<(), String> {
        self.limit(depth)?;
        for statement in &block.statements {
            self.limit(depth)?;
            match statement {
                Stmt::Set(local, value) => {
                    let (offset, ty) = self.local(*local)?;
                    if let Ty::Array { len, .. } = ty {
                        let width = sequence_width(ty).ok_or("invalid amd64 array width")?;
                        self.array(offset, len, width, value, depth + 1)?;
                    } else if indirect_type(ty) {
                        let extent = self.indirect_temporary(value, depth + 1)?;
                        for word in 0..ty.words() {
                            self.stack_word(0x8b, 0, word);
                            self.frame_word(0x89, 0, offset + 8 * word as i32);
                        }
                        self.adjust_stack(0xc4, extent);
                    } else {
                        self.value(value, depth + 1)?;
                        for (word, &register) in
                            VALUE_REGISTERS[..ty.words().max(1)].iter().enumerate()
                        {
                            self.frame_word(0x89, register, offset + 8 * word as i32);
                        }
                    }
                }
                Stmt::SetField {
                    local,
                    offset,
                    value,
                }
                | Stmt::SetBorrowedField {
                    local,
                    offset,
                    value,
                } => {
                    self.set_record_field(*local, *offset, value, depth + 1)?;
                }
                Stmt::Eval(expr) if indirect_type(expr.ty) => {
                    let extent = self.indirect_temporary(expr, depth + 1)?;
                    self.adjust_stack(0xc4, extent);
                }
                Stmt::Eval(expr) => self.value(expr, depth + 1)?,
                Stmt::Return(expr) => {
                    self.function_result(expr, depth + 1)?;
                    self.emit(&[0xc9, 0xc3]);
                }
                Stmt::While {
                    condition, body, ..
                } => {
                    let start = self.text.len();
                    self.scalar(condition, depth + 1)?;
                    self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
                    let exit = self.branch(&[0x0f, 0x84]);
                    self.block(body, depth + 1)?;
                    let repeat = self.branch(&[0xe9]);
                    patch(&mut self.text, repeat..repeat + 4, start)?;
                    self.here(exit)?;
                }
                Stmt::Store { base, index, value } => self.store(base, index, value, depth + 1)?,
                Stmt::Assert(_) | Stmt::ApplyLemma { .. } | Stmt::ScopeCheck(_) => (),
            }
        }
        if let Some(value) = &block.tail {
            match tail {
                Tail::Registers => self.value(value, depth + 1)?,
                Tail::IndirectScratch => self.indirect_value(value, depth + 1)?,
                Tail::FunctionResult => self.function_result(value, depth + 1)?,
            }
        } else {
            self.emit(&[0x31, 0xc0]); // Unit.
        }
        Ok(())
    }

    fn array(
        &mut self,
        base: i32,
        len: usize,
        width: usize,
        value: &Expr,
        depth: usize,
    ) -> Result<(), String> {
        if let Some(Element::Record { words, .. }) = value.ty.sequence_element() {
            return self.record_array(base, len, usize::from(words), value, depth);
        }
        match &value.kind {
            ExprKind::Array(items) if items.len() == len => {
                for (index, item) in items.iter().enumerate() {
                    let slot = base + (index * width) as i32;
                    if let (1, ExprKind::Number(byte)) = (width, &item.kind) {
                        self.store_immediate_byte(slot, *byte as u8);
                    } else {
                        self.scalar(item, depth)?;
                        self.emit_store_opcode(width);
                        self.emit(&[0x85]); // [rbp + disp32]
                        self.emit(&slot.to_le_bytes());
                    }
                }
            }
            ExprKind::RepeatArray(item) => {
                if let (1, ExprKind::Number(byte)) = (width, &item.kind)
                    && len <= MAX_INLINE_LITERAL
                {
                    for index in 0..len {
                        self.store_immediate_byte(base + index as i32, *byte as u8);
                    }
                    return Ok(());
                }
                self.scalar(item, depth)?;
                self.frame_word(0x8d, 7, base); // lea rdi, [rbp + disp32]
                self.emit(&[0xb9]); // mov ecx, element count
                self.emit(&(len as u32).to_le_bytes());
                self.emit(&[0xfc]); // cld
                self.emit(match width {
                    1 => &[0xf3, 0xaa],       // rep stosb
                    2 => &[0x66, 0xf3, 0xab], // rep stosw
                    4 => &[0xf3, 0xab],       // rep stosd
                    8 => &[0xf3, 0x48, 0xab], // rep stosq
                    _ => unreachable!(),
                });
            }
            _ => return Err(format!("amd64 array initializer is {SCOPE}")),
        }
        Ok(())
    }

    fn record_array(
        &mut self,
        base: i32,
        len: usize,
        words: usize,
        value: &Expr,
        depth: usize,
    ) -> Result<(), String> {
        let registers = VALUE_REGISTERS
            .get(..words)
            .ok_or("amd64 array record does not fit the value ABI")?;
        let write = |writer: &mut Self, index: usize| {
            for (word, &register) in registers.iter().enumerate() {
                writer.frame_word(0x89, register, base + (8 * (index * words + word)) as i32);
            }
        };
        match &value.kind {
            ExprKind::Array(items) if items.len() == len => {
                for (index, item) in items.iter().enumerate() {
                    self.value(item, depth)?;
                    write(self, index);
                }
            }
            ExprKind::RepeatArray(item) => {
                self.value(item, depth)?;
                for index in 0..len {
                    write(self, index);
                }
            }
            _ => return Err(format!("amd64 record array initializer is {SCOPE}")),
        }
        Ok(())
    }

    fn store_immediate_byte(&mut self, slot: i32, value: u8) {
        self.emit(&[0xc6, 0x85]); // mov byte ptr [rbp + disp32], imm8
        self.emit(&slot.to_le_bytes());
        self.emit(&[value]);
    }

    fn emit_store_opcode(&mut self, width: usize) {
        self.emit(match width {
            1 => &[0x88],       // mov [destination], al
            2 => &[0x66, 0x89], // mov [destination], ax
            4 => &[0x89],       // mov [destination], eax
            8 => &[0x48, 0x89], // mov [destination], rax
            _ => unreachable!(),
        });
    }

    fn emit_index_load(&mut self, width: usize) {
        self.emit(match width {
            1 => &[0x0f, 0xb6, 0x04], // movzx eax, byte
            2 => &[0x0f, 0xb7, 0x04], // movzx eax, word
            4 => &[0x8b, 0x04],       // mov eax, dword
            8 => &[0x48, 0x8b, 0x04], // mov rax, qword
            _ => unreachable!(),
        });
        self.emit(&[0x01 | ((width.trailing_zeros() as u8) << 6)]); // [rcx + rax * width]
    }

    fn scalar(&mut self, expr: &Expr, depth: usize) -> Result<(), String> {
        if !self.scalar_cell(expr.ty) {
            return Err(format!("amd64 scalar {:?} is {SCOPE}", expr.ty));
        }
        self.value(expr, depth)
    }

    fn value(&mut self, expr: &Expr, depth: usize) -> Result<(), String> {
        self.limit(depth)?;
        if let Ty::Slice { mutable, .. } = expr.ty {
            return self.view_access(expr, depth, mutable);
        }
        if !self.value_type(expr.ty) || indirect_type(expr.ty) {
            return Err(format!("amd64 value {:?} is {SCOPE}", expr.ty));
        }
        match &expr.kind {
            ExprKind::Unit | ExprKind::Consume(_) => self.emit(&[0x31, 0xc0]),
            ExprKind::Number(number) => self.number(*number),
            // The checked IR prevents further use of moved owners.
            ExprKind::Local(index) | ExprKind::MoveLocal(index) => {
                let (slot, _) = self.local(*index)?;
                for (word, &register) in
                    VALUE_REGISTERS[..expr.ty.words().max(1)].iter().enumerate()
                {
                    self.frame_word(0x8b, register, slot + 8 * word as i32);
                }
            }
            ExprKind::BorrowRecord { local, offset } => {
                let Ty::RecordRef { words, .. } = expr.ty else {
                    return Err("invalid amd64 record borrow".into());
                };
                self.record_address(*local, *offset, usize::from(words))?;
                self.emit(&[0x4c, 0x89, 0xd0]); // mov rax, r10
            }
            ExprKind::ReadBorrowedField { local, offset }
            | ExprKind::MoveField { local, offset } => {
                self.record_address(*local, *offset, expr.ty.words())?;
                for (word, &register) in VALUE_REGISTERS[..expr.ty.words()].iter().enumerate() {
                    self.record_word(0x8b, register, word);
                }
            }
            ExprKind::Pack { tag, fields } => self.pack(expr.ty, *tag, fields, depth + 1)?,
            ExprKind::Project { base, offset } => {
                let words = expr.ty.words();
                if *offset + words > base.ty.words() {
                    return Err("invalid amd64 record projection extent".into());
                }
                if indirect_type(base.ty) {
                    let extent = self.indirect_temporary(base, depth + 1)?;
                    for (word, &register) in VALUE_REGISTERS[..words].iter().enumerate() {
                        self.stack_word(0x8b, register, offset + word);
                    }
                    self.adjust_stack(0xc4, extent);
                } else {
                    self.value(base, depth + 1)?;
                    // The source range starts at or after the destination,
                    // so copying in word order preserves unread registers.
                    for word in 0..words {
                        let from = VALUE_REGISTERS[*offset + word];
                        let to = VALUE_REGISTERS[word];
                        if from != to {
                            self.emit(&[0x48, 0x89, 0xc0 | (from << 3) | to]);
                        }
                    }
                }
            }
            ExprKind::MatchTag { value, arms } => {
                self.match_tag(value, arms, depth + 1, Tail::Registers)?;
            }
            ExprKind::MatchResult {
                value,
                success,
                success_body,
                error_body,
            } => {
                self.match_frame_result(
                    value,
                    *success,
                    success_body,
                    error_body,
                    depth + 1,
                    Tail::Registers,
                )?;
            }
            ExprKind::ResultSuccess(value) => {
                self.scalar(value, depth + 1)?;
                self.emit(&[0x48, 0x89, 0xc2, 0x31, 0xc0]); // mov rdx, rax; xor eax, eax
            }
            ExprKind::ResultError => {
                self.emit(&[0xb8, 1, 0, 0, 0, 0x31, 0xd2]); // mov eax, 1; xor edx, edx
            }
            ExprKind::Cast { value, checked } => {
                self.scalar(value, depth + 1)?;
                self.cast(value.ty, expr.ty, *checked)?;
            }
            ExprKind::CheckedInteger { op, target, args } => {
                self.checked_integer(*op, *target, args, depth + 1)?;
            }
            ExprKind::Reinterpret(value) => self.scalar(value, depth + 1)?,
            ExprKind::Binary {
                op,
                left,
                right,
                checked,
            } => {
                let span = if self.debug_traps { expr.arithmetic_span } else { None };
                self.binary(*op, left, right, *checked, expr.ty, depth + 1, span)?;
            }
            ExprKind::WrappingInteger { op, left, right } => {
                self.binary(*op, left, right, false, expr.ty, depth + 1, None)?;
                if let Ty::Unsigned(bits) = expr.ty {
                    self.truncate(bits);
                }
            }
            ExprKind::AllocateStorage {
                element, capacity, ..
            } => {
                self.allocate_storage(*element, capacity, depth + 1)?;
                self.site(CallSite::Call(Callee::External(Import::MemoryMap), None));
            }
            ExprKind::StorageExtent { local, capacity } => {
                let (slot, _) = self.local(*local)?;
                self.frame_word(0x8b, 0, slot + if *capacity { 16 } else { 8 });
            }
            ExprKind::InitializeStorage {
                local,
                element,
                value,
                return_on_full,
            } => {
                self.initialize_storage(*local, *element, value, *return_on_full, depth + 1)?;
            }
            ExprKind::PopStorage { local, element } => self.pop_storage(*local, *element)?,
            ExprKind::TransferStorage {
                source,
                destination,
                element,
            } => {
                self.transfer_storage(*source, *destination, *element)?;
            }
            ExprKind::ReleaseStorage {
                owner,
                return_on_nonempty,
            } => {
                self.release_storage(owner, *return_on_nonempty, depth + 1)?;
                self.site(CallSite::Call(Callee::External(Import::MemoryUnmap), None));
            }
            ExprKind::If {
                condition,
                then_body,
                else_body,
            } => {
                self.scalar(condition, depth + 1)?;
                self.emit(&[0x48, 0x85, 0xc0]);
                let other = self.branch(&[0x0f, 0x84]);
                self.block(then_body, depth + 1)?;
                let complete = self.branch(&[0xe9]);
                self.here(other)?;
                if let Some(body) = else_body {
                    self.block(body, depth + 1)?;
                } else {
                    self.emit(&[0x31, 0xc0]);
                }
                self.here(complete)?;
            }
            ExprKind::Index { base, index, .. } => {
                let width = sequence_width(base.ty).ok_or("invalid amd64 indexed element")?;
                self.checked_index(base, index, depth + 1)?;
                if let Some(Element::Record { words, .. }) = sequence_element(base.ty) {
                    self.indexed_record_address(width);
                    for (word, &register) in
                        VALUE_REGISTERS[..usize::from(words)].iter().enumerate()
                    {
                        self.record_word(0x8b, register, word);
                    }
                } else {
                    self.emit_index_load(width);
                }
            }
            ExprKind::Len(view) => {
                self.view_access(view, depth + 1, false)?;
                self.emit(&[0x48, 0x89, 0xd0]);
            }
            ExprKind::Channel(operation) => self.channel(operation, expr.ty, depth + 1)?,
            ExprKind::Call { callee, args } if concurrency::operation(*callee) => {
                self.concurrent_call(*callee, args, expr.ty, depth + 1)?;
            }
            ExprKind::Call { callee, args } => self.call(*callee, args, depth + 1)?,
            _ => return Err(format!("amd64 expression is {SCOPE}")),
        }
        Ok(())
    }

    fn function_result(&mut self, value: &Expr, depth: usize) -> Result<(), String> {
        if !self.indirect_result {
            return self.value(value, depth);
        }
        let extent = self.indirect_temporary(value, depth)?;
        self.frame_word(0x8b, 10, 16); // mov r10, [rbp + 16] (incoming result address)
        for word in 0..value.ty.words() {
            self.stack_word(0x8b, 0, word);
            self.record_word(0x89, 0, word);
        }
        self.adjust_stack(0xc4, extent);
        Ok(())
    }

    fn indirect_temporary(&mut self, value: &Expr, depth: usize) -> Result<usize, String> {
        let extent = 16 * value.ty.words().div_ceil(2);
        self.adjust_stack(0xec, extent);
        self.indirect_value(value, depth)?;
        Ok(extent)
    }

    // The already reserved result is at rsp. Nested calls and operand
    // temporaries are allocated below it and restore rsp before returning.
    fn indirect_value(&mut self, value: &Expr, depth: usize) -> Result<(), String> {
        self.limit(depth)?;
        if !indirect_type(value.ty) {
            return Err("invalid amd64 indirect value type".into());
        }
        match &value.kind {
            ExprKind::Local(local) | ExprKind::MoveLocal(local) => {
                let (offset, _) = self.local(*local)?;
                for word in 0..value.ty.words() {
                    self.frame_word(0x8b, 0, offset + 8 * word as i32);
                    self.stack_word(0x89, 0, word);
                }
            }
            ExprKind::Pack { tag, fields } => {
                let words = value.ty.words();
                if let Some(tag) = tag {
                    self.number(*tag);
                    self.stack_word(0x89, 0, 0);
                    self.emit(&[0x31, 0xc0]); // xor eax, eax (inactive lanes)
                    for word in 1..words {
                        self.stack_word(0x89, 0, word);
                    }
                }
                self.pack_fields(words, fields, depth + 1)?;
            }
            ExprKind::MatchTag { value, arms } => {
                self.match_tag(value, arms, depth + 1, Tail::IndirectScratch)?;
            }
            ExprKind::MatchResult {
                value,
                success,
                success_body,
                error_body,
            } => {
                self.match_frame_result(
                    value,
                    *success,
                    success_body,
                    error_body,
                    depth + 1,
                    Tail::IndirectScratch,
                )?;
            }
            ExprKind::Project { base, offset } if indirect_type(base.ty) => {
                let words = value.ty.words();
                if *offset + words > base.ty.words() {
                    return Err("invalid amd64 indirect projection extent".into());
                }
                let extent = self.indirect_temporary(base, depth + 1)?;
                self.copy_stack_words(*offset, extent / 8, words);
                self.adjust_stack(0xc4, extent);
            }
            ExprKind::ReadBorrowedField { local, offset }
            | ExprKind::MoveField { local, offset } => {
                self.record_address(*local, *offset, value.ty.words())?;
                for word in 0..value.ty.words() {
                    self.record_word(0x8b, 0, word);
                    self.stack_word(0x89, 0, word);
                }
            }
            ExprKind::Index { base, index, .. } => {
                let width = sequence_width(base.ty).ok_or("invalid amd64 indexed record")?;
                self.checked_index(base, index, depth + 1)?;
                self.indexed_record_address(width);
                for word in 0..value.ty.words() {
                    self.record_word(0x8b, 0, word);
                    self.stack_word(0x89, 0, word);
                }
            }
            ExprKind::InitializeStorage {
                local,
                element,
                value,
                return_on_full: true,
            } => {
                self.initialize_stack_record_storage(*local, *element, value, true, depth + 1)?;
            }
            ExprKind::PopStorage { local, element } => {
                self.pop_stack_record_storage(*local, *element)?;
            }
            ExprKind::Channel(operation) => self.channel(operation, value.ty, depth + 1)?,
            ExprKind::Call { callee, args } if concurrency::operation(*callee) => {
                self.concurrent_call(*callee, args, value.ty, depth + 1)?;
            }
            ExprKind::Call {
                callee: Callee::Function(id),
                args,
            } => {
                self.local_call(*id, args, depth + 1, true)?;
            }
            ExprKind::If {
                condition,
                then_body,
                else_body: Some(else_body),
            } => {
                self.scalar(condition, depth + 1)?;
                self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
                let other = self.branch(&[0x0f, 0x84]);
                self.block_with_tail(then_body, depth + 1, Tail::IndirectScratch)?;
                let complete = self.branch(&[0xe9]);
                self.here(other)?;
                self.block_with_tail(else_body, depth + 1, Tail::IndirectScratch)?;
                self.here(complete)?;
            }
            _ => return Err(format!("amd64 indirect expression is {SCOPE}")),
        }
        Ok(())
    }

    fn pack_fields(
        &mut self,
        words: usize,
        fields: &[(usize, Expr)],
        depth: usize,
    ) -> Result<(), String> {
        for (offset, field) in fields {
            let width = field
                .ty
                .record_field_words()
                .ok_or("invalid amd64 aggregate field")?;
            if offset.checked_add(width).is_none_or(|end| end > words) {
                return Err("invalid amd64 aggregate field extent".into());
            }
            if let Ty::Array { element, len } = field.ty {
                let stride =
                    storage_element_width(element).ok_or("invalid amd64 inline array stride")?;
                self.pack_inline_array(*offset, len, stride, field, depth)?;
            } else if indirect_type(field.ty) {
                let extent = self.indirect_temporary(field, depth)?;
                self.copy_stack_words(0, extent / 8 + offset, width);
                self.adjust_stack(0xc4, extent);
            } else {
                self.value(field, depth)?;
                for (word, &register) in VALUE_REGISTERS[..width].iter().enumerate() {
                    self.stack_word(0x89, register, offset + word);
                }
            }
        }
        Ok(())
    }

    fn pack_inline_array(
        &mut self,
        offset: usize,
        len: usize,
        stride: usize,
        field: &Expr,
        depth: usize,
    ) -> Result<(), String> {
        let byte_count = len * stride;
        if matches!(field.kind, ExprKind::Local(_)) {
            if !byte_count.is_multiple_of(8) {
                self.number(0);
                self.stack_word(0x89, 0, offset + byte_count / 8);
            }
            self.view_access(field, depth + 1, false)?;
            self.emit(&[0x48, 0x89, 0xc6]); // mov rsi, rax (array address)
            self.emit(&[0x48, 0x8d, 0xbc, 0x24]); // lea rdi, [rsp + disp32]
            self.emit(&((8 * offset) as u32).to_le_bytes());
            self.emit(&[0xb9]); // mov ecx, byte count
            self.emit(&(byte_count as u32).to_le_bytes());
            self.emit(&[0xfc, 0xf3, 0xa4]); // cld; rep movsb
            return Ok(());
        }
        let (items, repeated) = match &field.kind {
            ExprKind::Array(items) if items.len() == len => (items.as_slice(), false),
            ExprKind::RepeatArray(item) => (std::slice::from_ref(item.as_ref()), true),
            _ => return Err(format!("amd64 inline array initializer is {SCOPE}")),
        };
        if items
            .iter()
            .all(|item| matches!(item.kind, ExprKind::Number(_)))
        {
            let mut bytes = vec![0; byte_count.div_ceil(8) * 8];
            for (index, bytes) in bytes[..byte_count].chunks_exact_mut(stride).enumerate() {
                let item = &items[if repeated { 0 } else { index }];
                let ExprKind::Number(value) = item.kind else {
                    unreachable!()
                };
                bytes.copy_from_slice(&value.to_le_bytes()[..stride]);
            }
            for (word, bytes) in bytes.chunks_exact(8).enumerate() {
                self.number(u64::from_le_bytes(bytes.try_into().unwrap()));
                self.stack_word(0x89, 0, offset + word);
            }
            return Ok(());
        }

        // Element expressions restore RSP to the constructor's destination.
        if !byte_count.is_multiple_of(8) {
            self.number(0);
            self.stack_word(0x89, 0, offset + byte_count / 8);
        }
        if repeated {
            self.scalar(&items[0], depth)?;
        }
        for index in 0..len {
            if !repeated {
                self.scalar(&items[index], depth)?;
            }
            let displacement = 8 * offset + index * stride;
            self.emit_store_opcode(stride);
            self.emit(&[0x84, 0x24]); // [rsp + disp32]
            self.emit(&(displacement as u32).to_le_bytes());
        }
        Ok(())
    }

    fn set_record_field(
        &mut self,
        local: usize,
        offset: usize,
        value: &Expr,
        depth: usize,
    ) -> Result<(), String> {
        let words = value.ty.words();
        if !self.value_type(value.ty) || self.local(local)?.1.borrow_mutability() == Some(false) {
            return Err(format!("amd64 record field assignment is {SCOPE}"));
        }
        // Finish the entire right-hand value before loading the destination.
        // It can read from the same record or make another private call.
        if indirect_type(value.ty) {
            let extent = self.indirect_temporary(value, depth)?;
            self.record_address(local, offset, words)?;
            for word in 0..words {
                self.stack_word(0x8b, 0, word);
                self.record_word(0x89, 0, word);
            }
            self.adjust_stack(0xc4, extent);
        } else {
            self.value(value, depth)?;
            self.record_address(local, offset, words)?;
            for (word, &register) in VALUE_REGISTERS[..words].iter().enumerate() {
                self.record_word(0x89, register, word);
            }
        }
        Ok(())
    }

    fn record_address(&mut self, local: usize, offset: usize, words: usize) -> Result<(), String> {
        let (slot, ty) = self.local(local)?;
        let extent = ty.record_pointee().unwrap_or(ty).words();
        if !self.value_type(ty) || offset.checked_add(words).is_none_or(|end| end > extent) {
            return Err(format!("amd64 record field is {SCOPE}"));
        }
        let displacement = 8 * offset as i32;
        match ty {
            Ty::Aggregate { .. } => self.frame_word(0x8d, 10, slot + displacement),
            Ty::RecordRef { .. } => {
                self.frame_word(0x8b, 10, slot);
                if displacement != 0 {
                    self.emit(&[0x4d, 0x8d, 0x92]); // lea r10, [r10 + disp32]
                    self.emit(&displacement.to_le_bytes());
                }
            }
            _ => return Err("invalid amd64 record storage".into()),
        }
        Ok(())
    }

    fn binary(
        &mut self,
        op: Binary,
        left: &Expr,
        right: &Expr,
        checked: bool,
        ty: Ty,
        depth: usize,
        span: Option<(u32, u32)>,
    ) -> Result<(), String> {
        self.scalar(left, depth)?;
        if matches!(op, Binary::And | Binary::Or) {
            self.emit(&[0x48, 0x85, 0xc0]);
            let complete = self.branch(&[0x0f, if op == Binary::And { 0x84 } else { 0x85 }]);
            self.scalar(right, depth)?;
            return self.here(complete);
        }
        self.save();
        self.scalar(right, depth)?;
        self.restore(0x59); // rcx = left, rax = right
        self.trap_span = span;
        let finished = self.binary_operation(op, left.ty, ty, checked);
        self.trap_span = None;
        finished
    }

    fn binary_operation(
        &mut self,
        op: Binary,
        operand: Ty,
        ty: Ty,
        checked: bool,
    ) -> Result<(), String> {
        if let Ty::Signed(bits) = operand
            && !op.bitwise()
        {
            return self.signed_binary(op, bits, checked);
        }
        match op {
            Binary::BitAnd => self.emit(&[0x48, 0x21, 0xc8]), // and rax, rcx
            Binary::BitOr => self.emit(&[0x48, 0x09, 0xc8]),  // or rax, rcx
            Binary::BitXor => self.emit(&[0x48, 0x31, 0xc8]), // xor rax, rcx
            Binary::ShiftLeft | Binary::ShiftRight => {
                let bits = ty.integer_bits().ok_or("invalid amd64 shift type")?;
                // x86 masks CL. Reject out-of-range counts before using it.
                self.emit(&[0x48, 0x83, 0xf8, bits]); // cmp rax, operand width
                self.trap_if(0x83); // jae
                self.emit(&[0x48, 0x91]); // xchg rax, rcx (count in CL)
                if op == Binary::ShiftLeft {
                    self.emit(&[0x48, 0xd3, 0xe0]); // shl rax, cl
                    self.truncate(bits);
                } else if matches!(ty, Ty::Signed(_)) {
                    self.sign_extend(0, 0, bits);
                    self.emit(&[0x48, 0xd3, 0xf8]); // sar rax, cl
                    self.truncate(bits);
                } else {
                    self.emit(&[0x48, 0xd3, 0xe8]); // shr rax, cl
                }
            }
            Binary::Add | Binary::Subtract => {
                if op == Binary::Add {
                    self.emit(&[0x48, 0x01, 0xc8]); // add rax, rcx
                } else {
                    self.emit(&[0x48, 0x29, 0xc1, 0x48, 0x89, 0xc8]); // sub rcx, rax; mov rax, rcx
                }
                if checked {
                    self.trap_if(0x82); // carry, or borrow.
                    self.check_width(ty);
                }
            }
            Binary::Divide | Binary::Modulo => {
                self.emit(&[
                    0x48, 0x91, // xchg rax, rcx (dividend in RAX)
                    0x48, 0x85, 0xc9, // test rcx, rcx (divisor)
                ]);
                self.trap_if(0x84); // je
                self.emit(&[
                    0x31, 0xd2, // xor edx, edx (high half of dividend)
                    0x48, 0xf7, 0xf1, // div rcx
                ]);
                if op == Binary::Modulo {
                    self.emit(&[0x48, 0x89, 0xd0]); // mov rax, rdx
                }
            }
            Binary::Multiply => {
                self.emit(&[0x48, 0xf7, 0xe1]); // mul rcx (RDX:RAX = RAX * RCX)
                if checked {
                    self.trap_if(0x82); // high half is nonzero
                    self.check_width(ty);
                }
            }
            _ => {
                let condition = match op {
                    Binary::Equal => 0x94,
                    Binary::NotEqual => 0x95,
                    Binary::Less => 0x92,
                    Binary::LessEqual => 0x96,
                    Binary::Greater => 0x97,
                    Binary::GreaterEqual => 0x93,
                    _ => return Err(format!("amd64 binary operation {op:?} is {SCOPE}")),
                };
                self.emit(&[0x48, 0x39, 0xc1, 0x0f, condition, 0xc0, 0x0f, 0xb6, 0xc0]);
            }
        }
        Ok(())
    }

    fn truncate(&mut self, bits: u8) {
        match bits {
            8 => self.emit(&[0x0f, 0xb6, 0xc0]),  // movzx eax, al
            16 => self.emit(&[0x0f, 0xb7, 0xc0]), // movzx eax, ax
            32 => self.emit(&[0x89, 0xc0]),       // mov eax, eax (clears high bits)
            _ => (),
        }
    }

    fn sign_extend(&mut self, destination: u8, source: u8, bits: u8) {
        let rex = 0x48 | ((destination >> 3) << 2) | (source >> 3);
        let registers = 0xc0 | ((destination & 7) << 3) | (source & 7);
        match bits {
            8 => self.emit(&[rex, 0x0f, 0xbe, registers]), // movsx from byte
            16 => self.emit(&[rex, 0x0f, 0xbf, registers]), // movsx from word
            32 => self.emit(&[rex, 0x63, registers]),      // movsxd from dword
            _ => (),
        }
    }

    fn check_signed_width(&mut self, bits: u8) {
        if bits < 64 {
            self.sign_extend(10, 0, bits);
            self.emit(&[0x4c, 0x39, 0xd0]); // cmp rax, r10
            self.trap_if(0x85); // jne
        }
    }

    fn cast(&mut self, source: Ty, target: Ty, checked: bool) -> Result<(), String> {
        if matches!(source, Ty::Signed(_)) || matches!(target, Ty::Signed(_)) {
            self.cast_signed(source, target, checked)?;
        } else if checked {
            self.check_width(target);
        } else if let Ty::Unsigned(width @ (8 | 16 | 32)) = target {
            self.number_in_r10(u64::MAX >> (64 - width));
            self.emit(&[0x4c, 0x21, 0xd0]); // and rax, r10
        }
        Ok(())
    }

    fn cast_signed(&mut self, source: Ty, target: Ty, checked: bool) -> Result<(), String> {
        let source_bits = source.integer_bits().ok_or("invalid amd64 cast source")?;
        let bits = target.integer_bits().ok_or("invalid amd64 cast target")?;
        if matches!(source, Ty::Signed(_)) {
            self.sign_extend(0, 0, source_bits);
            if checked && matches!(target, Ty::Signed(_)) {
                self.check_signed_width(bits);
            } else if checked {
                self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
                self.trap_if(0x88); // js
                self.check_width(target);
            }
        } else if checked {
            self.number_in_r10((1_u64 << (bits - 1)) - 1);
            self.emit(&[0x4c, 0x39, 0xd0]); // cmp rax, r10
            self.trap_if(0x87); // ja
        }
        self.truncate(bits);
        Ok(())
    }

    fn signed_binary(&mut self, op: Binary, bits: u8, checked: bool) -> Result<(), String> {
        self.sign_extend(1, 1, bits);
        self.sign_extend(0, 0, bits);
        match op {
            Binary::Add | Binary::Subtract | Binary::Multiply => {
                self.emit(match op {
                    Binary::Add => &[0x48, 0x01, 0xc8], // add rax, rcx
                    Binary::Subtract => &[0x48, 0x29, 0xc1, 0x48, 0x89, 0xc8], // sub rcx, rax; mov rax, rcx
                    _ => &[0x48, 0x0f, 0xaf, 0xc1],                            // imul rax, rcx
                });
                if checked && bits == 64 {
                    self.trap_if(0x80); // jo
                }
            }
            Binary::Divide | Binary::Modulo => self.signed_division(op, bits, checked)?,
            _ => {
                let condition = match op {
                    Binary::Equal => 0x94,
                    Binary::NotEqual => 0x95,
                    Binary::Less => 0x9c,
                    Binary::LessEqual => 0x9e,
                    Binary::Greater => 0x9f,
                    Binary::GreaterEqual => 0x9d,
                    _ => return Err(format!("amd64 signed operation {op:?} is {SCOPE}")),
                };
                self.emit(&[0x48, 0x39, 0xc1, 0x0f, condition, 0xc0, 0x0f, 0xb6, 0xc0]);
                return Ok(());
            }
        }
        if checked {
            self.check_signed_width(bits);
        }
        self.truncate(bits);
        Ok(())
    }

    fn signed_division(&mut self, op: Binary, bits: u8, checked: bool) -> Result<(), String> {
        self.emit(&[0x48, 0x91, 0x48, 0x85, 0xc9]); // xchg rax, rcx; test rcx, rcx
        self.trap_if(0x84); // division by zero
        let mut exceptional_done = None;
        if bits == 64 {
            self.emit(&[0x48, 0x83, 0xf9, 0xff]); // cmp rcx, -1
            let other_divisor = self.branch(&[0x0f, 0x85]);
            self.number_in_r10(1_u64 << 63);
            self.emit(&[0x4c, 0x39, 0xd0]); // cmp rax, INT64_MIN
            if op == Binary::Divide && checked {
                self.trap_if(0x84);
            } else {
                let other_dividend = self.branch(&[0x0f, 0x85]);
                if op == Binary::Modulo {
                    self.emit(&[0x31, 0xc0]); // zero remainder even when idiv would fault
                }
                exceptional_done = Some(self.branch(&[0xe9]));
                self.here(other_dividend)?;
            }
            self.here(other_divisor)?;
        }
        self.emit(&[0x48, 0x99, 0x48, 0xf7, 0xf9]); // cqo; idiv rcx
        // Make a negative x86 remainder Euclidean and adjust the quotient.
        self.emit(&[0x48, 0x85, 0xd2]); // test rdx, rdx
        let nonnegative_remainder = self.branch(&[0x0f, 0x89]);
        self.emit(&[0x48, 0x85, 0xc9]); // test rcx, rcx
        let negative_divisor = self.branch(&[0x0f, 0x88]);
        self.emit(&[0x48, 0x01, 0xca, 0x48, 0xff, 0xc8]); // add rdx, rcx; dec rax
        let adjusted = self.branch(&[0xe9]);
        self.here(negative_divisor)?;
        self.emit(&[0x48, 0x29, 0xca, 0x48, 0xff, 0xc0]); // sub rdx, rcx; inc rax
        self.here(adjusted)?;
        self.here(nonnegative_remainder)?;
        if op == Binary::Modulo {
            self.emit(&[0x48, 0x89, 0xd0]); // mov rax, rdx
        }
        if let Some(site) = exceptional_done {
            self.here(site)?;
        }
        Ok(())
    }

    fn pack(
        &mut self,
        ty: Ty,
        tag: Option<u64>,
        fields: &[(usize, Expr)],
        depth: usize,
    ) -> Result<(), String> {
        let words = ty.words();
        let extent = 16 * words.div_ceil(2);
        self.adjust_stack(0xec, extent);
        self.number(tag.unwrap_or(0));
        self.stack_word(0x89, 0, 0);
        if words > 1 {
            self.emit(&[0x31, 0xc0]); // xor eax, eax
            for word in 1..words {
                self.stack_word(0x89, 0, word);
            }
        }
        self.pack_fields(words, fields, depth)?;
        for (word, &register) in VALUE_REGISTERS[..words].iter().enumerate() {
            self.stack_word(0x8b, register, word);
        }
        self.adjust_stack(0xc4, extent);
        Ok(())
    }

    fn match_tag(
        &mut self,
        value: &Expr,
        arms: &[TagArm],
        depth: usize,
        tail: Tail,
    ) -> Result<(), String> {
        let extent = if indirect_type(value.ty) {
            let extent = self.indirect_temporary(value, depth)?;
            self.stack_word(0x8b, 0, 0); // Load the tag from the retained scrutinee.
            extent
        } else {
            self.value(value, depth)?;
            0
        };
        let mut done = Vec::with_capacity(arms.len());
        for arm in arms {
            self.number_in_r10(arm.tag);
            self.emit(&[0x4c, 0x39, 0xd0]); // cmp rax, r10
            let next = self.branch(&[0x0f, 0x85]); // jne
            for &(local, word) in &arm.bindings {
                let (offset, ty) = self.local(local)?;
                if word == 0 || word + ty.words() > value.ty.words() || !self.value_type(ty) {
                    return Err(format!("amd64 tag binding is {SCOPE}"));
                }
                for lane in 0..ty.words() {
                    let register = if extent == 0 {
                        VALUE_REGISTERS[word + lane]
                    } else {
                        self.stack_word(0x8b, 0, word + lane);
                        0
                    };
                    self.frame_word(0x89, register, offset + 8 * lane as i32);
                }
            }
            // Only the selected arm moves its payload. Release the scrutinee
            // scratch so a wide arm can fill its own caller-reserved result.
            self.adjust_stack(0xc4, extent);
            self.block_with_tail(&arm.body, depth, tail)?;
            done.push(self.branch(&[0xe9]));
            self.here(next)?;
        }
        self.emit(&[0x0f, 0x0b]); // ud2 for an unexpected tag
        for site in done {
            self.here(site)?;
        }
        Ok(())
    }

    fn match_frame_result(
        &mut self,
        value: &Expr,
        success: usize,
        success_body: &Block,
        error_body: &Block,
        depth: usize,
        tail: Tail,
    ) -> Result<(), String> {
        // The checked legacy FrameResult has a tag in RAX and a success
        // payload in RDX. Its sole error variant binds no payload.
        self.value(value, depth)?;
        self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
        let error = self.branch(&[0x0f, 0x85]); // jne
        let (slot, _) = self.local(success)?;
        self.frame_word(0x89, 2, slot);
        self.block_with_tail(success_body, depth, tail)?;
        let done = self.branch(&[0xe9]);
        self.here(error)?;
        self.block_with_tail(error_body, depth, tail)?;
        self.here(done)
    }

    // After checking the element count, RAX is the index and RCX the view base.
    fn checked_index(&mut self, base: &Expr, index: &Expr, depth: usize) -> Result<(), String> {
        self.view_access(base, depth, false)?;
        self.save();
        self.emit(&[0x48, 0x89, 0xd0]); // mov rax, rdx (bound)
        self.save();
        self.scalar(index, depth)?;
        self.restore(0x5a); // rdx = bound
        self.restore(0x59); // rcx = base
        self.emit(&[0x48, 0x39, 0xd0]); // cmp rax, rdx
        self.trap_if(0x83); // jae
        Ok(())
    }

    fn indexed_record_address(&mut self, width: usize) {
        self.emit(&[0x48, 0x6b, 0xc0, width as u8]); // imul rax, rax, stride
        self.emit(&[0x4c, 0x8d, 0x14, 0x01]); // lea r10, [rcx + rax]
    }

    fn store(
        &mut self,
        base: &Expr,
        index: &Expr,
        value: &Expr,
        depth: usize,
    ) -> Result<(), String> {
        let width = sequence_width(base.ty).ok_or("invalid amd64 stored element")?;
        self.view_access(base, depth, true)?;
        self.save();
        self.emit(&[0x48, 0x89, 0xd0]); // mov rax, rdx
        self.save();
        self.scalar(index, depth)?;
        self.save();
        if let Some(Element::Record { words, .. }) = sequence_element(base.ty) {
            if indirect_type(value.ty) {
                let extent = self.indirect_temporary(value, depth)?;
                let slots = extent / 8;
                self.stack_word(0x8b, 0, slots + 1); // index
                self.stack_word(0x8b, 2, slots + 3); // bound
                self.stack_word(0x8b, 1, slots + 5); // base
                self.emit(&[0x48, 0x39, 0xd0]); // cmp rax, rdx
                self.trap_if(0x83); // jae
                self.indexed_record_address(width);
                for word in 0..usize::from(words) {
                    self.stack_word(0x8b, 0, word);
                    self.record_word(0x89, 0, word);
                }
                self.adjust_stack(0xc4, extent + 48);
                return Ok(());
            }
            self.value(value, depth)?;
            // Keep all result words live while restoring the view and index.
            self.emit(&[0x48, 0x83, 0xc4, 8, 0x41, 0x58]); // discard pad; pop r8 (index)
            self.emit(&[0x48, 0x83, 0xc4, 8, 0x41, 0x59]); // discard pad; pop r9 (length)
            self.emit(&[0x48, 0x83, 0xc4, 8, 0x41, 0x5a]); // discard pad; pop r10 (base)
            self.emit(&[0x4d, 0x39, 0xc8]); // cmp r8, r9
            self.trap_if(0x83); // jae
            self.emit(&[0x4d, 0x6b, 0xc0, width as u8]); // imul r8, r8, stride
            self.emit(&[0x4d, 0x01, 0xc2]); // add r10, r8
            for (word, &register) in VALUE_REGISTERS[..usize::from(words)].iter().enumerate() {
                self.record_word(0x89, register, word);
            }
            return Ok(());
        }
        self.scalar(value, depth)?;
        self.restore(0x59); // rcx = index
        self.restore(0x5a); // rdx = bound
        self.restore(0x5e); // rsi = base
        self.emit(&[0x48, 0x39, 0xd1]); // cmp rcx, rdx
        self.trap_if(0x83); // jae
        self.emit_store_opcode(width);
        self.emit(&[0x04, 0x0e | ((width.trailing_zeros() as u8) << 6)]); // [rsi + rcx * width]
        Ok(())
    }

    fn number_in_r10(&mut self, value: u64) {
        self.emit(&[0x49, 0xba]);
        self.emit(&value.to_le_bytes());
    }

    fn check_width(&mut self, ty: Ty) {
        if let Ty::Unsigned(width @ (8 | 16 | 32)) = ty {
            self.number_in_r10(u64::MAX >> (64 - width));
            self.emit(&[0x4c, 0x39, 0xd0]); // cmp rax, r10
            self.trap_if(0x87); // ja
        }
    }

    // Linux imports use byte counts. A Truss sequence view uses element counts.
    fn view(&mut self, expr: &Expr, depth: usize) -> Result<(), String> {
        if expr.ty != Ty::ByteRegion && expr.ty.sequence_element() != Some(Element::Unsigned(8)) {
            return Err(format!("amd64 host byte view is {SCOPE}"));
        }
        let mutable = matches!(expr.ty, Ty::Slice { mutable: true, .. });
        self.view_access(expr, depth, mutable)
    }

    // A view leaves its address in RAX and its element count in RDX.
    fn view_access(&mut self, expr: &Expr, depth: usize, mutable: bool) -> Result<(), String> {
        self.limit(depth)?;
        let width = sequence_width(expr.ty).ok_or_else(|| format!("amd64 sequence is {SCOPE}"))?;
        if mutable && expr.ty.borrow_mutability() == Some(false) {
            return Err("cannot lower an amd64 mutable view of readonly storage".into());
        }
        match &expr.kind {
            ExprKind::Borrow(inner) => self.view_access(inner, depth + 1, mutable),
            ExprKind::Call {
                callee: Callee::Function(id),
                args,
            } if expr.borrowed_argument.is_some() => self.local_call(*id, args, depth + 1, false),
            ExprKind::Array(values)
                if !mutable
                    && matches!(
                        expr.ty.sequence_element(),
                        Some(Element::Unsigned(_) | Element::Signed(_))
                    )
                    && values.len() <= MAX_INLINE_LITERAL / width
                    && values
                        .iter()
                        .all(|item| matches!(item.kind, ExprKind::Number(_))) =>
            {
                // Read-only literals live in the RX segment, skipped at runtime.
                let mut bytes = Vec::with_capacity(values.len() * width);
                for item in values {
                    let ExprKind::Number(value) = item.kind else {
                        return Err(format!("amd64 inline sequence initializer is {SCOPE}"));
                    };
                    bytes.extend_from_slice(&value.to_le_bytes()[..width]);
                }
                self.emit(&[0x48, 0x8d, 0x05, 5, 0, 0, 0]); // lea rax, [rip + 5]
                self.emit(&[0xe9]); // jmp over data
                self.emit(&(bytes.len() as u32).to_le_bytes());
                self.emit(&bytes);
                self.emit(&[0xba]); // mov edx, element count
                self.emit(&(values.len() as u32).to_le_bytes());
                Ok(())
            }
            ExprKind::Array(_) | ExprKind::RepeatArray(_) if !mutable => {
                let Ty::Array { len, .. } = expr.ty else {
                    return Err("invalid amd64 temporary array type".into());
                };
                let bytes = len
                    .checked_mul(width)
                    .ok_or("invalid amd64 temporary array extent")?;
                let slot = self.reserve_frame(bytes.max(1))?;
                self.array(slot, len, width, expr, depth + 1)?;
                self.frame_word(0x8d, 0, slot); // lea rax, [rbp + disp32]
                self.emit(&[0xba]); // mov edx, element count
                self.emit(&(len as u32).to_le_bytes());
                Ok(())
            }
            ExprKind::Local(index) => {
                let (offset, ty) = self.local(*index)?;
                match ty {
                    Ty::Array { len, .. } => {
                        self.frame_word(0x8d, 0, offset); // lea rax, [rbp + disp32]
                        self.emit(&[0xba]); // mov edx, imm32
                        self.emit(&(len as u32).to_le_bytes());
                        Ok(())
                    }
                    _ if sequence_view(ty)
                        || ty == Ty::ByteRegion
                        || matches!(ty, Ty::Storage { .. }) =>
                    {
                        self.frame_word(0x8b, 0, offset);
                        self.frame_word(0x8b, 2, offset + 8);
                        Ok(())
                    }
                    _ => Err(format!("amd64 local sequence view is {SCOPE}")),
                }
            }
            ExprKind::ReadBorrowedField { local, offset }
                if !mutable && matches!(expr.ty, Ty::Slice { mutable: false, .. }) =>
            {
                // The checked field is a live Storage owner. Its readable
                // slice uses base and initialized count, excluding capacity.
                self.record_address(*local, *offset, expr.ty.words())?;
                self.record_word(0x8b, 0, 0);
                self.record_word(0x8b, 2, 1);
                Ok(())
            }
            ExprKind::RecordArray { local, offset, len } => {
                let (_, ty) = self.local(*local)?;
                if mutable && ty.borrow_mutability() == Some(false) {
                    return Err("cannot lower a mutable amd64 view of a readonly field".into());
                }
                let words = len
                    .checked_mul(width)
                    .ok_or("invalid amd64 inline array extent")?
                    .div_ceil(8);
                self.record_address(*local, *offset, words)?;
                self.emit(&[0x4c, 0x89, 0xd0]); // mov rax, r10
                self.emit(&[0xba]); // mov edx, element count
                self.emit(&(*len as u32).to_le_bytes());
                Ok(())
            }
            ExprKind::Subslice { base, start, end } => {
                self.view_access(base, depth + 1, mutable)?;
                self.save();
                self.emit(&[0x48, 0x89, 0xd0]);
                self.save();
                self.scalar(start, depth + 1)?;
                self.save();
                self.scalar(end, depth + 1)?;
                self.restore(0x59); // rcx = start
                self.restore(0x5a); // rdx = original length
                self.restore(0x5e); // rsi = original pointer
                self.emit(&[0x48, 0x39, 0xd0]); // end <= length
                self.trap_if(0x87);
                self.emit(&[0x48, 0x39, 0xc8]); // start <= end
                self.trap_if(0x82);
                self.emit(&[
                    0x48, 0x89, 0xc2, // mov rdx, rax
                    0x48, 0x29, 0xca, // sub rdx, rcx
                ]);
                if width > 8 {
                    self.emit(&[0x48, 0x6b, 0xc9, width as u8]); // imul rcx, rcx, stride
                    self.emit(&[0x48, 0x8d, 0x04, 0x0e]); // lea rax, [rsi + rcx]
                } else {
                    self.emit(&[
                        0x48,
                        0x8d,
                        0x04,
                        0x0e | ((width.trailing_zeros() as u8) << 6),
                    ]);
                }
                Ok(())
            }
            _ => Err(format!("amd64 sequence view is {SCOPE}")),
        }
    }

    // Record that the lowering of a source site ends here.
    fn site(&mut self, source: CallSite) {
        self.sites.push(Site { function: self.function, source, end: self.text.len() });
    }

    fn call(&mut self, callee: Callee, args: &[Expr], depth: usize) -> Result<(), String> {
        self.lower_call(callee, args, depth)?;
        self.site(CallSite::call(callee, args));
        Ok(())
    }

    fn lower_call(&mut self, callee: Callee, args: &[Expr], depth: usize) -> Result<(), String> {
        if self.linkage == Linkage::Tls
            && matches!(callee, Callee::External(Import::BindUnix | Import::SocketConnectUnix))
        {
            // The physical bind/connect thunks also serve the Unix socket ABI.
            // Reject that logical alias before checking the emitted call slots.
            return Err("Linux TLS engine profile requires IP socket addresses".into());
        }
        if self.linkage == Linkage::Darwin
            && let Callee::External(import) = callee
            && !matches!(import, Import::MemoryMap | Import::MemoryUnmap)
        {
            return self.darwin_external_call(import, args, depth);
        }
        match (callee, args) {
            (Callee::Function(id), args) => self.local_call(id, args, depth, false)?,
            (Callee::External(Import::LinuxSqliteVersion), []) => {
                if self.linkage != Linkage::SqliteVersion {
                    return Err(SQLITE_VERSION_REQUIRES_DYNAMIC.into());
                }
                self.linked_call(CallTarget::SqliteVersion);
                self.truncate(32); // Normalize the C int result to the checked UInt32 carrier.
            }
            (
                Callee::External(
                    binding @ (Import::WallClockSeconds
                    | Import::ProcessTerminationPending
                    | Import::ProcessBlockTermination
                    | Import::PipeCreate
                    | Import::ProcessFork
                    | Import::ProcessIdentity
                    | Import::ProcessParent
                    | Import::LinuxUnixSocket),
                ),
                [],
            ) => {
                let host = match binding {
                    Import::WallClockSeconds => Syscall::ClockRealtime,
                    Import::ProcessTerminationPending => Syscall::TerminationPending,
                    Import::PipeCreate => Syscall::PipeCreate,
                    Import::ProcessFork => Syscall::ProcessFork,
                    Import::ProcessIdentity => Syscall::ProcessIdentity,
                    Import::ProcessParent => Syscall::ProcessParent,
                    Import::LinuxUnixSocket => Syscall::UnixSocket,
                    _ => Syscall::BlockTermination,
                };
                self.linked_call(CallTarget::Host(host));
            }
            (
                Callee::External(
                    binding @ (Import::ClockMonotonic
                    | Import::SignalTakePending
                    | Import::LinuxProcessPause
                    | Import::LinuxUdpSocket),
                ),
                [value],
            ) => {
                self.scalar(value, depth)?;
                self.emit(&[0x48, 0x89, 0xc7]); // mov rdi, rax
                let host = match binding {
                    Import::ClockMonotonic => Syscall::ClockMonotonic,
                    Import::SignalTakePending => Syscall::SignalTakePending,
                    Import::LinuxUdpSocket => Syscall::UdpSocket,
                    _ => Syscall::ProcessPause,
                };
                self.linked_call(CallTarget::Host(host));
            }
            (
                Callee::External(
                    binding @ (Import::SignalMask
                    | Import::ProcessWait
                    | Import::ProcessTerminate
                    | Import::Listen),
                ),
                [first, second],
            ) => {
                self.scalar(first, depth)?;
                self.save();
                self.scalar(second, depth)?;
                self.emit(&[0x48, 0x89, 0xc6]); // mov rsi, rax
                self.restore(0x5f); // rdi = signal mask, child PID, or socket
                let host = match binding {
                    Import::SignalMask => Syscall::SignalMask,
                    Import::ProcessWait => Syscall::ProcessWait,
                    Import::Listen => Syscall::SocketListen,
                    _ => Syscall::ProcessTerminate,
                };
                self.linked_call(CallTarget::Host(host));
            }
            (
                Callee::External(binding @ (Import::Socket | Import::SocketPoll)),
                [first, second, third],
            ) => {
                self.scalar(first, depth)?;
                self.save();
                self.scalar(second, depth)?;
                self.save();
                self.scalar(third, depth)?;
                self.emit(&[0x48, 0x89, 0xc2]); // mov rdx, rax
                self.restore(0x5e); // rsi = socket kind or interest
                self.restore(0x5f); // rdi = socket family or descriptor
                let host = if binding == Import::Socket {
                    Syscall::TcpSocket
                } else {
                    Syscall::SocketPoll
                };
                self.linked_call(CallTarget::Host(host));
            }
            (Callee::External(Import::LinuxPollBatch), [rows, milliseconds]) => {
                self.save_path(rows, depth)?; // Save the counted mutable view.
                self.scalar(milliseconds, depth)?;
                self.emit(&[0x48, 0x89, 0xc2]); // mov rdx, rax (milliseconds)
                self.restore(0x5e); // rsi = rows extent
                self.restore(0x5f); // rdi = rows base
                self.linked_call(CallTarget::Host(Syscall::PollBatch));
            }
            (Callee::External(binding), args) if self.linkage.allows_foreign(binding) => {
                self.scoped_foreign_call(binding, args, depth)?;
            }
            (Callee::External(Import::ProcessArgc), []) => {
                self.linked_call(CallTarget::Host(Syscall::ArgumentCount));
            }
            (Callee::External(Import::ProcessImageUuid), [output]) => {
                self.view(output, depth)?;
                self.emit(&[
                    0x48, 0x89, 0xc7, // mov rdi, rax (destination)
                    0x48, 0x89, 0xd6, // mov rsi, rdx (extent)
                ]);
                self.linked_call(CallTarget::Host(Syscall::ImageIdentity));
            }
            (Callee::External(Import::ProcessCopyArg), [index, output]) => {
                self.scalar(index, depth)?;
                self.save();
                self.view(output, depth)?;
                self.emit(&[0x48, 0x89, 0xc6]); // mov rsi, rax (RDX holds extent)
                self.restore(0x5f); // rdi = index
                self.linked_call(CallTarget::Host(Syscall::CopyArgument));
            }
            (Callee::External(Import::LinuxProcessRun), [path, arguments]) => {
                self.save_path(path, depth)?;
                self.view(arguments, depth)?;
                self.emit(&[
                    0x48, 0x89, 0xd1, // mov rcx, rdx (packed argument extent)
                    0x48, 0x89, 0xc2, // mov rdx, rax (packed argument bytes)
                ]);
                self.restore(0x5e); // rsi = path extent
                self.restore(0x5f); // rdi = path
                self.linked_call(CallTarget::Host(Syscall::RunProcess));
            }
            (Callee::External(Import::LinuxSubprocessReplace), [path, arguments, environment]) => {
                self.save_path(path, depth)?;
                self.save_path(arguments, depth)?;
                self.view(environment, depth)?;
                self.emit(&[
                    0x49, 0x89, 0xc0, // mov r8, rax (environment)
                    0x49, 0x89, 0xd1, // mov r9, rdx (environment extent)
                ]);
                self.restore(0x59); // rcx = argument extent
                self.restore(0x5a); // rdx = arguments
                self.restore(0x5e); // rsi = path extent
                self.restore(0x5f); // rdi = path
                self.linked_call(CallTarget::Host(Syscall::SubprocessReplace));
            }
            (
                Callee::External(Import::LinuxSubprocessSpawnStdio),
                [path, arguments, environment, child_routes],
            ) => {
                self.save_path(path, depth)?;
                self.save_path(arguments, depth)?;
                self.save_path(environment, depth)?;
                self.scalar(child_routes, depth)?;
                self.emit(&[
                    0x49, 0x89, 0xc2, // mov r10, rax (borrowed child pipe fds)
                    0x48, 0x83, 0xc4, 8, 0x41, 0x59, // pop r9 from padded slot (env extent)
                    0x48, 0x83, 0xc4, 8, 0x41, 0x58, // pop r8 from padded slot (env)
                ]);
                self.restore(0x59); // rcx = argument extent
                self.restore(0x5a); // rdx = arguments
                self.restore(0x5e); // rsi = path extent
                self.restore(0x5f); // rdi = path
                self.linked_call(CallTarget::Host(Syscall::SubprocessSpawnStdio));
            }
            (Callee::External(Import::MemoryMap), [extent]) => {
                self.scalar(extent, depth)?;
                self.emit(&[0x48, 0x89, 0xc7]); // mov rdi, rax
                self.linked_call(CallTarget::Host(Syscall::Map));
            }
            (Callee::External(Import::MemoryUnmap), [owner]) => {
                self.value(owner, depth)?;
                self.emit(&[
                    0x48, 0x89, 0xc7, // mov rdi, rax (owned base)
                    0x48, 0x89, 0xd6, // mov rsi, rdx (owned extent)
                ]);
                self.linked_call(CallTarget::Host(Syscall::Unmap));
            }
            (Callee::External(Import::OpenChecked), [path, access, mode]) => {
                self.open_path(path, access, mode, depth)?
            }
            (
                Callee::External(
                    binding @ (Import::RegularFileLength
                    | Import::Close
                    | Import::FileSync
                    | Import::Accept
                    | Import::SetSocketReuse
                    | Import::SetIpv6Only
                    | Import::SocketShutdownWrite),
                ),
                [fd],
            ) => {
                self.scalar(fd, depth)?;
                self.emit(&[0x48, 0x89, 0xc7]); // mov rdi, rax
                let host = match binding {
                    Import::Close => Syscall::Close,
                    Import::FileSync => Syscall::FileSync,
                    Import::Accept => Syscall::SocketAccept,
                    Import::SetSocketReuse => Syscall::SocketReuse,
                    Import::SetIpv6Only => Syscall::SocketIpv6Only,
                    Import::SocketShutdownWrite => Syscall::SocketShutdown,
                    _ => Syscall::RegularLength,
                };
                self.linked_call(CallTarget::Host(host));
            }
            (
                Callee::External(binding @ (Import::FileResize | Import::Fchmod)),
                [fd, extent_or_mode],
            ) => {
                self.scalar(fd, depth)?;
                self.save();
                self.scalar(extent_or_mode, depth)?;
                self.emit(&[0x48, 0x89, 0xc6]); // mov rsi, rax
                self.restore(0x5f); // rdi = descriptor
                self.linked_call(CallTarget::Host(if binding == Import::FileResize {
                    Syscall::FileResize
                } else {
                    Syscall::FileMode
                }));
            }
            (
                Callee::External(
                    binding
                    @ (Import::FileReadAt | Import::FileWriteAt | Import::LinuxStableReadAt),
                ),
                [fd, buffer, offset],
            ) => {
                self.scalar(fd, depth)?;
                self.save();
                self.view(buffer, depth)?;
                self.save();
                self.emit(&[0x48, 0x89, 0xd0]); // mov rax, rdx (extent)
                self.save();
                self.scalar(offset, depth)?;
                self.emit(&[0x49, 0x89, 0xc2]); // mov r10, rax
                self.restore(0x5a); // rdx = extent
                self.restore(0x5e); // rsi = output
                self.restore(0x5f); // rdi = descriptor
                let host = match binding {
                    Import::FileReadAt => Syscall::ReadAt,
                    Import::FileWriteAt => Syscall::WriteAt,
                    _ => Syscall::StableReadAt,
                };
                self.linked_call(CallTarget::Host(host));
            }
            (
                Callee::External(
                    binding @ (Import::Read
                    | Import::Write
                    | Import::LinuxGetdents64
                    | Import::LinuxPipeWrite
                    | Import::StoreUnlinkAt
                    | Import::BindIpv4
                    | Import::BindIpv6
                    | Import::BindUnix
                    | Import::SocketConnect
                    | Import::SocketConnectIpv6
                    | Import::SocketConnectUnix
                    | Import::GetSocketNameIpv4
                    | Import::GetSocketNameIpv6
                    | Import::SocketPendingError
                    | Import::Recv
                    | Import::SendNoSignal),
                ),
                [fd, bytes],
            ) => {
                self.scalar(fd, depth)?;
                self.save();
                self.view(bytes, depth)?;
                self.emit(&[0x48, 0x89, 0xc6]); // mov rsi, rax
                self.restore(0x5f); // rdi = fd
                let required = binding
                    .socket_address_extent()
                    .or_else(|| (binding == Import::SocketPendingError).then_some(4));
                if let Some(extent) = required {
                    self.emit(&[0x48, 0x81, 0xfa]); // cmp rdx, exact projected extent
                    self.emit(&(extent as u32).to_le_bytes());
                    self.trap_if(0x85); // jne
                }
                let standard = matches!(fd.kind, ExprKind::Number(0..=2));
                let host = match (binding, standard) {
                    (Import::Read, true) => Syscall::Read,
                    (Import::Write, true) => Syscall::Write,
                    (Import::Read, false) => Syscall::ReadDescriptor,
                    (Import::Write, false) => Syscall::WriteDescriptor,
                    (Import::LinuxGetdents64, _) => Syscall::DirectoryBatch,
                    (Import::LinuxPipeWrite, _) => Syscall::PipeWrite,
                    (Import::StoreUnlinkAt, _) => Syscall::RootedUnlink,
                    (Import::BindIpv4 | Import::BindIpv6 | Import::BindUnix, _) => {
                        Syscall::SocketBind
                    }
                    (
                        Import::SocketConnect
                        | Import::SocketConnectIpv6
                        | Import::SocketConnectUnix,
                        _,
                    ) => Syscall::SocketConnect,
                    (Import::GetSocketNameIpv4 | Import::GetSocketNameIpv6, _) => {
                        Syscall::SocketName
                    }
                    (Import::SocketPendingError, _) => Syscall::SocketError,
                    (Import::Recv, _) => Syscall::SocketReceive,
                    (Import::SendNoSignal, _) => Syscall::SocketSend,
                    _ => unreachable!(),
                };
                self.linked_call(CallTarget::Host(host));
            }
            (
                Callee::External(binding @ (Import::LinuxUdpSendTo | Import::LinuxUdpRecvMsg)),
                [descriptor, payload, address],
            ) => {
                self.scalar(descriptor, depth)?;
                self.save();
                self.save_path(payload, depth)?;
                self.view(address, depth)?;
                self.emit(&[
                    0x49, 0x89, 0xd0, // mov r8, rdx (address extent)
                    0x48, 0x89, 0xc1, // mov rcx, rax (address)
                ]);
                self.restore(0x5a); // rdx = payload extent
                self.restore(0x5e); // rsi = payload
                self.restore(0x5f); // rdi = descriptor
                let host = if binding == Import::LinuxUdpSendTo {
                    Syscall::UdpSendTo
                } else {
                    Syscall::UdpReceive
                };
                self.linked_call(CallTarget::Host(host));
            }
            (Callee::External(Import::StoreOpenAt), [directory, path, flags, mode]) => {
                self.scalar(directory, depth)?;
                self.save();
                self.save_path(path, depth)?;
                self.scalar(flags, depth)?;
                self.save();
                self.scalar(mode, depth)?;
                self.emit(&[0x41, 0x89, 0xc0]); // mov r8d, eax (mode)
                self.restore(0x59); // rcx = flags
                self.restore(0x5a); // rdx = path extent
                self.restore(0x5e); // rsi = path
                self.restore(0x5f); // rdi = directory descriptor
                self.linked_call(CallTarget::Host(Syscall::RootedOpen));
            }
            (Callee::External(Import::StoreRenameAt), [directory, old_path, new_path]) => {
                self.scalar(directory, depth)?;
                self.save();
                self.save_path(old_path, depth)?;
                self.view(new_path, depth)?;
                self.emit(&[
                    0x49, 0x89, 0xd0, // mov r8, rdx (new path extent)
                    0x48, 0x89, 0xc1, // mov rcx, rax (new path)
                ]);
                self.restore(0x5a); // rdx = old path extent
                self.restore(0x5e); // rsi = old path
                self.restore(0x5f); // rdi = directory descriptor
                self.linked_call(CallTarget::Host(Syscall::RootedRename));
            }
            (Callee::External(binding @ (Import::Entropy | Import::LinuxEnvFind)), [bytes]) => {
                self.view(bytes, depth)?;
                self.emit(&[
                    0x48, 0x89, 0xc7, // mov rdi, rax (buffer)
                    0x48, 0x89, 0xd6, // mov rsi, rdx (extent)
                ]);
                let host = if binding == Import::LinuxEnvFind {
                    Syscall::EnvFind
                } else {
                    Syscall::Entropy
                };
                self.linked_call(CallTarget::Host(host));
            }
            (Callee::External(Import::EnvValueByte), [value, index]) => {
                self.scalar(value, depth)?;
                self.save();
                self.scalar(index, depth)?;
                self.emit(&[0x48, 0x89, 0xc6]); // mov rsi, rax (index)
                self.restore(0x5f); // rdi = value pointer
                self.linked_call(CallTarget::Host(Syscall::EnvValueByte));
            }
            (Callee::External(Import::StoreDescriptorPath), [descriptor, output]) => {
                self.scalar(descriptor, depth)?;
                self.save();
                self.view(output, depth)?;
                self.emit(&[0x48, 0x89, 0xc6]); // mov rsi, rax (RDX holds extent)
                self.restore(0x5f); // rdi = descriptor
                self.linked_call(CallTarget::Host(Syscall::StoreDescriptorPath));
            }
            (Callee::External(Import::MkdirChecked), [path, mode]) => {
                self.save_path(path, depth)?;
                self.scalar(mode, depth)?;
                self.emit(&[0x48, 0x89, 0xc6]); // mov rsi, rax (mode)
                self.restore(0x5a); // rdx = extent
                self.restore(0x5f); // rdi = path
                self.linked_call(CallTarget::Host(Syscall::MakeDirectory));
            }
            (Callee::External(Import::UnlinkChecked), [path]) => {
                self.view(path, depth)?;
                self.emit(&[0x48, 0x89, 0xc7]); // mov rdi, rax (RDX holds extent)
                self.linked_call(CallTarget::Host(Syscall::UnlinkPath));
            }
            (Callee::External(Import::RenameChecked), [source, destination]) => {
                self.save_path(source, depth)?;
                self.view(destination, depth)?;
                self.emit(&[
                    0x48, 0x89, 0xd1, // mov rcx, rdx (destination extent)
                    0x48, 0x89, 0xc2, // mov rdx, rax (destination path)
                ]);
                self.restore(0x5e); // rsi = source extent
                self.restore(0x5f); // rdi = source path
                self.linked_call(CallTarget::Host(Syscall::RenamePath));
            }
            (Callee::WriteByte | Callee::WriteErrorByte, [byte]) if self.linkage == Linkage::Darwin => {
                // Buffered standard output and an unbuffered error byte, as
                // on ARM64 macOS. The adapter traps when the stream fails.
                self.scalar(byte, depth)?;
                self.emit(&[0x48, 0x89, 0xc7]); // mov rdi, rax
                self.linked_call(CallTarget::Adapter(if callee == Callee::WriteByte {
                    "byte_write"
                } else {
                    "byte_write_error"
                }));
                self.emit(&[0x31, 0xc0]);
            }
            (Callee::ReadByte, []) if self.linkage == Linkage::Darwin => {
                self.linked_call(CallTarget::Adapter("byte_read"));
            }
            (Callee::WriteByte | Callee::WriteErrorByte, [byte]) => {
                self.scalar(byte, depth)?;
                self.emit(&[
                    0x48,
                    0x83,
                    0xec,
                    16, // sub rsp, 16
                    0x88,
                    0x04,
                    0x24, // mov [rsp], al
                    0x48,
                    0x89,
                    0xe6, // mov rsi, rsp
                    0xba,
                    1,
                    0,
                    0,
                    0, // mov edx, 1
                    0xbf,
                    if callee == Callee::WriteByte { 1 } else { 2 },
                    0,
                    0,
                    0, // mov edi, descriptor
                ]);
                self.linked_call(CallTarget::Host(Syscall::Write));
                self.emit(&[0x48, 0x83, 0xc4, 16, 0x31, 0xc0]);
            }
            _ => return Err(format!("amd64 call {callee:?} is {SCOPE}")),
        }
        Ok(())
    }

    fn save_path(&mut self, path: &Expr, depth: usize) -> Result<(), String> {
        self.view(path, depth)?;
        self.save();
        self.emit(&[0x48, 0x89, 0xd0]); // mov rax, rdx (extent)
        self.save();
        Ok(())
    }

    fn open_path(
        &mut self,
        path: &Expr,
        access: &Expr,
        mode: &Expr,
        depth: usize,
    ) -> Result<(), String> {
        if matches!(
            (&access.kind, &mode.kind),
            (ExprKind::Number(0), ExprKind::Number(0))
        ) {
            self.view(path, depth)?;
            self.emit(&[0x48, 0x89, 0xc7]);
            self.linked_call(CallTarget::Host(Syscall::OpenRead));
            return Ok(());
        }
        if !matches!(access.kind, ExprKind::Number(_)) {
            self.save_path(path, depth)?;
            self.scalar(access, depth)?;
            self.save();
            self.scalar(mode, depth)?;
            self.emit(&[0x48, 0x89, 0xc1]); // mov rcx, rax (mode)
            self.restore(0x5e); // rsi = portable access
            self.restore(0x5a); // rdx = extent
            self.restore(0x5f); // rdi = path
            self.linked_call(CallTarget::Host(Syscall::OpenProfile));
            return Ok(());
        }
        const COMMON: u32 = 0x80000 | 0x800; // O_CLOEXEC | O_NONBLOCK
        const NOFOLLOW: u32 = 0x20000;
        const DIRECTORY: u32 = 0x10000;
        let flags = match access.kind {
            ExprKind::Number(16777220) => Some(COMMON), // The system resolver path may be a symlink.
            ExprKind::Number(0 | 16777476) => Some(COMMON | NOFOLLOW),
            ExprKind::Number(2 | 16777478) => Some(COMMON | NOFOLLOW | 2), // O_RDWR
            ExprKind::Number(16780038) => Some(COMMON | NOFOLLOW | 0xc2), // O_RDWR | O_CREAT | O_EXCL
            ExprKind::Number(17825792) => Some(COMMON | DIRECTORY),
            ExprKind::Number(17826048) => Some(COMMON | DIRECTORY | NOFOLLOW),
            ExprKind::Number(17825824) => None, // Checked exclusive directory profile.
            _ => {
                return Err(
                    "amd64 open_checked requires literal flags from the checked file profiles"
                        .into(),
                );
            }
        };
        self.save_path(path, depth)?;
        self.scalar(mode, depth)?;
        self.emit(&[0x48, 0x89, 0xc1]); // mov rcx, rax (mode)
        self.restore(0x5a); // rdx = extent
        self.restore(0x5f); // rdi = path
        if let Some(flags) = flags {
            self.emit(&[0xbe]); // mov esi, Linux flags
            self.emit(&flags.to_le_bytes());
            self.linked_call(CallTarget::Host(Syscall::OpenFile));
        } else {
            self.linked_call(CallTarget::Host(Syscall::OpenLockedDirectory));
        }
        Ok(())
    }

    fn local_call(
        &mut self,
        id: usize,
        args: &[Expr],
        depth: usize,
        indirect: bool,
    ) -> Result<(), String> {
        let function = self
            .program
            .functions
            .get(id)
            .ok_or("invalid amd64 function ID")?;
        if args.len() != function.parameters {
            return Err("invalid amd64 argument count".into());
        }
        let total = args.iter().map(|arg| arg.ty.words()).sum::<usize>();
        if total > MAX_CALL_WORDS
            || indirect != indirect_type(function.result)
            || args.iter().any(|arg| !self.parameter_type(arg.ty))
        {
            return Err(format!("amd64 call ABI for {} is {SCOPE}", function.name));
        }
        let hidden = usize::from(indirect);
        let extent = 16 * (total + hidden).div_ceil(2);
        self.adjust_stack(0xec, extent);
        let mut word = hidden;
        for arg in args {
            let words = arg.ty.words();
            if indirect_type(arg.ty) {
                let temporary = self.indirect_temporary(arg, depth)?;
                self.copy_stack_words(0, temporary / 8 + word, words);
                self.adjust_stack(0xc4, temporary);
            } else {
                self.value(arg, depth)?;
                for (offset, &register) in VALUE_REGISTERS[..words].iter().enumerate() {
                    self.stack_word(0x89, register, word + offset);
                }
            }
            word += words;
        }
        if indirect {
            // The destination starts immediately above the rounded argument
            // area, after all explicit argument expressions have run.
            self.emit(&[0x48, 0x8d, 0x84, 0x24]); // lea rax, [rsp + disp32]
            self.emit(&(extent as u32).to_le_bytes());
            self.stack_word(0x89, 0, 0);
        }
        self.linked_call(CallTarget::Local(id));
        self.adjust_stack(0xc4, extent);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Action, Inputs, Options, Target, check_source, package_build_directory};
    use std::{
        ffi::OsString,
        fs,
        path::{Path, PathBuf},
        time::{SystemTime, UNIX_EPOCH},
    };

    struct ProbePackage(PathBuf);

    impl ProbePackage {
        fn stage() -> Self {
            let nonce = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let root = std::env::temp_dir()
                .join(format!("truss-amd64-sqlite-{}-{nonce}", std::process::id()));
            let fixture =
                Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/linux-sqlite-dynamic");
            let contract = root.join("packages/test/linux-sqlite-dynamic/1.0.0");
            let provider = root.join("packages/test/linux-sqlite-dynamic/host/1.0.0");
            for (source, destination, files) in [
                (
                    fixture.clone(),
                    &root,
                    &[
                        "main.truss",
                        "package.truss",
                        "package.x86_64-unknown-linux-gnu.lock",
                    ][..],
                ),
                (
                    fixture.join("contract"),
                    &contract,
                    &["package.proof", "package.truss", "sqlite_probe.truss"][..],
                ),
                (
                    fixture.join("host"),
                    &provider,
                    &["package.proof", "package.truss", "sqlite_probe_host.truss"][..],
                ),
            ] {
                fs::create_dir_all(destination).unwrap();
                for file in files {
                    fs::copy(source.join(file), destination.join(file)).unwrap();
                }
            }
            Self(root)
        }

        fn check(&self) -> Program {
            let options = Options::parse(
                Action::Build,
                [
                    "--offline",
                    "--locked",
                    "--replay-only",
                    "--target",
                    Target::LinuxAmd64.name(),
                ]
                .into_iter()
                .map(OsString::from)
                .chain(std::iter::once(self.0.clone().into_os_string())),
            )
            .unwrap();
            let inputs = Inputs::resolve_with_overrides(&self.0, &[], Target::LinuxAmd64).unwrap();
            inputs.check_saved_workspace_lock().unwrap();
            let loaded = inputs.load_checked_lock().unwrap();
            check_source(
                &inputs,
                &loaded,
                &package_build_directory(&inputs),
                &options,
                None,
                None,
                None,
            )
            .unwrap()
            .0
        }
    }

    impl Drop for ProbePackage {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn amd64_sqlite_version_object_contains_only_exact_probe_edges() {
        let package = ProbePackage::stage();
        let program = package.check();
        let error = generate(&program).err().unwrap();
        assert!(error.contains(SQLITE_VERSION_REQUIRES_DYNAMIC));

        let object = generate_sqlite_version(&program).unwrap();
        let edges: Vec<_> = object.calls.iter().map(|call| call.target).collect();
        let external: Vec<_> = edges
            .iter()
            .copied()
            .filter(|edge| !matches!(edge, CallTarget::Local(_)))
            .collect();
        assert_eq!(
            external,
            [
                CallTarget::SqliteVersion,
                CallTarget::Host(Syscall::ArgumentCount),
                CallTarget::Host(Syscall::CopyArgument)
            ]
        );
        assert_eq!(edges.len(), 6);
        let entry_end = object
            .functions
            .iter()
            .copied()
            .find(|&offset| offset > object.entry)
            .unwrap_or(object.text.len());
        let local: Vec<_> = object
            .calls
            .iter()
            .filter_map(|call| match call.target {
                CallTarget::Local(id) => {
                    assert!((object.entry..entry_end).contains(&call.offset));
                    Some(program.functions[id].name.as_str())
                }
                _ => None,
            })
            .collect();
        assert_eq!(
            local,
            ["library_version", "argument_count", "copy_argument"]
        );
        for call in &object.calls {
            assert_eq!(
                &object.text[call.offset..call.offset + 5],
                &[0xe8, 0, 0, 0, 0]
            );
        }
        let version = object
            .calls
            .iter()
            .find(|call| call.target == CallTarget::SqliteVersion)
            .unwrap();
        assert_eq!(
            &object.text[version.offset + 5..version.offset + 7],
            &[0x89, 0xc0]
        );

        let source = package.0.join("main.truss");
        let mut text = fs::read_to_string(&source).unwrap();
        text.push_str(
            "\nfunction unrelated_io() -> () effects { write_stdout } { write_byte(1) }\n",
        );
        fs::write(source, text).unwrap();
        let error = generate_sqlite_version(&package.check()).err().unwrap();
        assert_eq!(
            error,
            "unexpected amd64 SQLite version call target Host(Write)"
        );
    }
}
