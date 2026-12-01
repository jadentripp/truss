// Copyright Bret Taylor

//! Link one x86-64 macOS executable from the checked amd64 object.
//!
//! The image places an entry adapter before the program text and appends the
//! host adapters that the program reaches. The OS loader binds each audited
//! host function through a GOT slot, exactly as it does for the ARM64 image.

use std::collections::BTreeMap;

use crate::{
    darwin_amd64,
    elf_amd64::{CallTarget, MAX_TEXT, Object, patch},
    host::{Import, Library},
    macho_exec::{self, LocalSymbol, MachoImport},
};

// dyld calls LC_MAIN's entry as a C function. Establish a frame so the Truss
// entry sees the SysV stack alignment, then return its UInt8 status to dyld.
const ENTRY: &[u8] = &[
    0x55, // push rbp
    0x48, 0x89, 0xe5, // mov rbp, rsp
    0xe8, 0, 0, 0, 0, // call main
    0x0f, 0xb6, 0xc0, // movzx eax, al
    0x5d, // pop rbp
    0xc3, // ret
];
const ENTRY_CALL: usize = 4;
pub(crate) const ENTRY_BYTES: usize = ENTRY.len();

/// A call from linked text to a symbol that the loader binds.
struct Bind {
    /// The offset of the rel32 field within the linked text.
    site: usize,
    symbol: &'static str,
}

pub(crate) struct Linked {
    pub(crate) image: Vec<u8>,
    /// The loader-bound symbols, in import table order.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) symbols: Vec<&'static str>,
}

/// Return the loader symbols that a program's host calls reach.
pub(crate) fn host_symbols(code: &Object) -> Result<Vec<&'static str>, String> {
    let (_, binds) = text(code)?;
    Ok(symbols(&binds).into_keys().collect())
}

/// The premise that the loader binds a symbol to its documented operation.
pub(crate) fn symbol_assumption(symbol: &str) -> String {
    match Import::from_symbol(symbol) {
        Some(import) => import.symbol_assumption(),
        None => format!("darwin.libSystem.{}", symbol.trim_start_matches('_')),
    }
}

fn library(symbol: &str) -> Library {
    Import::from_symbol(symbol).map_or(Library::LibSystem, Import::library)
}

fn symbols(binds: &[Bind]) -> BTreeMap<&'static str, Library> {
    binds
        .iter()
        .map(|bind| (bind.symbol, library(bind.symbol)))
        .collect()
}

// Lay out the entry adapter, the program, and each reached host adapter, and
// resolve every call that stays within the text.
fn text(code: &Object) -> Result<(Vec<u8>, Vec<Bind>), String> {
    layout(code).map(|(text, binds, _)| (text, binds))
}

/// The audited adapter that a host call of the checked object reaches.
pub(crate) fn adapter(target: CallTarget) -> Result<&'static darwin_amd64::Adapter, String> {
    match target {
        CallTarget::Foreign(import) => darwin_amd64::adapter(import).ok_or_else(|| {
            format!("host import {} has no x86-64 macOS binding", import.name())
        }),
        CallTarget::Host(host) => darwin_amd64::runtime(host)
            .ok_or_else(|| format!("Linux host call {host:?} in an x86-64 macOS image")),
        CallTarget::Adapter(name) => darwin_amd64::named(name)
            .ok_or_else(|| format!("unknown x86-64 macOS adapter {name}")),
        CallTarget::Local(_) | CallTarget::SqliteVersion => {
            Err("x86-64 macOS call does not reach an adapter".into())
        }
    }
}

// The third value records where each reached adapter starts in the text.
#[allow(clippy::type_complexity)]
fn layout(code: &Object) -> Result<(Vec<u8>, Vec<Bind>, BTreeMap<&'static str, usize>), String> {
    if code.entry >= code.text.len() || code.text.len() > MAX_TEXT {
        return Err("invalid amd64 object extent or entry".into());
    }
    let program = ENTRY.len();
    let mut text = Vec::new();
    text.try_reserve(program + code.text.len())
        .map_err(|error| format!("could not reserve amd64 Mach-O text: {error}"))?;
    text.extend_from_slice(ENTRY);
    text.extend_from_slice(&code.text);
    patch(&mut text, ENTRY_CALL + 1..ENTRY_CALL + 5, program + code.entry)?;

    let mut adapters = BTreeMap::new();
    let mut binds = Vec::new();
    let mut next = 0;
    for call in &code.calls {
        if call.offset < next
            || code.text.get(call.offset..call.offset.saturating_add(5))
                != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err("invalid amd64 call site".into());
        }
        next = call.offset + 5;
        let site = program + call.offset + 1;
        match call.target {
            CallTarget::Local(id) => {
                let offset = *code
                    .functions
                    .get(id)
                    .filter(|&&offset| offset < code.text.len())
                    .ok_or("invalid amd64 local callee")?;
                patch(&mut text, site..site + 4, program + offset)?;
            }
            CallTarget::Foreign(_) | CallTarget::Host(_) | CallTarget::Adapter(_) => {
                let adapter = adapter(call.target)?;
                let start = match adapters.get(adapter.name) {
                    Some(&start) => start,
                    None => {
                        let start = text.len();
                        text.extend_from_slice(adapter.code);
                        for &(offset, symbol) in adapter.calls {
                            binds.push(Bind {
                                site: start + offset as usize,
                                symbol,
                            });
                        }
                        adapters.insert(adapter.name, start);
                        start
                    }
                };
                patch(&mut text, site..site + 4, start)?;
            }
            CallTarget::SqliteVersion => {
                return Err("Linux SQLite probe in an x86-64 macOS image".into());
            }
        }
    }
    if text.len() > MAX_TEXT {
        return Err("amd64 text exceeds the supported extent".into());
    }
    Ok((text, binds, adapters))
}

pub(crate) fn link(
    code: &Object,
    evidence: &[u8],
    local_symbols: &[LocalSymbol],
) -> Result<Linked, String> {
    let (text, binds) = text(code)?;
    let symbols = symbols(&binds);
    let imports: Vec<_> = symbols
        .iter()
        .map(|(&symbol, &library)| MachoImport { symbol, library })
        .collect();
    let image_identity = symbols.contains_key(Import::DyldGetImageHeader.symbol().unwrap());
    let shifted: Vec<_> = local_symbols
        .iter()
        .map(|symbol| LocalSymbol {
            name: symbol.name.clone(),
            offset: symbol.offset + ENTRY.len() as u32,
        })
        .collect();
    let image = macho_exec::link_machine(
        &macho_exec::AMD64,
        &text,
        0,
        evidence,
        &shifted,
        &imports,
        image_identity,
        |image, text_offset, stubs| {
            for bind in &binds {
                let index = imports
                    .binary_search_by(|import| import.symbol.cmp(bind.symbol))
                    .map_err(|_| "missing x86-64 macOS import")?;
                let site = text_offset + bind.site;
                patch(image, site..site + 4, stubs + index * macho_exec::AMD64_STUB_SIZE)?;
            }
            Ok(())
        },
    )?;
    Ok(Linked {
        image,
        symbols: symbols.into_keys().collect(),
    })
}

/// The parts of a linked x86-64 image that identify what it binds: its text,
/// evidence, local symbols, and loader symbols in import table order.
pub(crate) struct Bound<'a> {
    text: &'a [u8],
    evidence: &'a [u8],
    locals: Vec<LocalSymbol>,
    imports: Vec<&'a str>,
    /// The approved native lock identity at the end of the evidence.
    pub(crate) native_lock: Option<truss::digest::Digest>,
    /// Whether the image imports the managed TLS engine.
    pub(crate) managed_import: bool,
}

impl<'a> Bound<'a> {
    pub(crate) fn read(image: &'a [u8]) -> Result<Self, String> {
        let invalid = || String::from("invalid x86-64 Mach-O executable");
        let word = |at: usize| {
            image
                .get(at..at + 4)
                .map(|bytes| u32::from_le_bytes(bytes.try_into().unwrap()) as usize)
                .ok_or_else(invalid)
        };
        let long = |at: usize| {
            image
                .get(at..at + 8)
                .map(|bytes| u64::from_le_bytes(bytes.try_into().unwrap()))
                .ok_or_else(invalid)
        };
        if image.get(..8) != Some(&[0xcf, 0xfa, 0xed, 0xfe, 7, 0, 0, 1]) {
            return Err(invalid());
        }
        let section = |header: usize| -> Result<&'a [u8], String> {
            let (size, offset) = (long(header + 40)? as usize, word(header + 48)?);
            image.get(offset..offset + size).ok_or_else(invalid)
        };
        let (mut text, mut evidence) = (None, None);
        let (mut locals, mut imports) = (Vec::new(), Vec::new());
        let mut at = 32;
        for _ in 0..word(16)? {
            let (command, size) = (word(at)?, word(at + 4)?);
            if size < 8 || image.len() < at + size {
                return Err(invalid());
            }
            if command == 0x19 {
                for index in 0..word(at + 64)? {
                    let header = at + 72 + 80 * index;
                    match image.get(header..header + 16).ok_or_else(invalid)? {
                        b"__text\0\0\0\0\0\0\0\0\0\0" => {
                            if word(header + 48)? != macho_exec::CODE_OFFSET {
                                return Err(invalid());
                            }
                            text = Some(section(header)?);
                        }
                        b"__trussproof\0\0\0\0" => evidence = Some(section(header)?),
                        _ => (),
                    }
                }
            } else if command == 0x2 {
                let (symbols, count, strings) = (word(at + 8)?, word(at + 12)?, word(at + 16)?);
                for index in 0..count {
                    let entry = symbols + 16 * index;
                    let tail = image.get(strings + word(entry)?..).ok_or_else(invalid)?;
                    let end = tail.iter().position(|&byte| byte == 0).ok_or_else(invalid)?;
                    let name = std::str::from_utf8(&tail[..end]).map_err(|_| invalid())?;
                    match image.get(entry + 4) {
                        Some(1) => imports.push(name),
                        Some(0x0e) => {
                            let base = 0x1_0000_0000 + macho_exec::CODE_OFFSET as u64;
                            let offset = long(entry + 8)?.checked_sub(base).ok_or_else(invalid)?;
                            locals.push(LocalSymbol {
                                name: name.to_owned(),
                                offset: u32::try_from(offset).map_err(|_| invalid())?,
                            });
                        }
                        _ => (),
                    }
                }
            }
            at += size;
        }
        let evidence = evidence.ok_or("linked executable lacks __trussproof")?;
        Ok(Self {
            text: text.ok_or("linked executable lacks __text")?,
            evidence,
            locals,
            managed_import: imports
                .iter()
                .any(|symbol| library(symbol) == Library::LibTlsEngine),
            imports,
            native_lock: crate::native_evidence::split(evidence).1,
        })
    }

    /// Whether the self-hosted compiler sealed the image. Its evidence names
    /// function ranges, where a bootstrap image names its whole text.
    pub(crate) fn self_hosted(&self) -> bool {
        self.evidence.starts_with(b"TRUSSE\0\x01")
    }

    // Relink the same text, symbols, and imports around new evidence. The
    // stubs follow the text, so every bound branch keeps its displacement.
    fn relink(&self, evidence: &[u8]) -> Result<Vec<u8>, String> {
        if !self.imports.is_sorted() {
            return Err("x86-64 Mach-O imports are not in symbol order".into());
        }
        let imports: Vec<_> = self
            .imports
            .iter()
            .map(|&symbol| MachoImport { symbol, library: library(symbol) })
            .collect();
        let identity = Import::DyldGetImageHeader.symbol().unwrap();
        macho_exec::link_machine(
            &macho_exec::AMD64,
            self.text,
            0,
            evidence,
            &self.locals,
            &imports,
            self.imports.contains(&identity),
            |_, _, _| Ok(()),
        )
    }
}

/// Bind the approved native lock into a self-hosted candidate's evidence.
pub(crate) fn bind_native_lock(
    candidate: &[u8],
    lock: truss::digest::Digest,
) -> Result<Vec<u8>, String> {
    let bound = Bound::read(candidate)?;
    if !bound.managed_import {
        return Err("native candidate has no managed native imports".into());
    }
    if bound.native_lock.is_some() {
        return Err("native candidate already has an embedded native lock identity".into());
    }
    // The candidate must be exactly what this linker writes for its parts.
    if bound.relink(bound.evidence)? != candidate {
        return Err("native candidate is not a canonical x86-64 Mach-O image".into());
    }
    let mut evidence = bound.evidence.to_vec();
    crate::native_evidence::append(&mut evidence, lock);
    bound.relink(&evidence)
}

/// The evidence of a self-hosted image: the loader assumption of each bound
/// symbol, then the package identities and the function ranges relative to
/// `__text`.
pub(crate) fn self_hosted_evidence(
    lock: truss::digest::Digest,
    source: truss::digest::Digest,
    functions: &[std::ops::Range<usize>],
    symbols: &[&str],
) -> Result<Vec<u8>, String> {
    let word = |value: usize| {
        u32::try_from(value)
            .map(u32::to_le_bytes)
            .map_err(|_| String::from("self-hosted evidence exceeds its wire format"))
    };
    let mut evidence = b"TRUSSE\0\x01".to_vec();
    evidence.extend(word(1 + usize::from(!symbols.is_empty()))?);
    if !symbols.is_empty() {
        let assumptions: Vec<_> = symbols.iter().map(|symbol| symbol_assumption(symbol)).collect();
        let size = 4 + assumptions.iter().map(|name| 4 + name.len()).sum::<usize>();
        evidence.extend(word(1)?);
        evidence.extend(word(size)?);
        evidence.extend(word(assumptions.len())?);
        for name in assumptions {
            evidence.extend(word(name.len())?);
            evidence.extend(name.as_bytes());
        }
    }
    evidence.extend(word(2)?);
    evidence.extend(word(68 + 8 * functions.len())?);
    evidence.extend(lock.as_bytes());
    evidence.extend(source.as_bytes());
    evidence.extend(word(functions.len())?);
    for range in functions {
        evidence.extend(word(range.start)?);
        evidence.extend(word(range.len())?);
    }
    Ok(evidence)
}

/// Check a sealed self-hosted image against the package identities and the
/// audited adapters. Its evidence names the lock, the sources, and the
/// function ranges. Everything after the last function must be a sequence of
/// audited adapters whose branches reach the stubs of the symbols they name.
pub(crate) fn check_self_hosted(
    image: &[u8],
    lock: truss::digest::Digest,
    source: truss::digest::Digest,
) -> Result<(), String> {
    self_hosted(image, lock, source).map(|_| ())
}

/// The private x86-64 lowering that produced the functions of an image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Lowering {
    /// The self-hosted compiler's stack machine: operand slots, with argument
    /// words above the return address and the last word nearest it.
    SelfHosted,
    /// The bootstrap's frame cells: an argument array above the return
    /// address with the first word nearest it, and five value registers.
    Bootstrap,
}

impl Lowering {
    /// Where a call's argument words travel, as a verification report names it.
    pub(crate) fn arguments(self) -> &'static str {
        match self {
            Self::SelfHosted => "operand slots",
            Self::Bootstrap => "its argument array",
        }
    }
}

/// The checked parts of a sealed image. Offsets are relative to `__text`,
/// which begins with the entry adapter.
pub(crate) struct SelfHosted<'a> {
    pub(crate) text: &'a [u8],
    pub(crate) lowering: Lowering,
    /// The function ranges in address order. A self-hosted image names them
    /// in its evidence, and a bootstrap image is regenerated to find them.
    pub(crate) functions: Vec<std::ops::Range<usize>>,
    /// The destination of the entry adapter's call.
    pub(crate) entry: usize,
    /// Each audited adapter by its first byte.
    pub(crate) adapters: std::collections::BTreeMap<usize, &'static darwin_amd64::Adapter>,
}

pub(crate) fn self_hosted(
    image: &[u8],
    lock: truss::digest::Digest,
    source: truss::digest::Digest,
) -> Result<SelfHosted<'_>, String> {
    let bound = Bound::read(image)?;
    let (evidence, _) = crate::native_evidence::split(bound.evidence);
    let malformed = || String::from("malformed self-hosted evidence");
    let word = |at: usize| {
        evidence
            .get(at..at + 4)
            .map(|bytes| u32::from_le_bytes(bytes.try_into().unwrap()) as usize)
            .ok_or_else(malformed)
    };
    if evidence.get(..8) != Some(b"TRUSSE\0\x01") {
        return Err(malformed());
    }
    let mut functions_end = None;
    let mut functions = Vec::new();
    let mut at = 12;
    for _ in 0..word(8)? {
        let (tag, size) = (word(at)?, word(at + 4)?);
        let payload = evidence.get(at + 8..at + 8 + size).ok_or_else(malformed)?;
        if tag == 2 {
            if payload.get(..32) != Some(lock.as_bytes()) || payload.get(32..64) != Some(source.as_bytes()) {
                return Err("self-hosted image names another package lock or source".into());
            }
            let count = word(at + 72)?;
            let mut end = ENTRY.len();
            for index in 0..count {
                let (start, extent) = (word(at + 76 + 8 * index)?, word(at + 80 + 8 * index)?);
                if start != end || extent == 0 {
                    return Err("self-hosted function ranges are not contiguous".into());
                }
                end = start + extent;
                functions.push(start..end);
            }
            functions_end = Some(end);
        }
        at += 8 + size;
    }
    let at = functions_end.ok_or("self-hosted image lacks its package evidence")?;
    sealed(bound, Lowering::SelfHosted, functions, at)
}

/// The parts of a bootstrap image whose regenerated object places these
/// functions. The trap that its checks share follows the last function.
pub(crate) fn bootstrap(
    image: &[u8],
    functions: Vec<std::ops::Range<usize>>,
) -> Result<SelfHosted<'_>, String> {
    let bound = Bound::read(image)?;
    if bound.self_hosted() {
        return Err("expected a bootstrap x86-64 Mach-O image".into());
    }
    let mut end = ENTRY.len();
    for range in &functions {
        if range.start != end || range.is_empty() {
            return Err("bootstrap function ranges are not contiguous".into());
        }
        end = range.end;
    }
    if crate::amd64_decode::traps_at(bound.text, end) {
        end += 2;
    }
    sealed(bound, Lowering::Bootstrap, functions, end)
}

// Everything after the functions must be audited adapters.
fn sealed<'a>(
    bound: Bound<'a>,
    lowering: Lowering,
    functions: Vec<std::ops::Range<usize>>,
    mut at: usize,
) -> Result<SelfHosted<'a>, String> {
    if bound.text.get(..ENTRY_CALL + 1) != Some(&ENTRY[..ENTRY_CALL + 1])
        || bound.text.get(ENTRY_CALL + 5..ENTRY.len()) != Some(&ENTRY[ENTRY_CALL + 5..])
    {
        return Err("changed amd64 entry adapter".into());
    }
    let entry = (ENTRY_CALL as i64 + 5 + i64::from(word_at(bound.text, ENTRY_CALL + 1)))
        .try_into()
        .map_err(|_| "changed amd64 entry adapter")?;
    let mut adapters = std::collections::BTreeMap::new();
    let stubs = bound.text.len();
    let stub = |symbol: &str| {
        bound
            .imports
            .iter()
            .position(|&bound| bound == symbol)
            .map(|index| stubs + index * macho_exec::AMD64_STUB_SIZE)
    };
    while at < bound.text.len() {
        // Adapters that differ only in the symbol they reach share a digest,
        // so the bindings select among them.
        let mut audited = false;
        let adapter = darwin_amd64::all().iter().find(|adapter| {
            let Some(bytes) = bound.text.get(at..at + adapter.code.len()) else { return false };
            let mut bytes = bytes.to_vec();
            for &(offset, _) in adapter.calls {
                bytes[offset as usize..offset as usize + 4].fill(0);
            }
            if truss::digest::sha256(&bytes).as_bytes() != &adapter.digest {
                return false;
            }
            audited = true;
            adapter.calls.iter().all(|&(offset, symbol)| {
                let field = at + offset as usize;
                stub(symbol).is_some_and(|target| {
                    bound.text[field..field + 4]
                        == ((target as i64 - (field + 4) as i64) as i32).to_le_bytes()
                })
            })
        });
        let Some(adapter) = adapter else {
            return Err(if audited {
                "changed amd64 adapter binding".into()
            } else {
                "native image carries host code outside the audited adapters".into()
            });
        };
        adapters.insert(at, adapter);
        at += adapter.code.len();
    }
    Ok(SelfHosted { text: bound.text, lowering, functions, entry, adapters })
}

fn word_at(text: &[u8], at: usize) -> i32 {
    i32::from_le_bytes(text[at..at + 4].try_into().unwrap())
}

/// Whether the checked object calls the managed TLS engine.
pub(crate) fn managed_import(code: &Object) -> Result<bool, String> {
    Ok(host_symbols(code)?
        .iter()
        .any(|symbol| library(symbol) == Library::LibTlsEngine))
}

/// Check a linked image against the checked object, independently of the
/// writer: the entry adapter, the program text, each call destination, each
/// reached adapter by its audited digest and loader bindings, the import
/// stubs, the evidence, and finally the complete image.
pub(crate) fn verify(
    image: &[u8],
    code: &Object,
    evidence: &[u8],
    local_symbols: &[LocalSymbol],
) -> Result<(), String> {
    let (expected, binds, placements) = layout(code)?;
    let start = macho_exec::CODE_OFFSET;
    let linked = image
        .get(start..start + expected.len())
        .ok_or("truncated amd64 Mach-O text")?;
    let program = ENTRY.len();
    if linked[..program] != expected[..program] {
        return Err("changed amd64 entry adapter".into());
    }
    let mut previous = 0;
    for call in &code.calls {
        let site = call.offset + 1;
        if linked[program + previous..program + site] != code.text[previous..site] {
            return Err("changed amd64 program text".into());
        }
        if linked[program + site..program + site + 4] != expected[program + site..program + site + 4]
        {
            return Err("changed amd64 call destination".into());
        }
        previous = site + 4;
    }
    if linked[program + previous..program + code.text.len()] != code.text[previous..] {
        return Err("changed amd64 program text".into());
    }

    let symbols = symbols(&binds);
    let stubs = start + expected.len();
    let stub = |symbol: &str| {
        symbols
            .keys()
            .position(|&bound| bound == symbol)
            .map(|index| stubs + index * macho_exec::AMD64_STUB_SIZE)
            .ok_or("missing x86-64 macOS import")
    };
    // Check each adapter against its audited digest, independently of the
    // table that emitted it. Its branch fields are zero before linking.
    for (name, at) in placements {
        let adapter = darwin_amd64::named(name).ok_or("unknown x86-64 macOS adapter")?;
        let mut bytes = linked[at..at + adapter.code.len()].to_vec();
        for &(offset, symbol) in adapter.calls {
            let field = offset as usize;
            let target = stub(symbol)?;
            let distance = i32::try_from(target as i64 - (start + at + field + 4) as i64)
                .map_err(|_| "amd64 branch exceeds rel32 range")?;
            if bytes[field..field + 4] != distance.to_le_bytes() {
                return Err(format!("changed amd64 {name} adapter binding"));
            }
            bytes[field..field + 4].fill(0);
        }
        if truss::digest::sha256(&bytes).as_bytes() != &adapter.digest {
            return Err(format!("changed amd64 {name} adapter"));
        }
    }
    let proof = stubs + symbols.len() * macho_exec::AMD64_STUB_SIZE;
    let got = (proof + evidence.len()).next_multiple_of(macho_exec::AMD64_PAGE_SIZE);
    for index in 0..symbols.len() {
        let at = stubs + index * macho_exec::AMD64_STUB_SIZE;
        let slot = got + index * 8;
        let distance = (slot as i64 - (at + 6) as i64) as i32;
        let bytes = image.get(at..at + 6).ok_or("truncated amd64 Mach-O stubs")?;
        if bytes[..2] != [0xff, 0x25] || bytes[2..] != distance.to_le_bytes() {
            return Err("changed amd64 import stub".into());
        }
    }
    if image.get(proof..proof + evidence.len()) != Some(evidence) {
        return Err("changed amd64 build evidence".into());
    }
    // The header, loader tables, and signature are a function of the above.
    if image != link(code, evidence, local_symbols)?.image {
        return Err("changed amd64 Mach-O image".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elf_amd64::Call;

    #[test]
    fn links_local_and_loader_bound_calls() {
        let object = Object {
            // call write; call helper; ret; helper: ret
            text: vec![0xe8, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0, 0xc3, 0xc3],
            entry: 0,
            functions: vec![0, 11],
            calls: vec![
                Call {
                    offset: 0,
                    target: CallTarget::Foreign(Import::Write),
                },
                Call {
                    offset: 5,
                    target: CallTarget::Local(1),
                },
            ],
        };
        let evidence = b"evidence";
        let linked = link(&object, evidence, &[]).unwrap();
        assert_eq!(linked.symbols, ["_write"]);
        assert_eq!(&linked.image[..8], &[0xcf, 0xfa, 0xed, 0xfe, 7, 0, 0, 1]);
        verify(&linked.image, &object, evidence, &[]).unwrap();
        let text = 4096 + ENTRY.len();
        // The local call lands on the helper.
        assert_eq!(&linked.image[text + 6..text + 10], &1i32.to_le_bytes());
        // The host call lands on its adapter, which follows the program.
        let adapter = text + object.text.len();
        assert_eq!(
            &linked.image[text + 1..text + 5],
            &((adapter - (text + 5)) as i32).to_le_bytes()
        );
        let code = darwin_amd64::adapter(Import::Write).unwrap().code;
        let stub = adapter + code.len();
        assert_eq!(&linked.image[stub..stub + 2], &[0xff, 0x25]);

        let mut altered = linked.image.clone();
        altered[text + 10] ^= 1;
        assert_eq!(
            verify(&altered, &object, evidence, &[]).unwrap_err(),
            "changed amd64 program text"
        );
        let mut altered = linked.image.clone();
        altered[adapter] ^= 1;
        assert_eq!(
            verify(&altered, &object, evidence, &[]).unwrap_err(),
            "changed amd64 write adapter"
        );
        let mut altered = linked.image.clone();
        altered[text + 1] ^= 1;
        assert_eq!(
            verify(&altered, &object, evidence, &[]).unwrap_err(),
            "changed amd64 call destination"
        );
        let mut altered = linked.image.clone();
        altered[20] ^= 1;
        assert_eq!(
            verify(&altered, &object, evidence, &[]).unwrap_err(),
            "changed amd64 Mach-O image"
        );
    }

    #[test]
    fn rejects_linux_host_calls() {
        let object = Object {
            text: vec![0xe8, 0, 0, 0, 0, 0xc3],
            entry: 0,
            functions: vec![0],
            calls: vec![Call {
                offset: 0,
                target: CallTarget::Host(crate::elf_amd64::Syscall::EnvFind),
            }],
        };
        assert!(link(&object, b"", &[]).is_err());
    }
}
