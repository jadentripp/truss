// Copyright Bret Taylor

//! Link one arm64 macOS executable from the bootstrap assembler's text.
//! The OS loader binds the audited host functions through a GOT.

use std::collections::{BTreeMap, BTreeSet};

use truss::digest::sha256;

use crate::{
    asm::ObjectCode,
    host::{Import, Library},
};

type Check<T> = Result<T, String>;

const MACH_HEADER_SIZE: usize = 32;
pub(crate) const CODE_OFFSET: usize = 4096;
const VM_BASE: u64 = 0x1_0000_0000;

/// The architecture-specific constants of a linked executable.
pub(crate) struct Machine {
    cpu_type: u32,
    cpu_subtype: u32,
    page_size: usize,
    stub_size: usize,
    text_alignment: u32,
    stub_alignment: u32,
    minimum_os: u32,
}

pub(crate) const ARM64: Machine = Machine {
    cpu_type: 0x0100_000c,
    cpu_subtype: 0,
    page_size: 16 * 1024,
    stub_size: 12,
    text_alignment: 2,
    stub_alignment: 2,
    minimum_os: 0x000b_0000,
};

pub(crate) const AMD64_STUB_SIZE: usize = 6;
pub(crate) const AMD64_PAGE_SIZE: usize = 4096;

pub(crate) const AMD64: Machine = Machine {
    cpu_type: 0x0100_0007,
    cpu_subtype: 3,
    page_size: AMD64_PAGE_SIZE,
    stub_size: AMD64_STUB_SIZE,
    text_alignment: 0,
    stub_alignment: 0,
    minimum_os: 0x000c_0000, // Chained fixups require macOS 12 on x86-64.
};
const GOT_SLOT_SIZE: usize = 8;
const DEFINED_SYMBOLS: usize = 2;
const NLIST_SIZE: usize = 16;
const EXECUTABLE_FLAGS: u32 = 0x0020_0085; // PIE, TWOLEVEL, DYLDLINK, NOUNDEFS
const INSTRUCTIONS: u32 = 0x8000_0400;
const BL: u32 = 0x9400_0000;

const LC_SEGMENT_64: u32 = 0x19;
const LC_SYMTAB: u32 = 0x02;
const LC_DYSYMTAB: u32 = 0x0b;
const LC_LOAD_DYLIB: u32 = 0x0c;
const LC_LOAD_DYLINKER: u32 = 0x0e;
const LC_UUID: u32 = 0x1b;
const LC_CODE_SIGNATURE: u32 = 0x1d;
const LC_MAIN: u32 = 0x8000_0028;
const MAIN_STACK_BYTES: u64 = 16 * 1024 * 1024;
const LC_BUILD_VERSION: u32 = 0x32;
const LC_DYLD_EXPORTS_TRIE: u32 = 0x8000_0033;
const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;

#[derive(Clone, Copy)]
struct Region {
    offset: usize,
    size: usize,
}

impl Region {
    fn end(self) -> usize {
        self.offset + self.size
    }

    fn address(self) -> u64 {
        VM_BASE + self.offset as u64
    }
}

struct Section {
    name: &'static str,
    region: Region,
    alignment: u32,
    flags: u32,
    reserved1: u32,
    reserved2: u32,
}

struct Segment<'a> {
    name: &'static str,
    address: u64,
    vm_size: usize,
    file: Region,
    protection: u32,
    flags: u32,
    sections: &'a [Section],
}

struct LinkEdit {
    fixups: Region,
    exports: Region,
    symbols: Region,
    indirect: Region,
    strings: Region,
    signature: Region,
}

struct Layout {
    text: Region,
    stubs: Region,
    proof: Region,
    text_end: usize,
    got: Region,
    entry: usize,
    linkedit: LinkEdit,
}

struct InputLayout {
    text: Region,
    stubs: Region,
    proof: Region,
    text_end: usize,
    got: Region,
    linkedit_start: usize,
}

fn region(offset: usize, size: usize) -> Check<Region> {
    u32::try_from(offset).map_err(|_| "executable offset exceeds the Mach-O format")?;
    u32::try_from(size).map_err(|_| "executable field size exceeds the Mach-O format")?;
    offset
        .checked_add(size)
        .ok_or("executable layout exceeds the address space")?;
    Ok(Region { offset, size })
}

fn align(value: usize, alignment: usize) -> Check<usize> {
    value
        .checked_next_multiple_of(alignment)
        .ok_or_else(|| "executable alignment exceeds the address space".into())
}

fn input_layout(
    machine: &Machine,
    code_size: usize,
    evidence_size: usize,
    imports: usize,
) -> Check<InputLayout> {
    let text = region(CODE_OFFSET, code_size)?;
    let stubs = region(
        text.end(),
        imports
            .checked_mul(machine.stub_size)
            .ok_or("executable stub size exceeds the address space")?,
    )?;
    let proof = region(stubs.end(), evidence_size)?;
    let text_end = align(proof.end(), machine.page_size)?;
    let got = region(
        text_end,
        imports
            .checked_mul(GOT_SLOT_SIZE)
            .ok_or("executable GOT size exceeds the address space")?,
    )?;
    let linkedit_start = align(got.end(), machine.page_size)?;
    // The first link-edit record is named by a 32-bit load-command offset.
    u32::try_from(linkedit_start)
        .map_err(|_| "executable link-edit offset exceeds the Mach-O format")?;
    Ok(InputLayout {
        text,
        stubs,
        proof,
        text_end,
        got,
        linkedit_start,
    })
}

fn grow_image(image: &mut Vec<u8>, size: usize) -> Check<()> {
    let additional = size
        .checked_sub(image.len())
        .ok_or("executable image extent shrank")?;
    image
        .try_reserve_exact(additional)
        .map_err(|_| "could not allocate executable image")?;
    image.resize(size, 0);
    Ok(())
}

pub fn link(object: &ObjectCode, evidence: &[u8]) -> Check<Vec<u8>> {
    link_with_symbols(object, evidence, &[])
}

pub(crate) struct LocalSymbol {
    pub name: String,
    pub offset: u32,
}

pub(crate) struct MachoImport<'a> {
    pub(crate) symbol: &'a str,
    pub(crate) library: Library,
}

pub(crate) fn link_with_symbols(
    object: &ObjectCode,
    evidence: &[u8],
    local_symbols: &[LocalSymbol],
) -> Check<Vec<u8>> {
    let code_size = object.text.len();
    let entry_offset = object.entry_offset as usize;
    if !code_size.is_multiple_of(4) || !entry_offset.is_multiple_of(4) || entry_offset >= code_size
    {
        return Err("invalid encoded ARM64 entry point or text alignment".into());
    }
    if local_symbols
        .iter()
        .any(|symbol| !(symbol.offset as usize).is_multiple_of(4))
    {
        return Err("invalid local function symbol".into());
    }
    let imports = imports(object)?;
    let image_identity = imports
        .iter()
        .any(|import| import.symbol == Import::DyldGetImageHeader.symbol().unwrap());
    link_machine(
        &ARM64,
        &object.text,
        entry_offset,
        evidence,
        local_symbols,
        &imports,
        image_identity,
        |image, text, stubs| {
            let mut calls = BTreeSet::new();
            for call in &object.external_calls {
                let within = call.offset as usize;
                if !within.is_multiple_of(4) || within >= code_size || !calls.insert(within) {
                    return Err("invalid or duplicate external call location".into());
                }
                let pc = text + within;
                if image[pc..pc + 4] != BL.to_le_bytes() {
                    return Err("external relocation requires an unpatched BL instruction".into());
                }
                let index = imports
                    .binary_search_by(|import| import.symbol.cmp(&call.symbol))
                    .unwrap();
                let target = stubs + index * ARM64.stub_size;
                let displacement = target as i64 - pc as i64;
                let branch = BL | signed_field(displacement / 4, 26)?;
                image[pc..pc + 4].copy_from_slice(&branch.to_le_bytes());
            }
            Ok(())
        },
    )
}

/// Link checked text for one machine. `imports` is sorted by symbol. The
/// `bind_calls` callback receives the image, the file offset of the text, and
/// the file offset of the first stub, and patches each external call site.
#[allow(clippy::too_many_arguments)]
pub(crate) fn link_machine(
    machine: &Machine,
    code: &[u8],
    entry_offset: usize,
    evidence: &[u8],
    local_symbols: &[LocalSymbol],
    imports: &[MachoImport<'_>],
    image_identity: bool,
    bind_calls: impl FnOnce(&mut [u8], usize, usize) -> Check<()>,
) -> Check<Vec<u8>> {
    let code_size = code.len();
    if entry_offset >= code_size {
        return Err("invalid encoded entry point".into());
    }
    let mut previous_offset = None;
    for symbol in local_symbols {
        let offset = symbol.offset as usize;
        if offset >= code_size
            || offset == entry_offset
            || previous_offset.is_some_and(|previous| previous >= offset)
            || symbol.name.is_empty()
            || symbol.name.as_bytes().contains(&0)
        {
            return Err("invalid local function symbol".into());
        }
        previous_offset = Some(offset);
    }
    let libraries: Vec<_> = std::iter::once(Library::LibSystem)
        .chain(
            Library::OPTIONAL
                .into_iter()
                .filter(|library| imports.iter().any(|import| import.library == *library)),
        )
        .collect();
    let count = imports.len();
    let InputLayout {
        text,
        stubs,
        proof,
        text_end,
        got,
        linkedit_start,
    } = input_layout(machine, code_size, evidence.len(), count)?;
    if got.size > machine.page_size {
        return Err("executable imports exceed one fixup page".into());
    }
    let entry = text.offset + entry_offset;

    let mut image = Vec::new();
    grow_image(&mut image, linkedit_start)?;
    image[text.offset..text.end()].copy_from_slice(code);
    image[proof.offset..proof.end()].copy_from_slice(evidence);
    bind_calls(&mut image, text.offset, stubs.offset)?;
    for index in 0..count {
        let stub = stubs.offset + index * machine.stub_size;
        let slot = got.offset + index * GOT_SLOT_SIZE;
        write_stub(machine, &mut image[stub..stub + machine.stub_size], stub, slot)?;
        // The bind ordinal is the import table index. The next field counts
        // four-byte strides, so contiguous 64-bit slots use a delta of two.
        let next = if index + 1 < count { 2 } else { 0 };
        let bind = (1u64 << 63) | ((next as u64) << 51) | index as u64;
        image[slot..slot + GOT_SLOT_SIZE].copy_from_slice(&bind.to_le_bytes());
    }

    let fixups = append(
        &mut image,
        &chained_fixups(machine, imports, &libraries, got.offset),
    )?;
    let exports = append(&mut image, &export_trie(entry as u64))?;
    let (symbols, strings) = symbol_table(entry as u64, imports, &libraries, local_symbols)?;
    let symbols = append(&mut image, &symbols)?;
    let first_undefined = local_symbols.len() + DEFINED_SYMBOLS;
    let mut indirect = Vec::new();
    for _ in 0..2 {
        for index in 0..count {
            put_u32(&mut indirect, (first_undefined + index) as u32);
        }
    }
    let indirect = append(&mut image, &indirect)?;
    let strings = append(&mut image, &strings)?;
    let code_limit = align(image.len(), 16)?;
    let signature = region(code_limit, align(signature_size(code_limit)?, 8)?)?;
    grow_image(&mut image, code_limit)?;
    let layout = Layout {
        text,
        stubs,
        proof,
        text_end,
        got,
        entry,
        linkedit: LinkEdit {
            fixups,
            exports,
            symbols,
            indirect,
            strings,
            signature,
        },
    };

    let (headers, uuid_at) = headers(machine, &layout, count, &libraries, local_symbols.len());
    if headers.len() > CODE_OFFSET {
        return Err("load commands overlap the executable text".into());
    }
    image[..headers.len()].copy_from_slice(&headers);
    // Executables that use their running build identity bind the complete
    // unsigned image. The UUID field is zero during the digest. Keep the
    // existing UUID for other executables to preserve archived artifact replay.
    let uuid = if image_identity {
        sha256(&image)
    } else {
        sha256(&image[text.offset..proof.end()])
    };
    image[uuid_at..uuid_at + 16].copy_from_slice(&uuid.as_bytes()[..16]);
    let signature_bytes = signature_blob(&image, code_size)?;
    image
        .try_reserve_exact(signature.size)
        .map_err(|_| "could not allocate executable signature")?;
    image.extend(signature_bytes);
    image.resize(signature.end(), 0);
    Ok(image)
}

fn imports(object: &ObjectCode) -> Check<Vec<MachoImport<'_>>> {
    let mut imports = BTreeMap::new();
    for call in &object.external_calls {
        let symbol = call.symbol.as_str();
        let import = Import::from_symbol(symbol)
            .ok_or_else(|| format!("unsupported host import {symbol}"))?;
        imports.insert(symbol, import.library());
    }
    Ok(imports
        .into_iter()
        .map(|(symbol, library)| MachoImport { symbol, library })
        .collect())
}

fn signed_field(value: i64, bits: u32) -> Check<u32> {
    let limit = 1i64 << (bits - 1);
    if !(-limit..limit).contains(&value) {
        return Err("native branch or stub target is out of range".into());
    }
    Ok(value as u32 & ((1u32 << bits) - 1))
}

fn write_stub(machine: &Machine, bytes: &mut [u8], pc: usize, target: usize) -> Check<()> {
    if machine.cpu_type == AMD64.cpu_type {
        // jmp qword ptr [rip + displacement]
        let displacement = i32::try_from(target as i64 - (pc + 6) as i64)
            .map_err(|_| "native branch or stub target is out of range")?;
        bytes[..2].copy_from_slice(&[0xff, 0x25]);
        bytes[2..6].copy_from_slice(&displacement.to_le_bytes());
        return Ok(());
    }
    // ADRP uses 4 KiB architectural pages independently of the OS VM page size.
    let pages = (target >> 12) as i64 - (pc >> 12) as i64;
    let delta = signed_field(pages, 21)?;
    let adrp = 0x9000_0010 | ((delta & 3) << 29) | ((delta >> 2) << 5);
    let ldr = 0xf940_0210 | (((target & 0xfff) / 8) as u32) << 10;
    let br = 0xd61f_0200;
    for (output, word) in bytes.as_chunks_mut::<4>().0.iter_mut().zip([adrp, ldr, br]) {
        *output = word.to_le_bytes();
    }
    Ok(())
}

fn append(output: &mut Vec<u8>, bytes: &[u8]) -> Check<Region> {
    let region = region(output.len(), bytes.len())?;
    output
        .try_reserve_exact(bytes.len())
        .map_err(|_| "could not allocate executable metadata")?;
    output.extend_from_slice(bytes);
    Ok(region)
}

fn library_ordinal(libraries: &[Library], library: Library) -> usize {
    libraries
        .iter()
        .position(|entry| *entry == library)
        .expect("planned import library")
        + 1
}

fn chained_fixups(
    machine: &Machine,
    imports: &[MachoImport<'_>],
    libraries: &[Library],
    got_offset: usize,
) -> Vec<u8> {
    const STARTS_OFFSET: usize = 32;
    let have_got = !imports.is_empty();
    let segment_count = if have_got { 4 } else { 3 };
    let mut starts = Vec::new();
    put_u32(&mut starts, segment_count);
    for segment in 0..segment_count {
        // The starts table is padded to eight bytes before segment records.
        put_u32(&mut starts, if have_got && segment == 2 { 24 } else { 0 });
    }
    starts.resize(starts.len().next_multiple_of(8), 0);
    if have_got {
        put_u32(&mut starts, 24); // starts-in-segment record size
        put_u16(&mut starts, machine.page_size as u16);
        put_u16(&mut starts, 6); // DYLD_CHAINED_PTR_64_OFFSET
        put_u64(&mut starts, got_offset as u64);
        put_u32(&mut starts, 0); // max_valid_pointer, used only by 32-bit formats
        put_u16(&mut starts, 1); // one page has fixups
        put_u16(&mut starts, 0); // chain starts at offset zero within the page
    }

    let imports_offset = STARTS_OFFSET + starts.len();
    let symbols_offset = imports_offset + imports.len() * 4;
    let mut payload = Vec::new();
    put_u32s(
        &mut payload,
        &[
            0,
            STARTS_OFFSET as u32,
            imports_offset as u32,
            symbols_offset as u32,
            imports.len() as u32,
            1,
            0, // DYLD_CHAINED_IMPORT, uncompressed symbol strings
        ],
    );
    payload.resize(STARTS_OFFSET, 0);
    payload.extend(starts);
    let mut strings = Vec::new();
    for import in imports {
        // Bit eight (weak import) is zero.
        let bind =
            library_ordinal(libraries, import.library) as u32 | ((strings.len() as u32) << 9);
        put_u32(&mut payload, bind);
        put_string(&mut strings, import.symbol);
    }
    if strings.is_empty() {
        strings.push(0);
    }
    payload.extend(strings);
    payload.resize(payload.len().next_multiple_of(8), 0);
    payload
}

fn export_trie(entry: u64) -> Vec<u8> {
    // Both exports share "_". This fixed two-leaf trie keeps all child offsets
    // below 128, allowing the edge offsets to use a single ULEB128 byte.
    let mut trie = vec![0, 1, b'_', 0, 5, 0, 2];
    put_string(&mut trie, "_mh_execute_header");
    let header_pointer = trie.len();
    trie.push(0);
    put_string(&mut trie, "main");
    let main_pointer = trie.len();
    trie.push(0);
    trie[header_pointer] = trie.len() as u8;
    trie.extend([2, 0, 0, 0]); // regular export at image offset zero
    trie[main_pointer] = trie.len() as u8;
    let mut address = Vec::new();
    uleb128(&mut address, entry);
    trie.push((1 + address.len()) as u8); // terminal size including flags
    trie.push(0); // regular export
    trie.extend(address);
    trie.push(0); // no children
    trie.resize(trie.len().next_multiple_of(8), 0);
    trie
}

fn symbol_table(
    entry: u64,
    imports: &[MachoImport<'_>],
    libraries: &[Library],
    locals: &[LocalSymbol],
) -> Check<(Vec<u8>, Vec<u8>)> {
    let exports = [
        ("__mh_execute_header", VM_BASE, 0x10),
        ("_main", VM_BASE + entry, 0),
    ];
    let symbol_bytes = locals
        .len()
        .checked_add(exports.len() + imports.len())
        .and_then(|count| count.checked_mul(NLIST_SIZE))
        .ok_or("native symbol table exceeds the address space")?;
    let string_bytes = locals
        .iter()
        .map(|symbol| symbol.name.as_str())
        .chain(exports.iter().map(|(name, _, _)| *name))
        .chain(imports.iter().map(|import| import.symbol))
        .try_fold(2usize, |size, name| {
            size.checked_add(name.len())?.checked_add(1)
        })
        .ok_or("native symbol strings exceed the address space")?;
    let string_bytes = align(string_bytes, 8)?;
    region(0, symbol_bytes)?;
    region(0, string_bytes)?;
    let mut symbols = Vec::new();
    symbols
        .try_reserve_exact(symbol_bytes)
        .map_err(|_| "could not allocate native symbol table")?;
    let mut strings = Vec::new();
    strings
        .try_reserve_exact(string_bytes)
        .map_err(|_| "could not allocate native symbol strings")?;
    strings.extend_from_slice(b" \0");

    for symbol in locals {
        put_u32(&mut symbols, strings.len() as u32);
        symbols.extend([0x0e, 1]); // local N_SECT definition in __TEXT,__text
        put_u16(&mut symbols, 0);
        put_u64(
            &mut symbols,
            VM_BASE + CODE_OFFSET as u64 + u64::from(symbol.offset),
        );
        put_string(&mut strings, &symbol.name);
    }
    for (name, address, description) in exports {
        put_u32(&mut symbols, strings.len() as u32);
        symbols.extend([0x0f, 1]); // external definition in the first section
        put_u16(&mut symbols, description);
        put_u64(&mut symbols, address);
        put_string(&mut strings, name);
    }
    for import in imports {
        put_u32(&mut symbols, strings.len() as u32);
        symbols.extend([1, 0]); // external undefined symbol
        put_u16(
            &mut symbols,
            (library_ordinal(libraries, import.library) as u16) << 8,
        );
        put_u64(&mut symbols, 0);
        put_string(&mut strings, import.symbol);
    }
    strings.resize(string_bytes, 0);
    Ok((symbols, strings))
}

fn headers(
    machine: &Machine,
    layout: &Layout,
    imports: usize,
    libraries: &[Library],
    locals: usize,
) -> (Vec<u8>, usize) {
    let pagezero = Segment {
        name: "__PAGEZERO",
        address: 0,
        vm_size: VM_BASE as usize,
        file: Region { offset: 0, size: 0 },
        protection: 0,
        flags: 0,
        sections: &[],
    };
    let mut text_sections = vec![Section {
        name: "__text",
        region: layout.text,
        alignment: machine.text_alignment,
        flags: INSTRUCTIONS,
        reserved1: 0,
        reserved2: 0,
    }];
    if imports != 0 {
        text_sections.push(Section {
            name: "__stubs",
            region: layout.stubs,
            alignment: machine.stub_alignment,
            flags: INSTRUCTIONS | 8,
            reserved1: 0,
            reserved2: machine.stub_size as u32,
        });
    }
    text_sections.push(Section {
        name: "__trussproof",
        region: layout.proof,
        alignment: 0,
        flags: 0,
        reserved1: 0,
        reserved2: 0,
    });
    let text = Segment {
        name: "__TEXT",
        address: VM_BASE,
        vm_size: layout.text_end,
        file: Region {
            offset: 0,
            size: layout.text_end,
        },
        protection: 5,
        flags: 0,
        sections: &text_sections,
    };
    let mut commands = vec![segment_command(pagezero), segment_command(text)];
    if imports != 0 {
        let got = Section {
            name: "__got",
            region: layout.got,
            alignment: 3,
            flags: 6,
            reserved1: imports as u32,
            reserved2: 0,
        };
        commands.push(segment_command(Segment {
            name: "__DATA_CONST",
            address: layout.got.address(),
            vm_size: layout.got.size.next_multiple_of(machine.page_size),
            file: Region {
                offset: layout.got.offset,
                size: layout.got.size.next_multiple_of(machine.page_size),
            },
            protection: 3,
            flags: 0x10,
            sections: &[got], // SG_READ_ONLY after fixups
        }));
    }
    let end = &layout.linkedit;
    let linkedit = Region {
        offset: end.fixups.offset,
        size: end.signature.end() - end.fixups.offset,
    };
    commands.push(segment_command(Segment {
        name: "__LINKEDIT",
        address: linkedit.address(),
        vm_size: linkedit.size.next_multiple_of(machine.page_size),
        file: linkedit,
        protection: 1,
        flags: 0,
        sections: &[],
    }));
    commands.push(data_command(LC_DYLD_CHAINED_FIXUPS, end.fixups));
    commands.push(data_command(LC_DYLD_EXPORTS_TRIE, end.exports));
    commands.push(fields_command(
        LC_SYMTAB,
        &[
            end.symbols.offset as u32,
            (locals + DEFINED_SYMBOLS + imports) as u32,
            end.strings.offset as u32,
            end.strings.size as u32,
        ],
    ));
    commands.push(fields_command(
        LC_DYSYMTAB,
        &[
            0,
            locals as u32,
            locals as u32,
            DEFINED_SYMBOLS as u32,
            (locals + DEFINED_SYMBOLS) as u32,
            imports as u32,
            0,
            0,
            0,
            0,
            0,
            0,
            if imports != 0 {
                end.indirect.offset as u32
            } else {
                0
            },
            (imports * 2) as u32,
            0,
            0,
            0,
            0,
        ],
    ));
    commands.push(string_command(LC_LOAD_DYLINKER, &[12], "/usr/lib/dyld"));
    let uuid_at = MACH_HEADER_SIZE + commands.iter().map(Vec::len).sum::<usize>() + 8;
    commands.push(command(LC_UUID, &[0; 16]));
    commands.push(fields_command(
        LC_BUILD_VERSION,
        &[1, machine.minimum_os, machine.minimum_os, 0],
    ));
    let mut entry = Vec::new();
    put_u64(&mut entry, layout.entry as u64);
    put_u64(&mut entry, MAIN_STACK_BYTES);
    commands.push(command(LC_MAIN, &entry));
    for &library in libraries {
        let (version, compatibility) = library.load_versions();
        commands.push(string_command(
            LC_LOAD_DYLIB,
            &[24, 2, version, compatibility],
            library.path(),
        ));
    }
    commands.push(data_command(LC_CODE_SIGNATURE, end.signature));

    let mut output = Vec::new();
    put_u32s(
        &mut output,
        &[
            0xfeed_facf,
            machine.cpu_type,
            machine.cpu_subtype,
            2,
            commands.len() as u32,
            commands.iter().map(Vec::len).sum::<usize>() as u32,
            EXECUTABLE_FLAGS,
            0,
        ],
    );
    debug_assert_eq!(output.len(), MACH_HEADER_SIZE);
    output.extend(commands.into_iter().flatten());
    (output, uuid_at)
}

fn segment_command(segment: Segment<'_>) -> Vec<u8> {
    let mut payload = Vec::new();
    put_name(&mut payload, segment.name);
    put_u64(&mut payload, segment.address);
    put_u64(&mut payload, segment.vm_size as u64);
    put_u64(&mut payload, segment.file.offset as u64);
    put_u64(&mut payload, segment.file.size as u64);
    put_u32s(
        &mut payload,
        &[
            segment.protection,
            segment.protection,
            segment.sections.len() as u32,
            segment.flags,
        ],
    );
    for section in segment.sections {
        put_name(&mut payload, section.name);
        put_name(&mut payload, segment.name);
        put_u64(&mut payload, section.region.address());
        put_u64(&mut payload, section.region.size as u64);
        put_u32s(
            &mut payload,
            &[
                section.region.offset as u32,
                section.alignment,
                0,
                0,
                section.flags,
                section.reserved1,
                section.reserved2,
                0,
            ],
        );
    }
    command(LC_SEGMENT_64, &payload)
}

fn command(kind: u32, payload: &[u8]) -> Vec<u8> {
    let size = (8 + payload.len()).next_multiple_of(8);
    let mut bytes = Vec::with_capacity(size);
    put_u32s(&mut bytes, &[kind, size as u32]);
    bytes.extend_from_slice(payload);
    bytes.resize(size, 0);
    bytes
}

fn fields_command(kind: u32, fields: &[u32]) -> Vec<u8> {
    let mut payload = Vec::new();
    put_u32s(&mut payload, fields);
    command(kind, &payload)
}

fn string_command(kind: u32, fields: &[u32], value: &str) -> Vec<u8> {
    let mut payload = Vec::new();
    put_u32s(&mut payload, fields);
    put_string(&mut payload, value);
    command(kind, &payload)
}

fn data_command(kind: u32, region: Region) -> Vec<u8> {
    fields_command(kind, &[region.offset as u32, region.size as u32])
}

const SIGN_PAGE_SIZE: usize = 4096;
const HASH_SIZE: usize = 32;
const SUPERBLOB_HEADER_SIZE: usize = 20;
const CODE_DIRECTORY_HEADER_SIZE: usize = 88;
const IDENTIFIER: &str = "truss-bootstrap";

fn signature_size(code_limit: usize) -> Check<usize> {
    u32::try_from(code_limit)
        .map_err(|_| "executable code limit exceeds the code-signature format")?;
    code_limit
        .div_ceil(SIGN_PAGE_SIZE)
        .checked_mul(HASH_SIZE)
        .and_then(|hashes| {
            hashes.checked_add(
                SUPERBLOB_HEADER_SIZE + CODE_DIRECTORY_HEADER_SIZE + IDENTIFIER.len() + 1,
            )
        })
        .ok_or_else(|| "executable signature exceeds the address space".into())
}

fn signature_blob(code: &[u8], text_size: usize) -> Check<Vec<u8>> {
    let size = signature_size(code.len())?;
    let mut blob = Vec::new();
    blob.try_reserve_exact(size)
        .map_err(|_| "could not allocate executable code signature")?;
    for field in [
        0xfade_0cc0,
        size as u32,
        1,
        0,
        SUPERBLOB_HEADER_SIZE as u32,
        0xfade_0c02,
        (size - SUPERBLOB_HEADER_SIZE) as u32,
        0x0002_0400,
        0x0002_0002, // exec segment fields, linker-signed ad hoc
        (CODE_DIRECTORY_HEADER_SIZE + IDENTIFIER.len() + 1) as u32,
        CODE_DIRECTORY_HEADER_SIZE as u32,
        0,
        code.len().div_ceil(SIGN_PAGE_SIZE) as u32,
        code.len() as u32,
    ] {
        blob.extend(field.to_be_bytes());
    }
    blob.extend([HASH_SIZE as u8, 2, 0, 12]); // SHA-256, generic platform, 4 KiB pages
    blob.extend([0; 24]); // spare2, scatterOffset, teamOffset, spare3, codeLimit64
    blob.extend(0u64.to_be_bytes()); // executable segment base file offset
    blob.extend((text_size as u64).to_be_bytes());
    blob.extend(1u64.to_be_bytes()); // CS_EXECSEG_MAIN_BINARY
    debug_assert_eq!(
        blob.len(),
        SUPERBLOB_HEADER_SIZE + CODE_DIRECTORY_HEADER_SIZE
    );
    put_string(&mut blob, IDENTIFIER);
    for page in code.chunks(SIGN_PAGE_SIZE) {
        blob.extend(sha256(page).as_bytes());
    }
    debug_assert_eq!(blob.len(), size);
    Ok(blob)
}

fn uleb128(output: &mut Vec<u8>, mut value: u64) {
    loop {
        let chunk = (value & 0x7f) as u8;
        value >>= 7;
        output.push(chunk | if value != 0 { 0x80 } else { 0 });
        if value == 0 {
            break;
        }
    }
}

fn put_name(output: &mut Vec<u8>, name: &str) {
    debug_assert!(name.len() <= 16);
    let length = output.len() + 16;
    output.extend(name.as_bytes());
    output.resize(length, 0);
}

fn put_string(output: &mut Vec<u8>, string: &str) {
    output.extend(string.as_bytes());
    output.push(0);
}

fn put_u16(output: &mut Vec<u8>, value: u16) {
    output.extend(value.to_le_bytes());
}

fn put_u32(output: &mut Vec<u8>, value: u32) {
    output.extend(value.to_le_bytes());
}

fn put_u32s(output: &mut Vec<u8>, fields: &[u32]) {
    for &field in fields {
        put_u32(output, field);
    }
}

fn put_u64(output: &mut Vec<u8>, value: u64) {
    output.extend(value.to_le_bytes());
}

#[cfg(test)]
mod tests {
    use super::*;

    const STUB_SIZE: usize = ARM64.stub_size;
    const VM_PAGE_SIZE: usize = ARM64.page_size;
    use crate::asm::{ExternalCall, assemble};

    const PROOF: &[u8] = b"test build evidence";
    const ENTRY: &str = ".text\n.globl _main\n_main:\n    mov w0, #37\n    ret\n";

    #[test]
    fn plans_images_beyond_the_former_whole_image_ceiling() {
        let evidence_size = 120 * 1024 * 1024 + 1;
        let layout = input_layout(&ARM64, 8, evidence_size, 3).unwrap();
        assert_eq!(layout.text.size, 8);
        assert_eq!(layout.stubs.size, 3 * STUB_SIZE);
        assert_eq!(layout.proof.size, evidence_size);
        assert!(layout.linkedit_start > evidence_size);
        assert!(layout.linkedit_start.is_multiple_of(VM_PAGE_SIZE));
        assert!(signature_size(layout.linkedit_start).is_ok());
    }

    #[test]
    fn rejects_unrepresentable_layout_fields_before_allocating() {
        for (code, proof, imports) in [
            (usize::MAX, 0, 0),
            (4, usize::MAX, 0),
            (4, 0, usize::MAX),
            // Although each proposed input fits a wire field, its aligned
            // link-edit offset would not fit the Mach-O load command.
            (4, u32::MAX as usize - CODE_OFFSET, 0),
        ] {
            assert!(input_layout(&ARM64, code, proof, imports).is_err());
        }
        assert!(align(usize::MAX, VM_PAGE_SIZE).is_err());
        assert!(signature_size(usize::MAX).is_err());
        assert_eq!(input_layout(&ARM64, 4, 0, 0).unwrap().text.end(), CODE_OFFSET + 4);
    }

    #[test]
    fn rejects_invalid_external_branch_locations() {
        let mut object = assemble(ENTRY).unwrap();
        object.external_calls.push(ExternalCall {
            offset: 0,
            symbol: "_write".into(),
        });
        assert_eq!(
            link(&object, PROOF).unwrap_err(),
            "external relocation requires an unpatched BL instruction"
        );

        let mut object = assemble(".text\n.globl _main\n_main:\nbl _write\nret\n").unwrap();
        object.external_calls.push(ExternalCall {
            offset: 0,
            symbol: "_write".into(),
        });
        assert_eq!(
            link(&object, PROOF).unwrap_err(),
            "invalid or duplicate external call location"
        );
        object.external_calls[1].symbol = "_unapproved".into();
        assert_eq!(
            link(&object, PROOF).unwrap_err(),
            "unsupported host import _unapproved"
        );
    }

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    mod macos {
        use super::*;
        use std::{
            fs,
            io::Write,
            os::unix::fs::PermissionsExt,
            path::{Path, PathBuf},
            process::{Command, Output, Stdio},
            time::SystemTime,
        };

        struct Fixture(PathBuf);

        impl Fixture {
            fn new() -> Self {
                let nonce = SystemTime::now()
                    .duration_since(SystemTime::UNIX_EPOCH)
                    .unwrap()
                    .as_nanos();
                let directory = std::env::temp_dir()
                    .join(format!("truss-exec-link-{}-{nonce}", std::process::id()));
                fs::create_dir(&directory).unwrap();
                Self(directory)
            }

            fn executable(&self, name: &str, code: &str) -> PathBuf {
                let object = assemble(code).unwrap();
                let image = link(&object, PROOF).unwrap();
                assert!(image == link(&object, PROOF).unwrap());
                crate::linked::verify(&image, &object, PROOF).unwrap();
                let path = self.0.join(name);
                fs::write(&path, image).unwrap();
                fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
                path
            }
        }

        impl Drop for Fixture {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }

        fn verify_signature(path: &Path) {
            let output = Command::new("/usr/bin/codesign")
                .args(["--verify", "--strict", "--verbose=2"])
                .arg(path)
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
        }

        fn run(path: &Path, input: &[u8]) -> Output {
            let mut child = Command::new(path)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child.stdin.take().unwrap().write_all(input).unwrap();
            child.wait_with_output().unwrap()
        }

        #[test]
        fn writes_and_signs_a_native_executable_without_imports() {
            let fixture = Fixture::new();
            let path = fixture.executable("status", ENTRY);
            verify_signature(&path);
            let output = run(&path, &[]);
            assert_eq!(output.status.code(), Some(37), "{output:?}");
        }

        #[test]
        fn relocates_all_host_imports_in_a_multi_page_image() {
            let fixture = Fixture::new();
            let program = format!(
                ".text\n.globl _main\n.p2align 2\n_truss_function_0:\n\
                 stp x29, x30, [sp, #-16]!\nmov x29, sp\nsub sp, sp, #16\n\
                 bl _getchar\nstrb w0, [sp]\nbl _putchar\n\
                 mov x0, #2\nmov x1, sp\nmov x2, #1\nbl _write\n\
                 mov sp, x29\nldp x29, x30, [sp], #16\nret\n\
                 {}\n_main:\nstp x29, x30, [sp, #-16]!\nmov x29, sp\n\
                 bl _truss_function_0\nmov w0, #0\n\
                 ldp x29, x30, [sp], #16\nret\n",
                "movz x0, #0\n".repeat(VM_PAGE_SIZE / 4 + 1),
            );
            let path = fixture.executable("imports", &program);
            verify_signature(&path);
            let output = run(&path, b"Z");
            assert!(output.status.success(), "{output:?}");
            assert_eq!(output.stdout, b"Z");
            assert_eq!(output.stderr, b"Z");
        }
    }
}
