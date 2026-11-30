// Copyright Bret Taylor

//! Dynamic image layout and independent checks for scoped Linux applications.

use super::{
    BASE, DYNAMIC_TAGS, ENTRY, ENTRY_CALL, ENTRY_PROGRAM, PAGE, TEXT, check_header, patch,
    profile::{Destination, Scope},
    put, reaches, read,
    sqlite_adapters::ADAPTERS,
    take, write_header,
};
use crate::{
    elf_amd64::{CallTarget, MAX_TEXT, Object, Syscall},
    linux_sqlite_bundle::{Profile, TargetApproval},
    linux_tls_bundle,
    target::Target,
};
use truss::digest::Digest;

struct Layout {
    locals: [Option<usize>; Syscall::COUNT],
    adapters: Vec<Option<usize>>,
    got_thunks: Vec<usize>,
    end: usize,
    tables: Tables,
}

struct Tables {
    data: usize,
    strings: Vec<u8>,
    names: Vec<u64>,
    tags: [(u64, u64); DYNAMIC_TAGS.len()],
    sym: usize,
    hash: usize,
    rela: usize,
    got: usize,
    pins: usize,
}

impl Layout {
    fn check(object: &Object, scope: Scope, target: Target) -> Result<Self, String> {
        if target != Target::LinuxAmd64 {
            return Err("expected an approved amd64 dynamic application bundle".into());
        }
        if object.text.is_empty()
            || object.text.len() > MAX_TEXT
            || object.functions.first() != Some(&0)
            || object.functions.windows(2).any(|pair| pair[0] >= pair[1])
            || object
                .functions
                .last()
                .is_none_or(|&offset| offset >= object.text.len())
            || object.functions.binary_search(&object.entry).is_err()
        {
            return Err("invalid amd64 dynamic ELF function layout".into());
        }
        let version_probe = matches!(scope, Scope::Sqlite(Profile::Version));
        let mut locals = [None; Syscall::COUNT];
        let mut adapters = vec![None; ADAPTERS.len()];
        let mut imports = 0;
        let mut call_end = 0;
        for call in &object.calls {
            let end = call
                .offset
                .checked_add(5)
                .ok_or("invalid amd64 dynamic ELF call offset")?;
            if call.offset < call_end
                || object.text.get(call.offset..end) != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err("invalid or overlapping amd64 dynamic ELF call".into());
            }
            call_end = end;
            match call.target {
                CallTarget::Local(id) if id < object.functions.len() => (),
                CallTarget::Host(binding) if scope.allowed_host(binding) => {
                    locals[binding as usize] = Some(0);
                }
                CallTarget::SqliteVersion if version_probe => imports |= 1,
                CallTarget::Foreign(binding) => match scope.destination(binding) {
                    Some(Destination::Got(index)) => imports |= 1 << index,
                    Some(Destination::Adapter(index)) => {
                        adapters[index] = Some(0);
                        for &(_, symbol) in ADAPTERS[index].calls {
                            imports |= 1 << symbol;
                        }
                    }
                    None => return Err(format!("unapproved amd64 dynamic ELF call {binding:?}")),
                },
                _ => {
                    return Err(format!(
                        "unapproved amd64 dynamic ELF call {:?}",
                        call.target
                    ));
                }
            }
        }
        if !scope.accepts_imports(imports) {
            return Err("missing amd64 dynamic ELF profile imports".into());
        }
        let mut end = TEXT + object.text.len();
        for binding in Syscall::ORDER {
            let slot = &mut locals[binding as usize];
            if slot.is_some() {
                *slot = Some(take(&mut end, binding.thunk().len()));
            }
        }
        let names = scope.names();
        let got_thunks = names.iter().map(|_| take(&mut end, 6)).collect();
        for (offset, template) in adapters.iter_mut().zip(ADAPTERS) {
            if offset.is_some() {
                *offset = Some(take(&mut end, template.bytes.len()));
            }
        }
        if version_probe && end > PAGE {
            return Err("amd64 SQLite version text exceeds its executable page".into());
        }
        let tables = Tables::new(
            scope,
            end.div_ceil(PAGE).max(scope.minimum_text_pages()) * PAGE,
            &names,
        )?;
        Ok(Self {
            locals,
            adapters,
            got_thunks,
            end,
            tables,
        })
    }

    fn destination(&self, object: &Object, scope: Scope, target: CallTarget) -> usize {
        match target {
            CallTarget::Local(id) => TEXT + object.functions[id],
            CallTarget::Host(binding) => self.locals[binding as usize].unwrap(),
            CallTarget::SqliteVersion => self.got_thunks[0],
            CallTarget::Foreign(binding) => match scope.destination(binding).unwrap() {
                Destination::Got(index) => self.got_thunks[index],
                Destination::Adapter(index) => self.adapters[index].unwrap(),
            },
            // Planning admits only the Linux call targets above.
            CallTarget::Adapter(_) => unreachable!("macOS adapter call in a Linux image"),
        }
    }
}

impl Tables {
    fn new(scope: Scope, data: usize, symbols: &[&str]) -> Result<Self, String> {
        let offsets = match scope {
            Scope::Sqlite(Profile::Lifecycle) => [0x200, 0x300, 0x320, 0x390, 0x3c0],
            Scope::Sqlite(Profile::Query | Profile::Tool) => [0x400, 0x600, 0x660, 0x800, 0x8a0],
            Scope::Sqlite(Profile::Shared) => [0x400, 0x600, 0x660, 0x840, 0x900],
            Scope::Tls => [0x400, 0x600, 0x660, 0x800, 0x900],
            Scope::Sqlite(Profile::Version) => [0x200, 0x240, 0x260, 0x280, 0x2a0],
        };
        let [sym, hash, rela, got, pins] = offsets.map(|offset| data + offset);
        let mut strings = vec![0];
        let mut append = |value: &str| {
            let at = strings.len() as u64;
            strings.extend(value.bytes().chain([0]));
            at
        };
        let names: Vec<_> = symbols.iter().map(|name| append(name)).collect();
        let dependency = append(scope.dependency());
        let rpath = append("$ORIGIN");
        let count = names.len();
        if data + 0x100 + strings.len() > sym
            || sym + 24 * (count + 1) > hash
            || hash + 4 * (4 + count) > rela
            || rela + 24 * count > got
            || got + 8 * count > pins
            || pins + 128 > data + PAGE
        {
            return Err("amd64 dynamic ELF dynamic table exceeds its approved extent".into());
        }
        let mut tags = DYNAMIC_TAGS;
        for (tag, value) in &mut tags {
            *value = match *tag {
                1 => dependency,
                15 => rpath,
                4 => BASE + hash as u64,
                5 => BASE + (data + 0x100) as u64,
                6 => BASE + sym as u64,
                10 => strings.len() as u64,
                7 => BASE + rela as u64,
                8 => (24 * count) as u64,
                _ => *value,
            };
        }
        Ok(Self {
            data,
            strings,
            names,
            tags,
            sym,
            hash,
            rela,
            got,
            pins,
        })
    }

    fn write(&self, image: &mut [u8], evidence: [Digest; 4]) {
        for (index, (tag, value)) in self.tags.into_iter().enumerate() {
            put(image, self.data + 16 * index, 8, tag);
            put(image, self.data + 16 * index + 8, 8, value);
        }
        let at = self.data + 0x100;
        image[at..at + self.strings.len()].copy_from_slice(&self.strings);
        put(image, self.hash, 4, 1);
        put(image, self.hash + 4, 4, (self.names.len() + 1) as u64);
        for (index, name) in self.names.iter().enumerate() {
            let symbol = self.sym + 24 * (index + 1);
            put(image, symbol, 4, *name);
            image[symbol + 4] = 0x12; // Undefined global function.
            put(
                image,
                self.rela + 24 * index,
                8,
                BASE + (self.got + 8 * index) as u64,
            );
            put(
                image,
                self.rela + 24 * index + 8,
                8,
                ((index as u64 + 1) << 32) | 6,
            );
        }
        for (index, digest) in evidence.into_iter().enumerate() {
            let start = self.pins + 32 * index;
            image[start..start + 32].copy_from_slice(digest.as_bytes());
        }
    }

    fn check(&self, image: &[u8], evidence: [Digest; 4]) -> Result<(), String> {
        for (index, (tag, value)) in self.tags.into_iter().enumerate() {
            let offset = self.data + 16 * index;
            if read(image, offset, 8) != tag || read(image, offset + 8, 8) != value {
                return Err("changed amd64 dynamic ELF dynamic tags".into());
            }
        }
        let strings = self.data + 0x100;
        let strings_end = strings + self.strings.len();
        if image[strings..strings_end] != self.strings
            || read(image, self.hash, 4) != 1
            || read(image, self.hash + 4, 4) != (self.names.len() + 1) as u64
        {
            return Err("changed amd64 dynamic ELF dynamic names or hash".into());
        }
        let count = self.names.len();
        for (index, name) in self.names.iter().enumerate() {
            let symbol = self.sym + 24 * (index + 1);
            let reloc = self.rela + 24 * index;
            if read(image, symbol, 4) != *name
                || image[symbol + 4] != 0x12
                || !zero(image, symbol + 5, symbol + 24)
                || read(image, reloc, 8) != BASE + (self.got + 8 * index) as u64
                || read(image, reloc + 8, 8) != ((index as u64 + 1) << 32) | 6
                || read(image, reloc + 16, 8) != 0
            {
                return Err("changed amd64 dynamic ELF import symbol or relocation".into());
            }
        }
        for (start, end) in [
            (self.data + 16 * self.tags.len(), strings),
            (strings_end, self.sym + 24), // Includes the undefined null symbol.
            (self.sym + 24 * (count + 1), self.hash),
            (self.hash + 8, self.rela), // Empty SysV lookup chains and table padding.
            (self.rela + 24 * count, self.pins), // GOT is entirely zero before loader binding.
            (self.pins + 128, self.data + PAGE),
        ] {
            if !zero(image, start, end) {
                return Err("changed amd64 dynamic ELF dynamic padding or GOT".into());
            }
        }
        for (index, digest) in evidence.into_iter().enumerate() {
            let start = self.pins + 32 * index;
            if &image[start..start + 32] != digest.as_bytes() {
                return Err("changed amd64 dynamic ELF evidence pins".into());
            }
        }
        Ok(())
    }
}

fn zero(image: &[u8], start: usize, end: usize) -> bool {
    image[start..end].iter().all(|&byte| byte == 0)
}

fn pins(approval: &TargetApproval, source: Digest) -> [Digest; 4] {
    let approval = &approval.evidence;
    [approval.lock, approval.package, approval.sqlite, source]
}

pub(crate) fn link_profile(
    object: &Object,
    approval: &TargetApproval,
    source: Digest,
) -> Result<Vec<u8>, String> {
    let profile = approval.evidence.profile;
    link_scoped(
        object,
        Scope::Sqlite(profile),
        approval.target,
        pins(approval, source),
    )
}

pub(crate) fn link_tls(
    object: &Object,
    approval: &linux_tls_bundle::TargetApproval,
    source: Digest,
) -> Result<Vec<u8>, String> {
    let evidence = approval.evidence;
    link_scoped(
        object,
        Scope::Tls,
        approval.target,
        [evidence.lock, evidence.package, evidence.engine, source],
    )
}

fn link_scoped(
    object: &Object,
    scope: Scope,
    target: Target,
    evidence: [Digest; 4],
) -> Result<Vec<u8>, String> {
    let layout = Layout::check(object, scope, target)?;
    let mut image = vec![0; layout.tables.data + PAGE];
    write_header(&mut image, layout.end, layout.tables.data);
    image[ENTRY..TEXT].copy_from_slice(&ENTRY_PROGRAM);
    patch(
        &mut image,
        ENTRY_CALL + 1..ENTRY_CALL + 5,
        TEXT + object.entry,
    )?;
    image[TEXT..TEXT + object.text.len()].copy_from_slice(&object.text);
    for call in &object.calls {
        let site = TEXT + call.offset;
        patch(
            &mut image,
            site + 1..site + 5,
            layout.destination(object, scope, call.target),
        )?;
    }
    for binding in Syscall::ORDER {
        if let Some(offset) = layout.locals[binding as usize] {
            let bytes = binding.thunk();
            image[offset..offset + bytes.len()].copy_from_slice(bytes);
        }
    }
    for (index, &offset) in layout.got_thunks.iter().enumerate() {
        image[offset..offset + 2].copy_from_slice(&[0xff, 0x25]);
        patch(
            &mut image,
            offset + 2..offset + 6,
            layout.tables.got + 8 * index,
        )?;
    }
    for (&offset, template) in layout.adapters.iter().zip(ADAPTERS) {
        if let Some(offset) = offset {
            image[offset..offset + template.bytes.len()].copy_from_slice(template.bytes);
            for &(at, symbol) in template.calls {
                patch(
                    &mut image,
                    offset + at + 1..offset + at + 5,
                    layout.got_thunks[symbol],
                )?;
            }
        }
    }
    layout.tables.write(&mut image, evidence);
    Ok(image)
}

fn check_call_bytes(
    text: &[u8],
    offset: usize,
    raw: &[u8],
    calls: impl Iterator<Item = (usize, usize)>,
) -> bool {
    let mut start = 0;
    for (site, destination) in calls {
        if text[offset + start..offset + site + 1] != raw[start..site + 1]
            || !reaches(text, offset + site, 5, destination)
        {
            return false;
        }
        start = site + 5;
    }
    text[offset + start..offset + raw.len()] == raw[start..]
}

pub(crate) fn verify_profile(
    image: &[u8],
    object: &Object,
    approval: &TargetApproval,
    source: Digest,
) -> Result<(), String> {
    let profile = approval.evidence.profile;
    verify_scoped(
        image,
        object,
        Scope::Sqlite(profile),
        approval.target,
        pins(approval, source),
    )
}

pub(crate) fn verify_tls(
    image: &[u8],
    object: &Object,
    approval: &linux_tls_bundle::TargetApproval,
    source: Digest,
) -> Result<(), String> {
    let evidence = approval.evidence;
    verify_scoped(
        image,
        object,
        Scope::Tls,
        approval.target,
        [evidence.lock, evidence.package, evidence.engine, source],
    )
}

fn verify_scoped(
    image: &[u8],
    object: &Object,
    scope: Scope,
    target: Target,
    evidence: [Digest; 4],
) -> Result<(), String> {
    let layout = Layout::check(object, scope, target)?;
    check_header(image, layout.end, layout.tables.data, object.entry)?;
    if !check_call_bytes(
        image,
        TEXT,
        &object.text,
        object
            .calls
            .iter()
            .map(|call| (call.offset, layout.destination(object, scope, call.target))),
    ) {
        return Err("changed amd64 dynamic ELF caller instructions or call target".into());
    }
    check_thunks(image, &layout)?;
    layout.tables.check(image, evidence)
}

fn check_thunks(image: &[u8], layout: &Layout) -> Result<(), String> {
    for binding in Syscall::ORDER {
        if let Some(offset) = layout.locals[binding as usize] {
            let thunk = binding.thunk();
            if &image[offset..offset + thunk.len()] != thunk {
                return Err(format!("changed amd64 dynamic ELF local thunk {binding:?}"));
            }
        }
    }
    for (index, &offset) in layout.got_thunks.iter().enumerate() {
        if image[offset..offset + 2] != [0xff, 0x25]
            || !reaches(image, offset, 6, layout.tables.got + 8 * index)
        {
            return Err("changed amd64 dynamic ELF GOT thunk".into());
        }
    }
    for (&offset, template) in layout.adapters.iter().zip(ADAPTERS) {
        if let Some(offset) = offset {
            if !check_call_bytes(
                image,
                offset,
                template.bytes,
                template
                    .calls
                    .iter()
                    .map(|&(at, symbol)| (at, layout.got_thunks[symbol])),
            ) {
                return Err(format!(
                    "changed amd64 dynamic ELF adapter {:?}",
                    template.binding
                ));
            }
        }
    }
    if !zero(image, layout.end, layout.tables.data) {
        return Err("changed amd64 dynamic ELF executable padding".into());
    }
    Ok(())
}

pub(crate) fn seal_sqlite_candidate(
    image: &mut [u8],
    object: &Object,
    approval: &TargetApproval,
    source: Digest,
) -> Result<(), String> {
    seal_candidate(
        image,
        object,
        Scope::Sqlite(approval.evidence.profile),
        approval.target,
        pins(approval, source),
    )
}

pub(crate) fn seal_tls_candidate(
    image: &mut [u8],
    object: &Object,
    approval: &linux_tls_bundle::TargetApproval,
    source: Digest,
) -> Result<(), String> {
    let evidence = approval.evidence;
    seal_candidate(
        image,
        object,
        Scope::Tls,
        approval.target,
        [evidence.lock, evidence.package, evidence.engine, source],
    )
}

fn seal_candidate(
    image: &mut [u8],
    checked: &Object,
    scope: Scope,
    target: Target,
    evidence: [Digest; 4],
) -> Result<(), String> {
    let mut layout = Layout::check(checked, scope, target)?;
    let mut candidate_evidence = evidence;
    candidate_evidence[0] = Digest::from_bytes([0; 32]);
    candidate_evidence[2] = Digest::from_bytes([0; 32]);

    // The trusted producer has a separate lowering. Derive its RX extent
    // independently, with the thunk ordering and bytes fixed by checked scope.
    const RX_EXTENT: usize = 64 + 2 * 56 + 32;
    if image.len() < TEXT {
        return Err("truncated self-hosted amd64 native candidate".into());
    }
    let end = usize::try_from(read(image, RX_EXTENT, 8))
        .map_err(|_| "amd64 native candidate exceeds its executable extent")?;
    let original_tail = TEXT + checked.text.len();
    let tail_bytes = layout.end - original_tail;
    let text_end = end
        .checked_sub(tail_bytes)
        .filter(|&end| end > TEXT && end - TEXT <= MAX_TEXT)
        .ok_or("invalid amd64 native candidate executable extent")?;
    if matches!(scope, Scope::Sqlite(Profile::Version)) && end > PAGE {
        return Err("amd64 SQLite version candidate exceeds one executable page".into());
    }
    let shift = |offset: &mut usize| *offset = text_end + (*offset - original_tail);
    for offset in layout.locals.iter_mut().flatten() {
        shift(offset);
    }
    for offset in &mut layout.got_thunks {
        shift(offset);
    }
    for offset in layout.adapters.iter_mut().flatten() {
        shift(offset);
    }
    layout.end = end;
    layout.tables = Tables::new(
        scope,
        end.div_ceil(PAGE).max(scope.minimum_text_pages()) * PAGE,
        &scope.names(),
    )?;

    let after_call = ENTRY_CALL + 5;
    let displacement = i32::from_le_bytes(image[after_call - 4..after_call].try_into().unwrap());
    let entry = after_call
        .checked_add_signed(displacement as isize)
        .filter(|&entry| (TEXT..text_end).contains(&entry))
        .ok_or("amd64 native candidate entry is outside the compiler text")?;
    check_header(image, end, layout.tables.data, entry - TEXT)?;
    check_thunks(image, &layout)?;
    layout.tables.check(image, candidate_evidence)?;

    for index in [0, 2] {
        let offset = layout.tables.pins + index * 32;
        image[offset..offset + 32].copy_from_slice(evidence[index].as_bytes());
    }
    layout.tables.check(image, evidence)
}
