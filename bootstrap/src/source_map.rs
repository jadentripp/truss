// Copyright Bret Taylor

//! Resolve linked text addresses against the approved package snapshots.

use std::{fmt::Write as _, ops::Range, path::Path};

use truss::digest::sha256;

use crate::{
    artifact,
    diagnostic::write_json_string,
    ir::Program,
    linked, native,
    package::{Inputs, Loaded, SourceLocation},
    target::Target,
    verify_image,
};

pub(crate) fn text_offset(value: &str) -> Result<usize, String> {
    let offset = match value
        .strip_prefix("0x")
        .or_else(|| value.strip_prefix("0X"))
    {
        Some(digits) => usize::from_str_radix(digits, 16),
        None => value.parse(),
    }
    .map_err(|_| "--text-offset requires a decimal or 0x-prefixed address")?;
    Ok(offset)
}

pub(crate) fn symbolize(
    path: &Path,
    offset: Option<usize>,
    inputs: &Inputs,
    loaded: &Loaded,
    program: &Program,
) -> Result<String, String> {
    let image = artifact::read_bytes(path)?;
    let amd64 = inputs.target == Target::DarwinAmd64;
    if !amd64 && offset.is_some_and(|offset| !offset.is_multiple_of(4)) {
        return Err("--text-offset must be aligned to a four-byte ARM64 instruction".into());
    }
    let (ranges, text, bootstrap) = if amd64 {
        // The bootstrap regenerates and verifies its own image. A self-hosted
        // image names its function ranges, which the call graph binds.
        if crate::macho_amd64::Bound::read(&image).is_ok_and(|bound| bound.self_hosted()) {
            let hosted = crate::macho_amd64::self_hosted(&image, loaded.lock_id, loaded.source_id)?;
            let bound = verify_image::amd64::bind_scoped(&hosted, program)?;
            (bound.linked.ranges, hosted.text.to_vec(), false)
        } else {
            let (ranges, text) = native::darwin_amd64_source_ranges(
                &image,
                program,
                loaded.lock_id,
                loaded.source_id,
            )?;
            (ranges, text, true)
        }
    } else {
        let scoped = linked::scoped_image(&image)?;
        let bootstrap = scoped.image.evidence.starts_with(b"TRUSS\0\0");
        let ranges = if bootstrap {
            native::bootstrap_source_ranges(&image, program, loaded.lock_id, loaded.source_id)?
        } else {
            let approved =
                artifact::approved_scoped_ranges(&scoped, loaded.lock_id, loaded.source_id)?;
            verify_image::bind_scoped(&scoped.image, program, &approved, &scoped.external_calls)?
                .ranges
        };
        (ranges, scoped.image.text.to_vec(), bootstrap)
    };
    let mut selected: Vec<_> = ranges
        .into_iter()
        .filter(|(_, range)| offset.is_none_or(|offset| range.contains(&offset)))
        .collect();
    if let Some(offset) = offset
        && selected.is_empty()
    {
        return Err(format!(
            "__text+{offset:#x} is outside the source-mapped function bodies"
        ));
    }
    selected.sort_unstable_by_key(|(_, range)| range.start);
    let locations =
        inputs.function_locations(loaded, program, selected.iter().map(|(id, _)| *id))?;

    let mut report = format!(
        "{{\"schema\":\"truss-source-map-v1\",\"target\":\"{}\",\
         \"image_sha256\":\"{}\",\"source_sha256\":\"{}\",\"lock_sha256\":\"{}\",\
         \"address_base\":\"__text\",\"functions\":[",
        inputs.target.name(),
        sha256(&image),
        loaded.source_id,
        loaded.lock_id,
    );
    for (index, (id, range)) in selected.iter().enumerate() {
        if index != 0 {
            report.push(',');
        }
        let location = &locations[id];
        write!(
            report,
            "{{\"start\":{},\"end\":{},\"name\":",
            range.start, range.end,
        )
        .unwrap();
        write_json_string(&mut report, &program.functions[*id].name);
        report.push_str(",\"declaration\":{\"path\":");
        write_json_string(&mut report, &location.path);
        write!(
            report,
            ",\"line\":{},\"column\":{}}}}}",
            location.line, location.column,
        )
        .unwrap();
    }
    report.push(']');
    let mut traps = String::new();
    for (id, range) in selected {
        let location = &locations[&id];
        let mut approved = None;
        let (first, step) = if amd64 {
            (range.start + AMD64_TRAP_MARKER_BYTES, 1)
        } else {
            (range.start + TRAP_MARKER_BYTES, 4)
        };
        for at in (first..range.end).step_by(step) {
            if offset.is_some_and(|offset| offset != at) {
                continue;
            }
            let span = if amd64 {
                amd64_trap_source_span(&text, at)
            } else {
                trap_source_span(&text, at)
            };
            let Some(span) = span else {
                continue;
            };
            let base = if bootstrap { 0 } else { location.name_byte };
            let checked_position = |position| {
                base.checked_add(position)
                    .and_then(|position| u32::try_from(position).ok())
                    .ok_or("invalid arithmetic trap source span")
            };
            let (start, end) = (checked_position(span.start)?, checked_position(span.end)?);
            let approved = approved.get_or_insert_with(|| {
                verify_image::arithmetic_source_spans(&program.functions[id])
            });
            if !approved.contains(&(start, end)) {
                return Err("arithmetic trap does not name an approved source expression".into());
            }
            if !traps.is_empty() {
                traps.push(',');
            }
            write_trap(
                &mut traps,
                at,
                &program.functions[id].name,
                location,
                start as usize..end as usize,
            )?;
        }
    }
    if !traps.is_empty() {
        write!(report, ",\"arithmetic_traps\":[{traps}]").unwrap();
    }
    report.push('}');
    Ok(report)
}

const MOVZ_XZR: u32 = 0xd280001f;
const IMMEDIATE: u32 = 0xffff << 5;
pub(crate) const TRAP_SOURCE_TAG: u32 = 21586;
const TRAP_MARKER: u32 = MOVZ_XZR | (TRAP_SOURCE_TAG << 5);
const TRAP_MARKER_BYTES: usize = 20;

fn trap_source_span(text: &[u8], offset: usize) -> Option<Range<usize>> {
    let mut words = text
        .get(offset.checked_sub(TRAP_MARKER_BYTES)?..offset.checked_add(4)?)?
        .as_chunks::<4>()
        .0
        .iter()
        .copied()
        .map(u32::from_le_bytes);
    if words.next()? != TRAP_MARKER {
        return None;
    }
    let mut positions = [0_u32; 2];
    for position in &mut positions {
        let low = words.next()?;
        let high = words.next()?;
        if low & !IMMEDIATE != MOVZ_XZR || high & !IMMEDIATE != MOVZ_XZR {
            return None;
        }
        *position = ((high & IMMEDIATE) << 11) | ((low & IMMEDIATE) >> 5);
    }
    (words.next()? == 0xd4200000).then_some(positions[0] as usize..positions[1] as usize)
}

// An x86-64 debug trap is three long NOPs that carry the tag and the source
// extent in their displacements, then UD2 at the stopped address.
const AMD64_NOP: [u8; 3] = [0x0f, 0x1f, 0x80];
const AMD64_TRAP_MARKER_BYTES: usize = 21;

pub(crate) fn amd64_trap_marker(start: u32, end: u32) -> [u8; AMD64_TRAP_MARKER_BYTES] {
    let mut marker = [0; AMD64_TRAP_MARKER_BYTES];
    for (slot, value) in marker.chunks_exact_mut(7).zip([TRAP_SOURCE_TAG, start, end]) {
        slot[..3].copy_from_slice(&AMD64_NOP);
        slot[3..].copy_from_slice(&value.to_le_bytes());
    }
    marker
}

fn amd64_trap_source_span(text: &[u8], offset: usize) -> Option<Range<usize>> {
    let marker = text.get(offset.checked_sub(AMD64_TRAP_MARKER_BYTES)?..offset)?;
    if text.get(offset..offset + 2)? != [0x0f, 0x0b] {
        return None;
    }
    let mut values = [0_u32; 3];
    for (value, slot) in values.iter_mut().zip(marker.chunks_exact(7)) {
        if slot[..3] != AMD64_NOP {
            return None;
        }
        *value = u32::from_le_bytes(slot[3..].try_into().unwrap());
    }
    (values[0] == TRAP_SOURCE_TAG).then_some(values[1] as usize..values[2] as usize)
}

fn write_trap(
    output: &mut String,
    offset: usize,
    name: &str,
    location: &SourceLocation,
    span: Range<usize>,
) -> Result<(), String> {
    let Range { start, end } = span;
    let expression = location
        .source
        .get(start..end)
        .filter(|expression| !expression.is_empty())
        .ok_or("invalid arithmetic trap source span")?;
    let prefix = &location.source[..start];
    let line = prefix.bytes().filter(|&byte| byte == b'\n').count() + 1;
    let column = prefix.rsplit('\n').next().unwrap().chars().count() + 1;
    write!(output, "{{\"offset\":{offset},\"function\":").unwrap();
    write_json_string(output, name);
    output.push_str(",\"path\":");
    write_json_string(output, &location.path);
    write!(
        output,
        ",\"start\":{start},\"end\":{end},\"line\":{line},\"column\":{column},\"expression\":"
    )
    .unwrap();
    write_json_string(output, expression);
    output.push('}');
    Ok(())
}
