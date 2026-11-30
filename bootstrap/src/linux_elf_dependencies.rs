// Copyright Bret Taylor

//! Target identities and bounded dynamic table audit for Linux shared libraries.

use crate::target::Target;

#[derive(Clone, Copy)]
pub(crate) struct LinuxElfAbi {
    pub(crate) machine: u16,
    pub(crate) loader: &'static str,
    pub(crate) interpreter: &'static [u8],
}

pub(crate) const ARM64: LinuxElfAbi = LinuxElfAbi {
    machine: 183,
    loader: "ld-linux-aarch64.so.1",
    interpreter: b"/lib/ld-linux-aarch64.so.1\0",
};
pub(crate) const AMD64: LinuxElfAbi = LinuxElfAbi {
    machine: 62,
    loader: "ld-linux-x86-64.so.2",
    interpreter: b"/lib64/ld-linux-x86-64.so.2\0",
};

pub(crate) const fn linux_elf_abi(target: Target) -> Option<LinuxElfAbi> {
    match target {
        Target::LinuxArm64 => Some(ARM64),
        Target::LinuxAmd64 => Some(AMD64),
        Target::DarwinArm64 | Target::DarwinAmd64 => None,
    }
}

fn read(input: &[u8], start: usize, width: usize) -> u64 {
    let mut output = [0; 8];
    output[..width].copy_from_slice(&input[start..start + width]);
    u64::from_le_bytes(output)
}

fn region(image: &[u8], offset: u64, size: u64) -> Option<&[u8]> {
    let from = usize::try_from(offset).ok()?;
    let to = usize::try_from(offset.checked_add(size)?).ok()?;
    image.get(from..to)
}

fn mapping<'a>(image: &'a [u8], headers: &[u8], address: u64, size: u64) -> Option<&'a [u8]> {
    for row in headers.chunks_exact(56) {
        if read(row, 0, 4) != 1 {
            continue;
        }
        if let Some(relative) = address.checked_sub(read(row, 16, 8)) {
            if relative.checked_add(size)? <= read(row, 32, 8) {
                return region(image, read(row, 8, 8).checked_add(relative)?, size);
            }
        }
    }
    None
}

pub(crate) fn check_image(
    target: Target,
    image: &[u8],
    soname: &[u8],
    permitted: &[&[u8]],
) -> Option<()> {
    let abi = linux_elf_abi(target)?;
    if image.len() < 64
        || &image[..7] != b"\x7fELF\x02\x01\x01"
        || image[16..18] != [3, 0]
        || read(image, 18, 2) != u64::from(abi.machine)
        || read(image, 54, 2) != 56
    {
        return None;
    }
    let count = read(image, 56, 2);
    if count == 0 || count > 64 {
        return None;
    }
    let headers = region(image, read(image, 32, 8), count * 56)?;
    if target == Target::LinuxAmd64 {
        // Most DSOs have no interpreter. An executable DSO such as libc
        // must name the same interpreter as the pinned AMD64 ABI.
        let mut interpreters = headers.chunks_exact(56).filter(|row| read(row, 0, 4) == 3);
        if let Some(row) = interpreters.next()
            && (interpreters.next().is_some()
                || region(image, read(row, 8, 8), read(row, 32, 8))? != abi.interpreter)
        {
            return None;
        }
    }
    let mut tables = headers.chunks_exact(56).filter(|row| read(row, 0, 4) == 2);
    let table = tables.next()?;
    if tables.next().is_some() {
        return None;
    }
    let size = read(table, 32, 8);
    if size == 0 || size > 16 * 1024 || !size.is_multiple_of(16) {
        return None;
    }
    let table_contents = region(image, read(table, 8, 8), size)?;
    if !std::ptr::eq(
        table_contents,
        mapping(image, headers, read(table, 16, 8), size)?,
    ) {
        return None;
    }
    let mut strings = None;
    let mut string_bytes = None;
    let mut library = None;
    let mut dependencies = Vec::new();
    let mut terminated = false;
    for row in table_contents.chunks_exact(16) {
        let tag = read(row, 0, 8);
        let value = read(row, 8, 8);
        match tag {
            0 => {
                terminated = value == 0;
                break;
            }
            1 => dependencies.push(value),
            5 if strings.is_none() => strings = Some(value),
            10 if string_bytes.is_none() => string_bytes = Some(value),
            14 if library.is_none() => library = Some(value),
            5 | 10 | 14 | 15 | 29 | 0x6fff_fefa..=0x6fff_fefc | 0x7fff_fffd | 0x7fff_ffff => {
                return None;
            }
            _ => (),
        }
    }
    if !terminated || dependencies.len() != permitted.len() {
        return None;
    }
    let names = mapping(image, headers, strings?, string_bytes?)?;
    let lookup = |offset: u64| {
        let tail = names.get(usize::try_from(offset).ok()?..)?;
        tail.get(..tail.iter().position(|&byte| byte == 0)?)
    };
    if lookup(library?)? != soname {
        return None;
    }
    let actual = dependencies
        .into_iter()
        .map(lookup)
        .collect::<Option<Vec<_>>>()?;
    if actual != permitted {
        return None;
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const TABLE: usize = 0x100;
    const INTERPRETER: usize = 0x200;
    const STRINGS: usize = 0x300;

    fn put(image: &mut [u8], offset: usize, bytes: &[u8]) {
        image[offset..offset + bytes.len()].copy_from_slice(bytes);
    }

    fn library(
        abi: LinuxElfAbi,
        soname: &[u8],
        needed: &[&[u8]],
        interpreter: Option<&[u8]>,
    ) -> Vec<u8> {
        let mut image = vec![0; 1024];
        put(&mut image, 0, b"\x7fELF\x02\x01\x01");
        put(&mut image, 16, &3_u16.to_le_bytes());
        put(&mut image, 18, &abi.machine.to_le_bytes());
        put(&mut image, 20, &1_u32.to_le_bytes());
        put(&mut image, 32, &64_u64.to_le_bytes());
        put(&mut image, 52, &64_u16.to_le_bytes());
        put(&mut image, 54, &56_u16.to_le_bytes());
        put(
            &mut image,
            56,
            &(if interpreter.is_some() { 3_u16 } else { 2 }).to_le_bytes(),
        );

        let mut strings = vec![0];
        let mut add_name = |name: &[u8]| {
            let offset = strings.len() as u64;
            strings.extend_from_slice(name);
            strings.push(0);
            offset
        };
        let mut table: Vec<_> = needed.iter().map(|name| (1_u64, add_name(name))).collect();
        table.push((14, add_name(soname)));
        table.push((5, STRINGS as u64));
        table.push((10, strings.len() as u64));
        table.push((0, 0));
        let image_len = image.len();
        let mut header = |index: usize, kind: u32, offset: usize, size: usize| {
            let base = 64 + 56 * index;
            put(&mut image, base, &kind.to_le_bytes());
            for field in [8, 16, 24] {
                put(&mut image, base + field, &(offset as u64).to_le_bytes());
            }
            for field in [32, 40] {
                put(&mut image, base + field, &(size as u64).to_le_bytes());
            }
        };
        header(0, 1, 0, image_len);
        header(1, 2, TABLE, 16 * table.len());
        if let Some(interpreter) = interpreter {
            header(2, 3, INTERPRETER, interpreter.len());
            put(&mut image, INTERPRETER, interpreter);
        }
        for (index, (tag, value)) in table.into_iter().enumerate() {
            let base = TABLE + 16 * index;
            put(&mut image, base, &tag.to_le_bytes());
            put(&mut image, base + 8, &value.to_le_bytes());
        }
        put(&mut image, STRINGS, &strings);
        image
    }

    #[test]
    fn checks_machine_and_ordered_needed_names_for_each_target() {
        let soname = b"libsqlite3.so.0";
        for (target, other, abi, dependencies) in [
            (
                Target::LinuxArm64,
                Target::LinuxAmd64,
                ARM64,
                &[
                    b"libm.so.6".as_slice(),
                    b"libc.so.6",
                    ARM64.loader.as_bytes(),
                ][..],
            ),
            (
                Target::LinuxAmd64,
                Target::LinuxArm64,
                AMD64,
                &[b"libm.so.6".as_slice(), b"libc.so.6"][..],
            ),
        ] {
            let image = library(abi, soname, dependencies, None);
            assert!(check_image(target, &image, soname, dependencies).is_some());
            assert!(check_image(other, &image, soname, dependencies).is_none());
            assert!(check_image(Target::DarwinArm64, &image, soname, dependencies).is_none());

            let mut needed_changed = image.clone();
            let first = needed_changed[TABLE + 8..TABLE + 16].to_vec();
            needed_changed.copy_within(TABLE + 24..TABLE + 32, TABLE + 8);
            put(&mut needed_changed, TABLE + 24, &first);
            assert!(check_image(target, &needed_changed, soname, dependencies).is_none());

            let mut runpath = image;
            put(&mut runpath, TABLE, &29_u64.to_le_bytes());
            assert!(check_image(target, &runpath, soname, dependencies).is_none());
        }
    }

    #[test]
    fn checks_amd64_loader_soname_and_executable_dso_interpreter() {
        let target = Target::LinuxAmd64;
        let loader = library(AMD64, AMD64.loader.as_bytes(), &[], None);
        assert!(check_image(target, &loader, AMD64.loader.as_bytes(), &[]).is_some());
        assert!(check_image(target, &loader, ARM64.loader.as_bytes(), &[]).is_none());

        let soname = b"libc.so.6";
        let needed = &[AMD64.loader.as_bytes()];
        let correct = library(AMD64, soname, needed, Some(AMD64.interpreter));
        assert!(check_image(target, &correct, soname, needed).is_some());
        let incorrect = library(AMD64, soname, needed, Some(ARM64.interpreter));
        assert!(check_image(target, &incorrect, soname, needed).is_none());
        let wrong_loader = library(
            AMD64,
            soname,
            &[ARM64.loader.as_bytes()],
            Some(AMD64.interpreter),
        );
        assert!(check_image(target, &wrong_loader, soname, needed).is_none());
    }
}
