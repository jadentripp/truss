#!/usr/bin/env python3
# Copyright Bret Taylor
"""Assemble the x86-64 macOS host adapters into their checked-in byte tables.

The adapters are small C functions that project a Truss host operation onto
libSystem with the SysV calling convention. This script compiles them with the
Apple command line tools, extracts each function's bytes and loader-bound call
sites from the relocatable object, and writes the Rust and Truss tables that the
two compilers embed. Run it on an Intel or Apple Silicon Mac after editing
bootstrap/src/darwin_amd64/adapters.c:

    python3 tools/generate-darwin-amd64-adapters.py

Use --check to compare the committed tables with a fresh build.
"""

import os
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SOURCE = os.path.join(ROOT, "bootstrap/src/darwin_amd64/adapters.c")
RUST = os.path.join(ROOT, "bootstrap/src/darwin_amd64/adapters.rs")
PREFIX = "_truss_"
FLAGS = [
    "-target", "x86_64-apple-macos12", "-c", "-O2", "-std=c11",
    "-fno-builtin", "-fno-stack-protector", "-fno-stack-check",
    "-fno-asynchronous-unwind-tables", "-fno-unwind-tables", "-fno-jump-tables",
    "-fomit-frame-pointer", "-fno-vectorize", "-fno-slp-vectorize", "-mno-sse3",
    "-fno-common", "-fvisibility=default", "-Wall", "-Wextra", "-Werror",
    "-Wno-unused-parameter", "-Wno-deprecated-declarations",
]
X86_64_RELOC_SIGNED = 1
X86_64_RELOC_BRANCH = 2


def fail(message):
    sys.exit(f"generate-darwin-amd64-adapters: {message}")


def compile_object():
    with tempfile.TemporaryDirectory() as work:
        output = os.path.join(work, "adapters.o")
        if subprocess.run(["clang", *FLAGS, SOURCE, "-o", output]).returncode != 0:
            fail("clang rejected adapters.c")
        with open(output, "rb") as file:
            return file.read()


def parse(data):
    magic, _cpu, _sub, filetype, ncmds, _size, _flags, _ = struct.unpack_from("<8I", data, 0)
    if magic != 0xFEEDFACF or filetype != 1:
        fail("expected a 64-bit relocatable object")
    offset = 32
    text = None
    symbols = []
    for _ in range(ncmds):
        command, size = struct.unpack_from("<2I", data, offset)
        if command == 0x19:  # LC_SEGMENT_64
            nsects = struct.unpack_from("<I", data, offset + 64)[0]
            for index in range(nsects):
                at = offset + 72 + 80 * index
                name = data[at:at + 16].rstrip(b"\0").decode()
                segment = data[at + 16:at + 32].rstrip(b"\0").decode()
                address, extent, file_offset, _align, reloff, nreloc = struct.unpack_from(
                    "<QQIIII", data, at + 32)
                if (segment, name) == ("__TEXT", "__text"):
                    text = (index + 1, address, extent, file_offset, reloff, nreloc)
                elif extent != 0:
                    fail(f"adapter source produced data in {segment},{name}; "
                         "keep adapters free of constants and static storage")
        elif command == 0x02:  # LC_SYMTAB
            symoff, nsyms, stroff, _strsize = struct.unpack_from("<4I", data, offset + 8)
            for index in range(nsyms):
                strx, kind, section, _desc, value = struct.unpack_from(
                    "<IBBHQ", data, symoff + 16 * index)
                end = data.index(b"\0", stroff + strx)
                symbols.append((data[stroff + strx:end].decode(), kind, section, value))
        offset += size
    if text is None:
        fail("missing __TEXT,__text")
    section, address, extent, file_offset, reloff, nreloc = text
    code = data[file_offset:file_offset + extent]
    functions = sorted(
        (value - address, name) for name, kind, sect, value in symbols
        if sect == section and kind & 0x0E == 0x0E and not name.startswith("L"))
    relocations = []
    names = {name for _, name in functions}
    for index in range(nreloc):
        where, packed = struct.unpack_from("<iI", data, reloff + 8 * index)
        number, pcrel, length, extern, kind = (
            packed & 0xFFFFFF, (packed >> 24) & 1, (packed >> 25) & 3,
            (packed >> 27) & 1, packed >> 28)
        name = symbols[number][0] if extern else f"section {number}"
        local = extern and name in names
        if kind == X86_64_RELOC_SIGNED and pcrel and length == 2 and local:
            # The address of a callback within the same adapter.
            if code[where:where + 4] != b"\0\0\0\0":
                fail(f"address of {name} at {where:#x} carries an addend")
        elif not (kind == X86_64_RELOC_BRANCH and pcrel and length == 2 and extern
                  and (symbols[number][2] == 0 or local)):
            fail(f"unsupported relocation type {kind} at {where:#x} against {name}; "
                 "adapters may only call loader-bound functions and their own bodies")
        elif code[where:where + 4] != b"\0\0\0\0" or not branch(code, where):
            fail(f"relocation at {where:#x} is not a direct call or tail call")
        relocations.append((where, name))
    pieces = {}
    for index, (start, name) in enumerate(functions):
        end = functions[index + 1][0] if index + 1 < len(functions) else extent
        calls = sorted((where - start, symbol) for where, symbol in relocations
                       if start <= where < end)
        pieces[name] = (strip_padding(code[start:end], calls), calls)
    adapters = []
    for name in sorted(pieces):
        if not name.startswith(PREFIX):
            continue
        # An adapter carries the bodies it calls, so every blob stays
        # self-contained and position independent.
        body = bytearray()
        placed = {}
        pending = [name]
        order = []
        while pending:
            piece = pending.pop(0)
            if piece in placed:
                continue
            placed[piece] = len(body)
            order.append(piece)
            body += pieces[piece][0]
            pending += [symbol for _, symbol in pieces[piece][1] if symbol in pieces]
        calls = []
        for piece in order:
            base = placed[piece]
            for where, symbol in pieces[piece][1]:
                if symbol in pieces:
                    if symbol.startswith(PREFIX):
                        fail(f"{piece} calls the adapter {symbol}")
                    distance = placed[symbol] - (base + where + 4)
                    body[base + where:base + where + 4] = struct.pack("<i", distance)
                else:
                    calls.append((base + where, symbol))
        operation = name[len(PREFIX):]
        if operation.startswith("adapter_"):
            operation = "truss_" + operation[len("adapter_"):]
        adapters.append((operation, bytes(body), sorted(calls)))
    return sorted(adapters)


def branch(code, where):
    """Whether the rel32 field at `where` belongs to a call, jump, or conditional jump."""
    if code[where - 1] in (0xE8, 0xE9):
        return True
    return where >= 2 and code[where - 2] == 0x0F and 0x80 <= code[where - 1] <= 0x8F


def strip_padding(body, calls):
    """Remove the multi-byte NOP padding that aligns the following function."""
    last = max((where + 4 for where, _ in calls), default=0)
    nops = [b"\x66\x2e\x0f\x1f\x84\x00\x00\x00\x00\x00", b"\x0f\x1f\x84\x00\x00\x00\x00\x00",
            b"\x0f\x1f\x80\x00\x00\x00\x00", b"\x66\x0f\x1f\x44\x00\x00", b"\x0f\x1f\x44\x00\x00",
            b"\x0f\x1f\x40\x00", b"\x0f\x1f\x00", b"\x66\x90", b"\x90", b"\x66"]
    changed = True
    while changed:
        changed = False
        for nop in nops:
            if body.endswith(nop) and len(body) - len(nop) >= last and len(body) > len(nop):
                body = body[:-len(nop)]
                changed = True
                break
    return body


def rust(adapters):
    lines = [
        "// Copyright Bret Taylor",
        "",
        "//! Generated by tools/generate-darwin-amd64-adapters.py from adapters.c.",
        "//! Do not edit by hand.",
        "",
        "use super::Adapter;",
        "",
        f"pub(super) const ADAPTERS: [Adapter; {len(adapters)}] = [",
    ]
    for name, body, calls in adapters:
        lines.append("    Adapter {")
        lines.append(f'        name: "{name}",')
        lines.append("        code: &[")
        for start in range(0, len(body), 16):
            chunk = ", ".join(f"0x{byte:02x}" for byte in body[start:start + 16])
            lines.append(f"            {chunk},")
        lines.append("        ],")
        if calls:
            lines.append("        calls: &[")
            for where, symbol in calls:
                lines.append(f'            ({where}, "{symbol}"),')
            lines.append("        ],")
        else:
            lines.append("        calls: &[],")
        lines.append("    },")
    lines.append("];")
    return "\n".join(lines) + "\n"


def main():
    check = sys.argv[1:] == ["--check"]
    if sys.argv[1:] and not check:
        fail("usage: generate-darwin-amd64-adapters.py [--check]")
    adapters = parse(compile_object())
    outputs = {RUST: rust(adapters)}
    for path, content in outputs.items():
        if check:
            with open(path) as file:
                if file.read() != content:
                    fail(f"{os.path.relpath(path, ROOT)} is stale")
        else:
            with open(path, "w") as file:
                file.write(content)
    print(f"{len(adapters)} adapters")


if __name__ == "__main__":
    main()
