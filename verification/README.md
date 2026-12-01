# Toolchain verification

The Lean models audit Truss's proof rules and replay, selected compiler lowering and runtime primitives, and the SHA-256 and byte-order operations used for toolchain identities.

The x86-64 macOS host adapters are assembled from [darwin-amd64/amd64.S](darwin-amd64/amd64.S). Run `python3 verification/darwin-amd64/generate-amd64.py` on a Mac with the Apple command line tools to check that both compilers embed the assembled bytes, or pass `--write` after an edit.

Use the Lean version pinned in [lean-toolchain](lean-toolchain) and run from the repository root.

```sh
sh verification/check.sh
```
