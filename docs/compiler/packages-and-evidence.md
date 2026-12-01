# Packages and evidence

## Packages and source layout

A package publishes proofs at `package.proof` beside the manifest for its sources. For a provider with private variants, the public root owns `package.truss` and the target locks. The selected private directory supplies the manifest, sources, and proof for that implementation. A contract publishes its proved public lemmas, a provider publishes conformance and an application can publish its own function proofs. Coverage includes every public provider operation and the model obligations and helper declarations it needs, even when a consumer calls only one operation. An empty claim table represents a checked declaration-only package when the checker reconstructs an empty inventory. [Author a provider with variants](../language/07-packages-and-providers.md#select-a-provider-across-targets)

| Identity | What it selects |
| --- | --- |
| Release coordinate | A package ID and exact version. |
| Source and distribution pins | The exact package sources and evidence bytes. Two derivations of one judgment can have different evidence pins. |
| Public theorem | The nominal interface, typed statement, binders, effects and referenced definitions. |
| Proof subject | The precise typed declaration, applicable rules, implementation and semantic dependencies for a claim. |
| Native realization | Approved target bytes, layout, ABI and relocations. |
| Validation receipt | A checked result for those inputs under the accepting checker's policy. |

A package's lock pins its dependencies and excludes its own output proof. An importer's lock pins the selected release sources and evidence. Published evidence must replay against those pins with a cold cache and dependency proof search disabled. [Rust package checker](../../bootstrap/src/package_proof.rs) · [Self-hosted package checker](../../compiler/package_proof.truss)

For a provider with variants, the manifest pin hashes the concatenation of the two 32-byte SHA-256 digests of the release manifest and selected variant manifest, in that order. The source and evidence pins cover the selected variant. The resolver uses the same output target for its transitive dependencies. Source proof replay checks the obligations from those sources against the pinned imports. A linked check uses the selected target's ABI and has its own scope and premises. [Native bindings](native-code.md#versioned-bindings)

## Git publishing and resolution

Each target lock records the exact dependency graph and digests. Its companion source lock binds to that lock's digest and records Git repositories, full commits and package subdirectories. Initial acquisition resolves exact release tags. Locked Git acquisition uses the recorded commit, verifies the package snapshot and stages it atomically. A mismatched lock pair fails validation. A package owns its source files up to nested package boundaries.

Git acquisition stages private variant directories as part of the tagged release. It validates the selected variant against the target lock. A previously approved commit can supply another target's variant, whose inputs are checked against that same commit.

An explicit override or workspace source map selects a local source in the root resolution. Dependency workspaces carry no authority over that selection. The bundled catalog can supply matching first-party packages offline. An online build outside a workspace can restore missing Git inputs from its approved source lock. `--locked` requires the selected graph to match its lock. `--offline` restricts acquisition to local inputs. Offline target locks can reuse approved Git commits for dependencies shared with another target. [Package commands](../language/07-packages-and-providers.md) · [Rust acquisition](../../bootstrap/src/package_acquisition.rs) · [Acquisition lock reader](../../bootstrap/src/package_acquisition/locks.rs)

## Text format

Both compilers read and write canonical `truss-proof-v1` text.

```text
file        = "truss-proof-v1" LF (LF claim)* (LF witness)* EOF
claim       = "claim " declaration " {" LF
              "  subject " digest LF ("  root " digest LF)* "}" LF
declaration = ("lemma" | "operation" | "support") " " qualified
            | "function " name
            | "lowering " target " at " uint
              " unsigned-remainder-mask retain " uint
witness     = "witness " rule " " digest " for " digest " {" LF
              ("  " step LF)+ "}" LF
rule        = "affine" | "logic-v1" | "logic-v2"
qualified   = name "." name
target      = name | qualified
```

Use the spaces shown and LF line endings through the final newline. Names are ASCII `[A-Za-z_][A-Za-z0-9_]*`, digests are 64 lowercase hexadecimal digits and decimal integers have no leading zeroes except `0`. In a declaration, `uint` is a `u32`. An empty claim inventory consists of the header line alone.

Claim keys sort by kind in the order `lemma`, `operation`, `support`, `lowering`, `function`, then by owner and member in byte order and numeric site. Each claim has at most 128 roots in reconstructed obligation order. A lowering has zero roots. Witnesses sort by numeric rule family, then judgment digest and block digest. Claim keys and block IDs are unique, every root names an existing block and every block has a referring root. [Rust text reader and writer](../../bootstrap/src/package_proof_text.rs) · [Truss reader](../../compiler/package_proof_text.truss) · [Truss writer](../../compiler/package_proof_text_write.truss)

## Witness identity and replay

The first witness digest is its block ID and the second selects its judgment. The block ID hashes the concatenation of the numeric rule as `u16`, payload byte count as `u64` and typed payload with SHA-256. All integers in the payload use little-endian order and digests are 32 raw bytes. The distribution pin hashes the published file bytes.

- **Rule 1, portable logic.** Eight-byte `TRLGC\x01\0\0` or `TRLGC\x02\0\0` magic, judgment digest, `u16` step count, then seven-byte steps. Each step stores a `u8` tag and three `u16` operands in text order, with unused operands zero. The tags in the table are their row numbers starting at 1. A witness has 1 to 128 steps. `pN` selects a premise, `tN` selects a term and `@N` selects an earlier step. The final step must establish the exact reconstructed goal.
- **Rule 2, affine.** Judgment digest, `u32` certificate byte count and a certificate beginning with its `u32` step count. Text steps are `premise N` (tag byte 0 followed by a `u16` index), `negated-goal` (tag byte 1) and `combine W * @A + V * @B` (tag byte 2 followed by the two `u16` row indices and two positive `i128` weights). A witness has 1 to 16,641 steps. Indices are zero-based, premise indices are below 256 and the combine indices must refer to earlier rows. Replay checks the rows against the approved premises and requires a final contradiction.

| Logic step | Meaning |
| --- | --- |
| `assume pN` | Select a premise. |
| `left @N` | Project the left conjunct. |
| `right @N` | Project the right conjunct. |
| `instantiate @A tW @B` | Instantiate universal `@A` with witness `tW` and its exact bound `@B`. |
| `conjoin @A @B` | Form a conjunction. |
| `introduce-witness tE tW @P` | Introduce existential `tE` with witness `tW` using its bound and instantiated body in `@P`. |
| `chain-order @A @B` | Compose order facts at their common middle term. Version 2. |
| `reverse-equality @N` | Reverse an equality. Version 2. |

The checker reconstructs each claim subject, obligation count and root judgments from the approved source and checks every required declaration, including claims whose deterministic checks need zero roots. Authoring can replay a previous witness against an unchanged judgment after a source edit changes the declaration's subject seal. Import checking reuses in-process acceptance for validated pins and context. [Checker rules and bounds](proof-checker.md) · [Rust subject and block identity](../../bootstrap/src/package_proof.rs) · [Truss proof publication](../../compiler/package_proof_write.truss)

### Unsigned remainder choice

The checked optional lowering covers a pure, nongeneric function or provider operation whose typed body loads its single unsigned parameter, loads a constant divisor, computes the remainder and returns it at the same width. The remainder site has ordinal 2. The compiler checks that the divisor is `2^n` with `0 < n < width` at widths 8, 16, 32 and 64. The mask retains the lowest `n` bits. Omitting the choice selects ordinary lowering. An invalid choice fails verification.

The subject hashes the ASCII domain `truss-package-unsigned-remainder-mask-v1` with its terminating zero byte, the 32-byte definition digest, owner and member strings, `u32(site)`, `u32(n)`, `u8(width)` and `u64(divisor)` in order. Strings have a `u32` byte count followed by their bytes. A provider uses its checked definition digest and implementation name. An ordinary function uses the package source identity and an empty owner. [Self-hosted lowering checker](../../compiler/package_proof_lowering.truss) · [Bit-vector audit](../../verification/NativeWord.lean)

## Provider releases

The bootstrap's offline provider linker has separate caller and provider artifacts for ARM64 and x86-64 Darwin. Each artifact names its target after its format magic, and the provider commands take `--target x86_64-apple-darwin` to select the x86-64 artifacts and lock. It checks independently approved content pins, reconstructs the dependency graph and replays proofs against the approved source. The caller subject covers target, caller source and exact required contract snapshots. A conforming provider can change its private layout while the caller proof and required snapshots stay fixed. Caller format `TRUSCP` version 1 carries affine evidence. Version 2 adds the ordered checked model and lemma steps, including bounds, witnesses and recursive ranks. Version 3 also records typed model arguments. Replay reconstructs the appropriate step section and checks the affine obligations. [Caller step encoding](../../bootstrap/src/caller_derivation.rs) · [Artifact reader](../../bootstrap/src/provider_artifact.rs)

A release contains approved source snapshots, proofs, native bodies and relocations. The self-hosted caller object has checked trap stubs for the released bodies. The linker substitutes the pinned bodies and compares the exact final instructions and relocated branch targets. Each relocation identifies its instruction site and destination. Body keys bind provider and requirement coordinates, contract and operation names and specialization argument digests. Specialization keys bind type construction, layout and applicable nominal identities. The linker validates argument and result word widths and the reachable provider call graph. Register-only publications use call ABI revision 1. Stack arguments or indirect results require revision 2. An x86-64 publication uses revision 3, the private operand-slot convention. Its relocations are the displacements of `call rel32` instructions, a heap body names the audited mapping adapter it reaches, and a released operation is a single `ud2` in the caller object. The hosted stdout control and return-frame audits have x86-64 forms over the stack lowering's frame discipline. [x86-64 audit](../../bootstrap/src/verify_amd64_stdout.rs) · [x86-64 frame analysis](../../bootstrap/src/native_return_frame_amd64.rs) [x86-64 linker](../../bootstrap/src/provider_link_amd64.rs) [Artifact format and linker](../../bootstrap/src/provider_artifact.rs)

| Provider format | Published evidence |
| --- | --- |
| `TRUSPR` 3 / 5 | Relocatable import-free bodies, with portable specialization keys in version 5. |
| `TRUSPR` 4 / 6 | Heap releases with the locked probe graph and image, with portable specialization keys recorded in version 6. Replay can recover keys for version 4. |

`check-provider` also reads legacy exact linked bodies (version 1) and register-ABI relocations (version 2). Legacy import-free specializations can be relinked with builtin scalar arguments. Other specializations require portable keys or their recovery from an approved probe. A heap probe checks bounded executions with all mappings succeeding and each baseline mapping failing in turn. Every released body runs in at least one approved scenario. A closed consumer can receive independent whole-entry checks. Hosted links instead validate the pinned provider closure and exact admitted Darwin adapters under the calling convention, storage, and host premises. The remaining caller code and source-built dependencies rely on the supplied compiler.

`check-caller` checks source. `check-provider` and `check-linked-providers` check already-built images under their selected scope. With `link-providers` or `check-linked-providers`, `--function <name> --probe-package <package> --probe-image <image>` adds a bounded probe and compares the named function and its Truss callees to that probe. Select either `--stdout-control <name>` for named hosted control checks or `--stdout-return-frames <name>` to include return-frame checks for that scope. Frame checks depend on an aligned, nonwrapping stack, callee preservation where unchecked and the reported adapter premises. [Command sequence](../language/13-reusing-proofs.md) · [Command arguments](../language/reference-toolchain.md#provider-evidence-commands) · [Hosted control checker](../../bootstrap/src/native_stdout.rs) · [Return-frame checker](../../bootstrap/src/native_return_frame.rs)
