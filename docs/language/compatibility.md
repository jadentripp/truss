# Truss compatibility

Source compatibility covers documented evaluation, arithmetic and traps, ownership, effects, and the meaning of public proof clauses on supported targets. A correctness fix can diagnose source or evidence that a previous compiler incorrectly accepted. Compatibility tests record the scope and inputs they exercise.

## Packages and source builds

A published package coordinate consists of a package ID and release version. Its manifest, sources, and published proof bytes are immutable, including any private target variants. The corresponding Git tag uses `id@version`. Publish corrections and contract changes at a fresh coordinate and retain previous releases for locked consumers. Prepare the pinned releases before an offline build. The compiler checks the resulting graph against the selected target's lock. [Provider variants and locks](07-packages-and-providers.md#select-a-provider-across-targets)

Keep a project's manifest, source, `package.proof`, lockfile, and pinned dependencies together when moving to a new toolchain. The supported lock formats are listed below. Use `truss lock <package>` after an intentional dependency change and review the resulting pins. A pin mismatch on an unchanged project calls for recovering the pinned release bytes first.

## Caller proofs and provider bindings

A portable caller proof depends on the exact caller source, its required contracts, and the versioned semantic rules and dependencies used to check its claims. A provider build separately identifies the selected provider release, the contract it implements, and the target and calling convention used for its native body. A private provider edit at a new coordinate can reuse the original caller proof when the contract identity and its meaning agree. Approve the new provider pins and check the new binding and linked code.

The current caller proof identifies each directly required contract package by the digest of its full manifest and source snapshot. The approved lock and obligation replay check the selected dependency graph. A package that publishes both a contract and a provider gives its callers a package-wide reuse boundary. A change that affects a contract or its semantic dependencies requires rechecking the caller against that meaning. Matching version numbers alone do not establish contract compatibility.

## Package and proof formats

| Input | Accepted versions and scope |
| --- | --- |
| Source lock | `truss-bootstrap-lock-v2` records the resolved target and graph, dependency manifest and source pins, and a `proof` pin for each selected `package.proof`. Linux uses `package.<target>.lock`. |
| Acquisition lock | `package.sources.lock` on Darwin and `package.<target>.sources.lock` on Linux record the repository, commit, and package directory of each Git-backed input. They bind these locations to the SHA-256 of the corresponding source lock. |
| Published package proof | Both compilers require canonical `truss-proof-v1` text for `package.proof`. They replay its claim inventory and checked witnesses against the package and its pinned dependencies. [Package proof standard](../compiler/packages-and-evidence.md#text-format) |
| Local proof receipt | Affine wire version 1 for one bounded chunk and version 2 for a bundle of bounded chunks. Receipt keys can change with the checker’s obligations. Use the same toolchain that produced a receipt when reproducing its replay result. |

## Native provider artifacts on macOS

| Input | Accepted versions and scope |
| --- | --- |
| Native lock | `truss-bootstrap-native-lock-v1` with approved provider release digests and the canonical source lock. `truss-bootstrap lock-providers` writes it and `link-providers` checks it. |
| Exported caller proof | The bootstrap issues version 2 for place-based steps and version 3 for typed model arguments. It reads versions 1 through 3 for the indicated target. Each replays affine obligations against the caller and required contracts. Versions 2 and 3 check the recorded derivation steps. |
| Native provider release | Versions 3 through 6 declare per-operation widths and call ABI revision 1 (registers) or 2 (including stack arguments and indirect results). An x86-64 macOS release declares revision 3, the operand-slot convention, and names its target after the format magic. Versions 4 and 6 include replayable closed heap probes and audited Darwin mapping relocations. Versions 5 and 6 carry portable generic specialization keys. The tools also read version 2 relocatable releases under the original register ABI. `check-provider` accepts version 1 exact linked bodies for the approved image under the original ABI. |

Versions 2 and 3 support verification of existing generic images and relinking of builtin scalar specializations. To relink another specialization from either version, republish the approved native image with portable specialization keys and approve its new artifact pin. For version 4, the linker recovers portable keys by replaying the embedded probe. [Provider releases](../compiler/packages-and-evidence.md#provider-releases)

To replace a stale or unreadable local receipt, run `truss build <package>` with the default output location. That regenerates evidence from the approved sources. Clean builds with the same inputs and toolchain reproduce the receipt and executable bytes. Run `truss check <package> --replay-only` afterward when auditing the resulting receipt.

Keep exported proofs, provider releases, their approved SHA-256 pins, and the relevant toolchain for reproducible verification. The bootstrap rejects unrecognized artifact headers with `unknown evidence format` and mismatched targets with `unexpected evidence target`. For incompatible caller evidence, rerun `prove-caller` from the approved source and contracts and review the new pin. For an incompatible native release, rebuild it for the required ABI, republish it, and explicitly approve the new binding with `lock-providers`. Changes to a stable format must provide a reader for the supported versions or document the diagnostic and reproduction or migration procedure in the release notes.

## Historical proof source and receipts

Archived packages use dedicated FNV-1a, probing, and word-key proof
clauses. Both compilers accept approved source locks that use these
clauses and lower them to equivalent ranked, quantified, and snapshot
obligations. Maintained packages can express the same proofs with ranked
definitions, sequence predicates, and checked lemmas at fresh coordinates.

Use the archived toolchain and matching source archive to reconstruct
exact historical receipts and validate the old package inputs offline.

---

[Contents](README.md)
