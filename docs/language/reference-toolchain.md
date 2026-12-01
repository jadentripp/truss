# Toolchain, packages, and evidence

## Everyday commands

Use `truss` for day-to-day builds and `truss-bootstrap` for independent executable checks. The Rust bootstrap also implements package resolution, source checking, building, running, and testing.

| Command | Purpose |
| --- | --- |
| `truss --version` | Print the toolchain version. |
| `truss lock [package] [--offline] [--target <triple>]` | Resolve exact releases and select provider variants for the target. Use `--offline` to restrict resolution to bundled and other local dependencies. |
| `truss fetch [--locked] [--offline] [--target <triple>] [package ...]` | Prepare package dependencies. Use `--locked` to require exact pins and `--offline` to use bundled and other local inputs. |
| `truss outdated [--package <path>]` | Compare releases in the ordinary consumer lock with available Git tags. |
| `truss update [<id>[@<version>] ...] [--patch] [--dry-run]` | Upgrade dependencies in the ordinary consumer lock. For a provider with variants, edit the private manifest and relock the affected targets. [Git releases](07-packages-and-providers.md#resolve-releases-from-git) |
| `truss check [package]` | Check types, ownership, contracts, and proof obligations. |
| `truss build [package]` | Check the package and emit a native executable under `build/<target>/`. |
| `truss batch check\|build [--target <triple>] <package>...` | Check or build several locked packages offline for one target. |
| `truss run [package] [-- <args>...]` | Build and run the package, forwarding arguments after `--` and returning its exit status. |
| `truss test [package] [--list [--paths]] [--affected \| --case <name> ...]` | List or execute cases in `package.tests`. Use `--affected` to compare with the last complete passing run. |
| `truss format [--check \| --stdout] [--] <file.truss>...` | Apply the standard layout to explicit Truss source files. |
| `truss proof update [package] [--target <triple>]` | Check the supported package and write its text `package.proof`. |
| `truss proof check [package] [--target <triple>]` | Replay the existing `package.proof` against the package's sources. |
| `truss proof inspect [package] [--target <triple>]` | Replay the proof and report the covered declarations. |

For single-package commands, the package argument defaults to the current directory. Use `-o <path>` on `build` to choose an output path. The installed `truss` uses the installation target for `lock`, `check`, `build`, `run`, `test`, and `batch` unless you pass `--target <triple>`. Pass `--target` explicitly to select Linux when fetching locked packages, running the proof commands, or invoking the bootstrap directly. Both the compiler and the bootstrap accept `--help` for their own command lists. [Target locks and variants](07-packages-and-providers.md#select-a-provider-across-targets)

Workspace builds resolve matching package coordinates from the working tree. They use local files and prepared releases for the rest of the graph. Development builds keep outputs and receipts under `build/<target>/workspace/`. `build --offline` disables remote acquisition for standalone packages while allowing bundled and other local dependencies. See [Packages, imports, and providers](07-packages-and-providers.md) for Git source declarations and workspace overrides.

A plain `truss build <package>` retains affine proof certificates at `build/<target>/.proof-cache`. Use `--replay-only` with `check` or `build` to require successful replay against the current obligations. An ordinary check can try fresh proof search. For a missing or stale proof cache, use the plain build command without `-o` to regenerate it. For a stale package lock after an intentional dependency change, use `lock` to pin the new dependency state.

Both compilers read the same `package.proof` format. The portable publication profiles include concrete contract declarations, literal `UInt8` entry points, trap-free provider control flow with checked private helpers, straight-line mutable byte or word slice operations, and direct generic storage allocation with a checked success and failure contract. A pure, no-argument `UInt8` entry point can also publish its obligations when it declares `terminates`, makes no calls to other functions, and its body and proof clauses fit the portable affine rules. Use `truss proof update` to author the proof, then run `proof check` with both `truss` and `truss-bootstrap` on the same file. [Runnable package proof example](13-reusing-proofs.md#publish-and-check-a-package-proof)

Source checking covers additional constructs. A successful `truss check` can establish an obligation whose publication profile is still unsupported. Applications with supported published evidence can build with `--replay-only`. An ordinary build can replay supported dependency proofs while checking the application's own source. [Affine replay](../compiler/proof-checker.md#affine-replay)

Use the same target for `lock`, the proof commands, and a replay-only build. For a provider with variants, the proof commands take the public release root and read or write `package.proof` in the selected private directory. Published evidence for supported library claims can be reused across targets when its proof inputs agree. Application evidence that binds a package lock uses the selected target's lock. [Publish a package proof](13-reusing-proofs.md#publish-and-check-a-package-proof)

## Host and target support

| Target | Runtime qualification | Executable verification |
| --- | --- | --- |
| `aarch64-apple-darwin` | Native ARM64 macOS builds and runs. | Scoped Mach-O checks, including supported self-hosted images. |
| `x86_64-apple-darwin` | Native x86-64 macOS installation, compiler self-hosting, and application execution. | Bootstrap Mach-O checks of the complete image and its host adapters, and scoped Mach-O checks of bootstrap and self-hosted images. |
| `aarch64-unknown-linux-gnu` | Native-architecture Linux installation and execution tested in a Debian 12 ARM64 container. | Bootstrap static ELF checks, self-hosted image reproduction, and managed native profiles. |
| `x86_64-unknown-linux-gnu` | Compiler self-hosting and application execution tested with x86-64 translation on ARM64. Physical x86-64 qualification is open. | Bootstrap static ELF checks, self-hosted image reproduction, and managed native profiles. |

Use a matching runtime to execute a built program. A cross-build selects a target and its lock. Check provider availability for that target before selecting a package that uses native libraries or host operations. [Provider availability](reference-library.md#provider-availability) · [Release checks](../../CONTRIBUTING.md#check-the-compiler-release)

## Build with pinned native libraries

For the managed TLS engine on macOS, stage the approved adapter and native lock, then build and verify the image through the bootstrap. Add `--compiler /path/to/truss-compiler` immediately after `build-native` to select the self-hosted compiler.

```sh
truss fetch --offline --locked --target aarch64-apple-darwin ./package
truss-bootstrap stage-native --rustls ./package ./approved ./bundle
truss-bootstrap build-native ./package ./bundle tls-app
truss-bootstrap verify-native --bound --package ./package ./bundle tls-app
```

An installed x86-64 macOS toolchain selects its own target when a command names none. A bootstrap run from a checkout selects ARM64 macOS, so name the target in each step there. The approved directory holds an x86-64 build of the engine, and the native lock is `package.x86_64-apple-darwin.native.lock`.

```sh
truss fetch --offline --locked --target x86_64-apple-darwin ./package
truss-bootstrap stage-native --target x86_64-apple-darwin --rustls ./package ./approved ./bundle
truss-bootstrap build-native --target x86_64-apple-darwin ./package ./bundle tls-app
truss-bootstrap verify-native --target x86_64-apple-darwin --bound --package ./package ./bundle tls-app
```

On ARM64 and amd64 Linux, use `--linux-tls-engine` and the approved directory for the target. The directory contains the engine, GCC runtime, libc, loader, and native lock. The `--compiler` option selects the self-hosted compiler for both a build and its subsequent verification.

```sh
target=aarch64-unknown-linux-gnu
truss fetch --offline --locked --target "$target" ./package
truss-bootstrap build-native --linux-tls-engine --target "$target" ./package ./bundle tls-app
truss-bootstrap verify-native --linux-tls-engine --target "$target" ./package ./bundle tls-app
```

SQLite uses separate scoped flags. The managed profiles can build and verify both bootstrap and self-hosted images on both Linux architectures. This example selects the SQLite tool profile and uses an approved bundle for `$target`. Set `$target` to `aarch64-unknown-linux-gnu` or `x86_64-unknown-linux-gnu` and use the matching package and native locks. [Linux SQLite bundle and fixtures](../../programs/sqlite-tool/linux/README.md)

```sh
truss fetch --offline --locked --target "$target" ./package
truss build-native --self-hosted --linux-sqlite-tool --target "$target" ./package ./bundle sqlite-tool
truss-bootstrap verify-native --compiler "$(command -v truss)" \
    --linux-sqlite-tool --target "$target" --replay-only ./package ./bundle sqlite-tool
```

The bootstrap checks the package inputs and validates the self-hosted candidate against the profile before publishing the executable in the bundle. A fresh Linux build retains a target-local receipt for replay. [Native lock formats and sealing](../compiler/native-code.md#native-bundle-approval)

## Format source files

Both compilers provide `truss format` with one layout and no style options. The formatter uses four-space indentation and standard token spacing. It preserves token spelling, comments, and the line breaks that can separate statements, and reduces repeated blank lines to one. It works offline on explicit regular `.truss` files, including `package.truss`.

```sh
truss format main.truss reader.truss
truss format --check main.truss reader.truss
truss format --stdout main.truss
```

The default mode replaces changed files atomically. The installed self-hosted compiler uses private permissions on replacements. `--check` prints each path that would change and exits with status 1 when any file needs formatting. `--stdout` takes one file and prints the result. Both options leave source files untouched.

Formatting changes source bytes. Format before publishing a release or exporting evidence, and regenerate a package lock if its manifest changed.

## Bootstrap proof work

Ordinary `truss-bootstrap check` and `build` save reusable proof-search results in `build/aarch64-apple-darwin/.proof-work` after success. The bootstrap keys this scratch file by its compiler and checker sources, the target, and the approved package inputs. Caller and private provider edits can preserve certificates for unchanged caller obligations when the public contracts still match. Changes to a public contract package invalidate the current package's proof-work scopes.

A default build retains compatible entries already in `.proof-cache` when publishing its proof receipt. It completes the current check using scoped work and places newly checked certificates before existing entries with the same key.

Each invocation loads, elaborates, and validates the current sources. It reconstructs each obligation and replays a candidate certificate against those exact premises and goal before using it. The bootstrap retains a deterministic subset when the checked certificates exceed its 16 MiB work-file limit. It searches afresh for obligations without usable candidates and publishes replacements atomically. A retained caller obligation can use `.proof-cache` during replay.

Add `--proof-work-stats` to a successful ordinary bootstrap check or build to report `replayed` and `searched` on standard error for the caller and each provider binding. `replayed` counts distinct retained or staged certificates that passed replay. `searched` counts proof searches attempted for obligations in the cache's affine fragment, including unsuccessful searches. Trivial checks and accounting within a single invocation are outside the replay count.

### Bootstrap package parsing

Run related package checks or builds in one bootstrap process to reuse immutable parser output. A batch uses the ordinary output paths and stops on the first failure.

```sh
truss-bootstrap batch check --package-work-stats package-a package-b
truss-bootstrap batch build package-a package-b
```

The bootstrap reads the current sources and checks every lock before consulting the package parse cache. It keys each parsed package by its manifest and source snapshot, coordinate, the selected public contract snapshots, the compiler fingerprint, and the target. A private provider edit reparses that provider and retains the unchanged caller and contract packages. A changed public contract invalidates the cached parse data for its package graph. Cached source spans use package-relative paths.

`--package-work-stats` reports `parsed` and `reused` counts for each successful package. Each action still elaborates, validates, and checks proofs against the approved graph. Builds always lower and link that graph. The bootstrap `test` command also shares parsed packages across its cases. The cache lives in memory for the duration of the command and retains at most 64 packages covering up to 4 MiB of source. It releases older entries as needed. A fresh process starts with an empty parse cache.

An ordinary bootstrap `batch check` can also reuse checked bodies for source dependencies from the preceding package. The provider's resolved source closure and concrete instances must match. The checker still verifies the current caller, whole-graph constraints, and definition-sensitive bodies. Published dependency evidence follows the package proof check. `--package-work-stats` reports the number of skipped provider traversals as `provider-work reused`. Checks that reuse provider results keep existing proof files in place. Explicit replay and checks with `--proof-work-stats` visit the proof bodies.

### Self-hosted package tokenization

The self-hosted compiler accepts the same batch commands for offline checks and builds. It retains tokens for unchanged packages and reports `lexed` and `reused` with `--package-work-stats`. Each retained token uses offsets relative to its package. The compiler adjusts the offsets and rebuilds file boundaries for the current bundle, including when a private provider edit changes the position of a later file. `truss test` shares this cache when running multiple cases.

The session accepts only token output produced in the current process. Each package still reads its current sources and validates its lock. Package identities include the approved coordinates, manifest and source snapshot, and the selected public dependency snapshots. The compiler and ABI are fixed for the session. A public dependency change resets the token cache. The session holds up to 64 packages in eight MiB of token workspace. Further uncached packages are lexed normally. Each batch action parses and checks proofs against the current package graph. Builds publish using the same graph.

## Self-hosted proof work

A default self-hosted build writes `.proof-snapshot` alongside its local `.proof-cache`. The snapshot records the locked graph, source, and receipt digests. A later build with matching inputs can replay the receipt to regenerate the executable. After an edit, a compatible receipt can supply candidate certificates. The checker reconstructs each current obligation before using a candidate.

Each file publishes atomically. If an interruption leaves a mismatched pair, the next ordinary build checks the current source and writes a new receipt. An ordinary self-hosted check can use matching proof work and leaves build outputs untouched. Optional receipt reads in ordinary checks, builds, and native tests are bounded to 128 MiB. A self-hosted `batch check --package-work-stats` or `batch build --package-work-stats` reports checked candidates as `proof-work replayed`.

A retained self-hosted build can also publish `.proof-traversal`. Strict replay and ordinary exact replay checks use a matching hint to try a previously successful traversal first for each function. The checker reconstructs the obligations and replays the required certificates. If a hint is missing, invalid, stale, or unsuccessful, the checker uses the existing traversal order.

### Proof work across cases

In an ordinary batch or native test suite, both compilers reuse an imported contract's accepted evidence within the same process. The compiler reads the current files and validates the lock before reusing an acceptance for the same manifest, source and `package.proof`. It then makes the checked declarations available in the current caller's scope. `--package-work-stats` reports checked contracts as `contract-proof-work replayed` and reused contracts as `contract-proof-work reused`. Explicit replay checks reconstruct the evidence from the pinned files.

When a batch builds several packages or a native suite runs several
cases, the compiler can offer certificates from the previous package
to the next. Each certificate must replay against the next package's
current obligation. Default builds can save a standalone caller receipt.
The bootstrap retains up to 16 MiB of checked caller certificates and
also uses them in batch checks. The self-hosted compiler can hold a
standalone receipt of up to 32 MiB for the duration of a command.
Explicit replay checks published package evidence directly. When the caller needs additional witnesses, it uses the receiving package's own proof or retained receipt.

## Published package proofs

The publisher checks in the generated text `package.proof` alongside each release's manifest and source. The file names its claims and lists the witness steps for offline replay. The installed toolchain obtains bundled releases from its standard library. The consumer's lock identifies the exact contract and provider releases and pins the evidence for each. Both compilers check the pinned evidence before using its declarations. A missing or changed pinned file fails the check.

An application edit can still use the same dependency proofs. The current application must establish that its calls meet the dependency contracts, including argument requirements and effects. A new generic instantiation must also meet the proved type, ownership and layout premises. The target backend performs its own native checks. [Publish and check a package proof](13-reusing-proofs.md#publish-and-check-a-package-proof)

## Source diagnostics

Both compilers accept `--diagnostic-format=json` on `check` and `build`. Source checker failures emit one JSON object on standard error with `code`, `message`, `primary`, `related`, and `goal`. Usage, package resolution, and other setup diagnostics use text. The bootstrap also uses text for parser errors encountered while loading package sources.

A span has `file`, `start`, `end`, `line`, and `column`. File paths are relative to the package root. `start` and `end` are zero-based byte offsets and the end is exclusive. Lines and byte columns start at one. A point span has equal start and end offsets. `related` is an array of spans. `goal` contains the original source text of a known failed clause or is null when the checker has no exact clause to display.

Both compilers distinguish `source.type-mismatch`, `source.undeclared-effect`, and `source.loan-conflict` at their type, effect, and exclusive loan checks. The self-hosted compiler retains `source.effect-or-loan` for broader parser errors that still share the legacy message.

Both compilers report the failed loop invariant or `decreases` clause in `primary` and `goal`. When a reachable loop is missing a required `decreases` clause, `primary` is a point at `while` and `goal` is null. A provider span includes its path under `packages/`.

In both compilers, `proof.call-precondition` identifies the invocation in `primary` and the relevant `requires` clause in `related` and `goal` when the checker can isolate it. Imported calls link to the declaration in the public contract package. The self-hosted compiler’s text diagnostic includes the public declaration location when available. The bootstrap includes the checked function name in its proof message.

For a fresh proof failure, `proof.postcondition` identifies the `ensures` clause in `primary` and `goal`. If the checker can isolate a failed top-level conjunct, these fields cover just that expression. The related span identifies the explicit return, a `try` expression that propagated an error, or the closing brace on ordinary fallthrough. Text output shows both locations.

For example, change the scan's early-return test to `readings[i] >= limit`. The bootstrap reports the checked function's name in its first line. [Threshold scan](../../bootstrap/tests/fixtures/threshold-scan/main.truss)

```text
truss: main.truss:5:13: source verification failed: first_hot: postcondition is not established on every return
```

The self-hosted compiler prints the following diagnostic. Both stages show the same failed expression and return site. Restoring the strict comparison makes the return satisfy the contract when a reading equals the limit.

```text
truss: main.truss:5:13: source verification failed: postcondition is not established on every return
  (if result < readings.len { readings[result] > limit } else { true })
truss: main.truss:14:35: returning here
  return i
```

When a termination proof needs to establish that the product of two symbolic signed operands fits, `proof.unsupported-arithmetic` identifies the multiplication expression. For unsigned `*` whose inferred upper bound may exceed the result type, the checker reports `proof.unestablished` at the expression. Narrow the permitted input range or widen the operands before multiplying. When overflow is a result your caller should handle, `checked_multiply` returns a `Result` with an arithmetic error. [Bounding a product](09-writing-contracts.md#bound-a-product)

Both compilers can report `affine_facts` for a localized call failure. These are the integer premises available on that caller path before checking the obligation. Each row represents its `constant` plus the sum of its `coefficient` times `symbol` terms, greater than or equal to zero. Constants and coefficients use signed decimal strings. Symbol IDs are local to the diagnostic.

Proof codes identify assertions, loop invariant entry and back-edge failures, decreases failures, and exhausted proof budgets. In replay-only mode an unreadable receipt has code `proof.missing-evidence` and an invalid receipt has code `proof.invalid-evidence`. A decoded receipt can lack a usable affine certificate for the current check. The bootstrap reports `proof.stale-evidence` for missing required derivations. The self-hosted compiler reports the same code and the current goal for assertions, postconditions, loop clauses, and call requirements. A call includes its invocation and the checked requires clause or conjunction.

Erased byte bindings contribute to the source proof and package identity. Program arguments, results, and native images carry the ordinary executable interface. An erased call binds an exact current logical byte version, and replay reconstructs its extent, projection, and relation obligations. A changed proof-only provider can require a new package lock and proof receipt.

The self-hosted compiler also supports receipts generated while the checker sampled an already-known prefix and treated indexed integer array literals symbolically. Under an explicit `--replay-only` request, a failed function check can retry once with that traversal of the current source. The retry reads the retained receipt and verifies each certificate against the reconstructed premises.

## Input and resource sizes

Source bytes, source-file lists, package graphs, manifests, lockfiles, test lists, and retained proof receipts use runtime-sized storage. Compiler tables grow on explicit capacity exhaustion. Malformed input and failed proof obligations remain errors. Discovery and manifest parsing preserve deterministic source and binding order as the inputs grow.

Ordinary source nesting uses explicit worklists in both compilers. Source depth is separate from the proof engine's checking policy. [Compiler workspace and limits](../compiler/front-end.md#capacity-and-allocation)

Available memory, representable allocation sizes, the target executable format, and the Darwin path bound still apply. Proof search and individual certificate chunks retain their documented checking budgets. These are separate from a fixed maximum program or receipt size. [Compiler implementation](../compiler/README.md) · [Evidence format](../compiler/proof-checker.md#affine-replay)

## Package files

```text
example/
  package.truss
  package.lock
  main.truss
  helpers.truss
  package.tests
  tests/
    basic/
      package.truss
      package.lock
      main.truss
  packages/
    truss/
      bytes/
        1.0.0/
          package.truss
          bytes.truss
  build/
    aarch64-apple-darwin/
      example
      .proof-cache
      .test-baseline
```

`package.truss` names the package and selects contracts and providers. Its `requires` statements identify public contracts and versions, and its `bind` statements select providers. A function's `imports` clause gives a resolved contract a local name.

`package.lock` pins the resolved package identities and source digests, including transitive requirements. Check it into source control alongside the manifest. The installed toolchain resolves bundled packages from the lock. An existing local release must match the pinned contents. [Packages and providers](07-packages-and-providers.md)

`package.tests` lists test package names and optional expectations on separate lines. Each case has its own manifest, lock, and entry point. Cases can run the executable, check source, require strict proof replay, or expect a specific source diagnostic. [Testing Truss programs](12-testing.md)

`.test-baseline` records inputs from a complete passing package suite. `truss test --affected` reads it to select cases for the current compiler and target. [Affected test selection](12-testing.md#rerun-affected-cases)

## Independent verification

### ARM64 macOS

Give `truss-bootstrap verify <package> --image <executable>` the image from the self-hosted compiler. The available checks cover selected linked behavior under documented premises.

| Scope | What to inspect |
| --- | --- |
| Default | A supported import-free entry point and its linked calls. |
| `--function <name>` | A supported function, including its admitted input domain, return or trap, and memory and effect claims. |
| `--host` | The audited host adapters and resolved library calls in the source-bound call graph. |
| `--heap` | A supported closed allocation and storage computation under modeled mapping outcomes. |
| `--mutex` | Linked mutex adapters and all constructor predicates and updaters in the admitted record fragment, including the protected-state frame on rejection. |

Use one scope option per command. The report identifies the exact image, sources, and lockfile and states the premises for the checked code. For a linked function, read caller and storage conditions along with the result. [Evidence walkthrough](13-reusing-proofs.md)

For a host call, the verifier follows the Mach-O stub to the GOT and requires its symbol and dylib install name to agree in the indirect symbol table and chained fixup. Images retain libSystem as the first dylib. Managed TLS images load `@loader_path/libtruss-tls-engine.dylib` and report separate `darwin.libtruss-tls-engine` assumptions for the three engine operations. The loaded libraries supply the host operations under those assumptions.

### x86-64 macOS

Pass the target with the image. For an image produced by `truss-bootstrap build`, the verifier regenerates the bootstrap's code from the pinned sources and checks the complete Mach-O image: the entry adapter, the program text, each call destination, each reached host adapter against its audited digest, the import stubs, and the evidence. The loaded libraries supply the host operations under the reported premise. [Mach-O scope](../compiler/native-verification.md#x86-64-macos-mach-o-verification)

```sh
truss-bootstrap build --target x86_64-apple-darwin --offline --locked "$package" -o "$image"
truss-bootstrap verify --target x86_64-apple-darwin "$package" --image "$image"
```

For an image from the self-hosted compiler, the verifier binds the image's function ranges to the approved sources and checks one scope per command.

| Scope | What to inspect |
| --- | --- |
| Default | A supported import-free entry point and its linked calls. |
| `--function <name>` | A supported function, including its admitted input domain, return or trap, and memory and effect claims. |
| `--host` | The host, task, channel, and mutex sites in the source-bound call graph, and the audited adapters they reach. |
| `--heap` | A supported closed allocation and storage computation under modeled mapping outcomes. |
| `--mutex` | The host sites and all constructor predicates and updaters in the admitted record fragment. |

```sh
truss build --offline --locked "$package" -o "$image"
truss-bootstrap verify --target x86_64-apple-darwin "$package" --host --image "$image"
```

The scope options apply to a bootstrap image as well. The verifier regenerates the image first and then checks the selected scope against the bootstrap's lowering. Without a scope option, a bootstrap image gets the complete regeneration check.

### GNU/Linux

For a static ELF, pass the target and an image produced by `truss-bootstrap build`. The verifier regenerates the bootstrap's code from the pinned sources and checks the complete ELF image and its syscall thunks. This check depends on the bootstrap's lowering and the reported kernel premises. [Static ELF scope](../compiler/native-verification.md#linux-elf-verification)

```sh
truss-bootstrap build --target "$target" --offline --locked "$package" -o "$image"
truss-bootstrap verify --target "$target" "$package" --image "$image"
```

To check reproducibility of a self-hosted static image, pass that compiler with `--compiler`. The bootstrap rebuilds using the saved target lock, checks that the inputs still agree, and compares the complete ELF bytes. This check relies on the supplied compiler's checking and lowering. Use `--replay-only` when the build retained a compatible proof receipt.

```sh
truss build --target "$target" --offline --locked "$package"
truss-bootstrap verify --compiler "$(command -v truss)" --target "$target" \
    --replay-only "$package" --image "$image"
```

Use the managed native commands for the separately supported [Rustls and SQLite profiles](#build-with-pinned-native-libraries). The managed self-hosted check seals a regenerated candidate against the approved bundle and compares the resulting image. The Darwin scope options apply to Mach-O.

### Replay a portable proof

Both compilers accept `portable-judgment <package> <function>` to extract a
logical judgment from a supported read-only contract in a pinned package.
`portable-program <package> <function>` extracts access bounds from typed
operations over an initialized mutable byte or word slice. It supports
straight-line operations and a terminal `if` whose arms state the exact
return and point updates. Each branch gets its own access obligations under
the corresponding guard. A terminal call to an earlier local helper includes
the helper's access proofs and each precondition instantiated with the
caller's arguments. For a shifted mutable subview, the compiler also checks
the two endpoint bounds and translates the returned observation and write
frame to the parent slice. The package source and lockfile bind the result
to the selected function.

A ranked prefix update over the same view exports the capacity bound at
entry and the store bound for an arbitrary iteration under its loop guard.
The check matches the counter increment, destination, stored value, returned
extent, and preserved suffix to the approved program.

Generate or regenerate the approved subject from the package you intend to
check. A proof producer can then use either compiler.

```sh
truss-bootstrap portable-program "$package" replace > replace.judgments
truss prove-portable replace.judgments > replace.proof
truss-bootstrap replay-portable replace.judgments replace.proof
```

Replay checks every root against the approved subject in program order. Access
bounds follow from entry requirements and can use chains of inequalities and
equalities. Use `check --replay-only` for the full source proof cache.
[Portable proof scope](../compiler/proof-checker.md#portable-proof-interchange)

## Resolve linked addresses to source

On macOS, package executables from `truss build` and `truss-bootstrap build` retain local Mach-O function symbols. Inspect them with `nm -m "$image"` or use them as breakpoint names in a debugger. The entry symbol is `_main`, and ordinary functions have names such as `_truss$increment`. The self-hosted compiler disambiguates provider functions and specializations with a build-local function number. The bootstrap includes the provider scope and the displayed type arguments of a specialization in its symbols. The symbolization and `--debug-traps` commands below apply to this target.

Use `truss-bootstrap symbolize` with a package executable and the source snapshot and lockfile that built it.

```sh
truss-bootstrap symbolize "$package" --image "$image" > source-map.json
truss-bootstrap symbolize "$package" --image "$image" --text-offset "$offset"
```

For a loaded program counter, subtract the loaded start address of its `__text` section. Pass that byte offset in decimal or with a `0x` prefix. For a self-hosted executable, the command checks the executable layout and binds function ranges through statically reachable linked calls. For a bootstrap executable, it checks the linked instructions against a fresh encoding of the approved source. It checks the source and lockfile identities before reading source locations. The report gives their digests and the SHA-256 digest of the exact executable.

The `truss-source-map-v1` JSON report lists functions in text-address order. Each `start` and `end` is a byte offset relative to `__text`, with an exclusive end. A single `--text-offset` selects the containing function. Each `declaration` gives a package-relative path and one-based line and Unicode character column. A specialization retains its concrete name and points to the template declaration. Provider locations are relative paths under `packages/`.

An address in a separator or the self-hosted image's shared terminal trap is outside the function ranges. To diagnose checked arithmetic, build an executable with `--debug-traps` using either compiler.

```sh
truss build "$package" --debug-traps -o "$image"
truss-bootstrap symbolize "$package" --image "$image" --text-offset "$offset"
```

A failed guard for `+`, `-`, `*`, `/`, or `modulo` stops at a dedicated ARM64 trap instruction. Pass that instruction's offset to see the enclosing function and exact approved expression. When present, `arithmetic_traps` lists each `offset` relative to `__text` and each source extent as file-relative byte offsets with an exclusive `end`. It also includes the one-based line, Unicode character column, and the expression text. Debug builds use the same source proof checks and support `--replay-only`. The self-hosted debug image uses unfused native lowering. Use ordinary builds for native performance measurements.

## Provider evidence commands

Use the bootstrap for these commands. [Provider artifact formats and verification scope](../compiler/packages-and-evidence.md#provider-releases)

| Command | Purpose |
| --- | --- |
| `prove-caller` | Export evidence tied to the caller source and required contract snapshots. |
| `check-caller` | Recheck the approved source providers and replay a separately pinned caller proof. |
| `publish-provider` | Export a pinned provider release from a supported self-hosted image. |
| `check-provider` | Check a pinned provider release and caller proof against an already-linked image. |
| `lock-providers` | Resolve selected releases using approved artifact pins and write a consumer lock. |
| `link-providers` | Link verified providers with a caller using the approved lock and evidence. |

On macOS, build the locked publisher with the self-hosted toolchain. A bootstrap run from a checkout on x86-64 macOS needs `--target x86_64-apple-darwin` on each bootstrap command below, and an installed one selects it. Export the caller proof from the approved caller package. Use the approved `provider_pin` and `caller_pin` when the consumer links.

```sh
truss build "$publisher" -o publisher-image
truss-bootstrap publish-provider "$publisher" --image publisher-image -o provider.release
truss-bootstrap prove-caller "$caller_author" -o caller.proof
truss-bootstrap lock-providers "$consumer" --artifact provider.release --pin "$provider_pin"
truss-bootstrap link-providers "$consumer" --compiler "$self_hosted" \
    --artifact provider.release --caller-evidence caller.proof --caller-pin "$caller_pin" \
    -o consumer-image
```

The bootstrap's `prove-caller` and `check-caller` include erased declarations, direct-call mappings, and erased model arguments in the portable caller evidence. The bootstrap reconstructs those steps from the approved source and checks them before replaying the caller certificates. Existing step encodings retain their original representation. Use the self-hosted compiler's `check --replay-only` or `build --replay-only` with its own source proof receipt.

The provider evidence commands default to the installation's macOS target, and to ARM64 macOS from a checkout. Pass `--target x86_64-apple-darwin` to select x86-64 macOS evidence explicitly, which uses `package.x86_64-apple-darwin.lock` for the approved realizations.

During `link-providers`, the bootstrap invokes the self-hosted compiler's `caller-object <package> -o <path>` command to produce caller code with placeholder provider bodies. The linker checks those placeholders and fills in the verified bodies from the releases.

The hash of an artifact identifies its bytes. Consult the approval record for the caller or provider to determine which pin to trust.

---

[Contents](README.md)
