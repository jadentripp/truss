# Native code and ABI

The compilers lay out a value before assigning its words to a call. Truss calls use a private convention. External calls use checked adapters for the target's host ABI. The same source signature can require different machine instructions on ARM64 macOS, ARM64 Linux, and Linux amd64. [Target definitions](../../bootstrap/src/target.rs)

## Storage layout

Aggregates use eight-byte words and eight-byte alignment. Scalar fields occupy a word, Unit fields occupy none, and a nested aggregate occupies its full extent. Inline integer arrays keep their element byte stride and round the field's extent up to a word. An empty aggregate occupies one word. A tagged value starts with a tag word and reserves room for the largest payload. Tags follow declaration order, and each variant determines which payload fields are live.

Array strides and storage extents come from the element layout. A record borrow passes one address word. The compiler checks the borrow's extent and permissions separately. Local aggregate values and results can occupy up to 15 words. Functions can declare up to eight parameters, and record-sequence elements have their own eight-word limit. [Typed core](../../bootstrap/src/ir.rs) · [Layout tests](../../bootstrap/tests/stage_one/scalable_layouts.rs)

## ARM64 calls

The private convention on ARM64 macOS and Linux flattens arguments in parameter order. Words 0 through 7 use `x0` through `x7`. The remaining words start at the caller's 16-byte aligned stack pointer, with word `i` at byte offset `8 * (i - 8)`. The caller releases its argument area after return.

Results of up to eight words use registers. For larger results, the caller supplies an aligned destination in `x8` and keeps it disjoint from incoming arguments and live borrowed storage. The callee preserves that address across calls and writes each returned word before handing control back. Host imports and task entry points have separately checked signature limits. [ARM64 emitter](../../compiler/encode.truss) · [Call tests](../../bootstrap/tests/stage_one/scalable_calls.rs)

## amd64 calls

Both stages pass Truss arguments on the stack. C0 uses consecutive eight-byte argument slots with the area rounded to 16 bytes. It returns up to five words in `rax`, `rdx`, `rcx`, `rsi`, and `rdi`. Wider results use a caller-supplied address in the first stack slot.

C2 passes words in 16-byte slots, with the last argument word nearest the return address in a direct register-result call. It also uses `r8`, `r9`, and `r10` for register results. For more than eight words, `r11` carries the destination and `r10` carries its extent in bytes so the callee can locate the arguments. Treat these conventions as private to the producing compiler. Native imports and Linux syscalls use their own checked register projections.

On x86-64 macOS a host operation is a System V call to its adapter. The adapter receives the operation's flattened argument words, with the first six in `rdi`, `rsi`, `rdx`, `rcx`, `r8`, and `r9` and the rest on the stack, and returns up to two words in `rax` and `rdx`. It performs the argument checks that the ARM64 macOS lowering emits inline and reaches libSystem through a loader-bound stub. The caller normalizes a narrow result to its width. Runtime operations for regions, scoped threads, mutexes, and channels keep the register contract of the static Linux thunk of the same name. [Adapter source](../../verification/darwin-amd64/amd64.S) · [C0 call emitter](../../bootstrap/src/amd64_codegen.rs) · [C2 call emitter](../../compiler/amd64_instructions.truss)

## Evaluation and owner transfer

Arguments evaluate from left to right. An earlier borrow remains live while later arguments evaluate. Ownership of a by-value argument transfers at invocation. If evaluation returns early, the enclosing scope still accounts for the owners it has evaluated. On normal return, the caller takes the live result owners, including those in a typed failure. The caller may access only the active variant's fields. [Call and cleanup regressions](../../bootstrap/tests/stage_one/scalable_calls.rs)

## Versioned bindings

Source-built provider calls use the selected implementation's concrete signature after layout and specialization. If the provider has variants, package resolution selects its sources and evidence for the output target before lowering. For published Darwin native bodies, the verifier and linker derive the expected ABI from the approved sources and check the artifact against it before linking. The binding includes the target, resolved operation and specialization, and any implementation layout identity required by the native body. [Provider selection](../language/07-packages-and-providers.md#select-a-provider-across-targets)

Provider release formats 3 through 6 encode argument word widths in parameter order and the result width. Call ABI revision 1 is register-only. Revision 2 admits stack arguments and indirect results. The wire version also distinguishes heap probes and specialized bodies. Call ABI widths describe physical transport. The approved source supplies the ownership and borrow rules, and portable caller evidence binds the public contract. [Provider artifact reader](../../bootstrap/src/provider_artifact.rs) · [Relinking tests](../../bootstrap/tests/stage_one/provider_linking.rs)

## Native bundle approval

Managed native imports require a supported target and backend profile. The consuming package supplies a native lock separate from its semantic package lock. The native lock binds the target, the SHA-256 of the exact semantic lock bytes, and the digests of the required native artifacts. The compiler checks the approved provider binding and admits only the profile's supported calls.

| Target | Native lock and profile |
| --- | --- |
| ARM64 macOS | `package.native.lock` uses `truss-native-tls-engine-lock-v1` for the Rustls engine at `@loader_path/libtruss-tls-engine.dylib`. |
| x86-64 macOS | `package.x86_64-apple-darwin.native.lock` uses the same Rustls engine lock for an x86-64 build of the engine. |
| ARM64 Linux | `package.linux-native.lock` pins the selected TLS engine or SQLite profile, its shared libraries, and its loader. |
| Linux amd64 | `package.x86_64-unknown-linux-gnu.native.lock` pins the corresponding amd64 profile and native artifacts. |

The Darwin TLS lock supplies `target`, `backend rustls`, and `package-lock` records followed by the digest of `libtruss-tls-engine.dylib`. Both Linux architectures use `--linux-tls-engine` with the `truss-linux-rustls-engine-lock-v1` header. After `target` and `package-lock`, the lock names four `artifact NAME SHA256` records for `libtruss_tls_engine.so.1`, `libgcc_s.so.1`, `libc.so.6`, and the target's loader. The Linux SQLite profiles use their own headers and artifacts. [Darwin lock reader](../../bootstrap/src/native_dependencies.rs) · [Linux TLS locks](../../bootstrap/src/linux_tls_bundle.rs) · [Linux SQLite locks](../../bootstrap/src/linux_sqlite_bundle.rs)

The TLS profile admits `truss_tls_engine_open`, `truss_tls_engine_call`, and `truss_tls_engine_close` from the approved adapter. The counted-view ABI carries configuration, plaintext, ciphertext, and state reports. Truss providers own the transport and reactor. The same Truss engine contract can admit a future replacement without changing those callers. [Engine contract and ABI](../../library/network/tls-stream/engine/backend/README.md)

## Artifact and loader checks

On Darwin, `stage-native --rustls` stages the approved files into a private directory before publishing a complete bundle. `verify-native` checks the locks and loader closure offline. With an image, `--bound` requires its embedded lock identity and `--package` checks the semantic lock against the selected package. The signed `__TEXT,__trussproof` section of a managed Rustls image carries a `TRUSSN\0\x01` footer followed by the 32 raw SHA-256 bytes of the native lock.

Bundle checks read the required regular files and admit the profile's exact loader names and dependency edges. Darwin opens inputs relative to a held directory descriptor. The Linux profiles also check the ELF architecture and dependency closure. Use an approved copy of the native lock and a controlled loader environment. The runtime premise is that the files and their directory stay stable between verification and loading. Approval covers the selected bytes and edges. The loader, kernel, and backend still supply their reported behavior. [Bundle staging](../../bootstrap/src/native_bundle_stage.rs) · [Native lock footer](../../bootstrap/src/native_evidence.rs) · [Linux dependency checks](../../bootstrap/src/linux_elf_dependencies.rs)

## Candidate sealing

Managed self-hosted builds invoke the selected compiler with a private destination and cleared environment. The compiler emits a non-executable candidate. On Darwin the bootstrap restores the image header, binds the approved native lock, and checks the source-bound adapters and loader closure. On ARM64 and amd64 Linux, the TLS profile checks the candidate envelope, admitted call targets, thunks, and import tables before sealing the source and native identities. The bootstrap rechecks the native inputs before publishing. Linux TLS verification with `--compiler` regenerates and seals the self-hosted image and compares the complete bytes. [Build coordinator](../../bootstrap/src/native.rs) · [ARM64 TLS sealing](../../bootstrap/src/elf_tls.rs) · [amd64 sealing](../../bootstrap/src/elf_amd64_dynamic/scoped.rs) · [Verification scopes](native-verification.md)
