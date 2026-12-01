# Contributing to Truss

Use the [language manual](docs/language/README.md) for writing and testing packages with the installed toolchain.

## Build the toolchain

From the checkout root, build the optimized Rust bootstrap or install both compiler stages offline.

```sh
cargo build --release --locked --offline --manifest-path bootstrap/Cargo.toml \
  --target-dir bootstrap/target --bin truss
sh tools/install-truss.sh /path/to/new-install
```

Put the installation’s `bin` directory on `PATH` for the commands below. The installer selects Apple Silicon macOS, Intel macOS, ARM64 Linux, or Linux amd64 from the host. For a cross-build, select the target and use its matching lock. [Dependency pins](docs/language/07-packages-and-providers.md#resolve-dependencies-and-check-pins)

### Scoped Linux SQLite linking

Use the matching checked package lock and approved native bundle. ARM64 uses `package.linux-native.lock`. amd64 uses `package.x86_64-unknown-linux-gnu.native.lock`. Both compiler stages have managed SQLite build and verification paths on both Linux targets. [Native build commands](docs/language/reference-toolchain.md#build-with-pinned-native-libraries)

## Pick checks for a change

Run the smallest case that reaches the edit. The installed toolchain resolves its bundled dependencies offline.

```sh
truss test library/archive/zip --case archives
```

For a Linux test, select its target with `--target <triple>`. After a complete suite passes, use `truss test --affected --list` to preview selected cases. For a package without a test suite, run `truss check` or `truss build` with its pinned inputs. Include the relevant native run, strict replay, or rejection. [Test modes](docs/language/12-testing.md)

On Apple Silicon macOS, use an exact Cargo filter for a cross-compiler regression.

```sh
cargo test --release --locked --offline --manifest-path bootstrap/Cargo.toml \
  --test stage_one sort::both_compilers_transport_count_keys_through_paired_sort -- --exact
```

Confirm that the filter ran a test. Use `--features extended-tests` when changing a rule covered by a long fixture. Widen to the affected subsystem after the focused check passes. Format edited Truss files with `truss format`. For a checkout-wide check that respects proof-pinned sources, run `python3 -B tools/check-truss-format.py /path/to/truss`.

## Publish standard-library proofs

Keep the working package and build directory while iterating so the compiler can replay compatible proof work. In the package that owns the claim, author with `truss proof update`, inspect with `truss proof inspect`, and replay with both `truss-bootstrap proof check` and `truss proof check`. Commit the source, manifest, lock, and `package.proof` together, then update affected consumer locks. [Proof workflow](docs/language/13-reusing-proofs.md) · [Release coordinates](docs/compiler/packages-and-evidence.md#git-publishing-and-resolution)

For a provider with variants, run lock and proof commands from the public provider root with the same explicit `--target <triple>`. Publish the target locks at the root and the proofs with the implementations. Replay every declared target, including targets that share an implementation. [Variant layout](docs/language/07-packages-and-providers.md#select-a-provider-across-targets)

## Check the compiler release

Run one release check from a clean committed checkout on the target host.

```sh
sh tools/check-release.sh
```

The gate builds an offline installation, strictly replays the compiler, checks its self-hosted fixed point, and runs the supported checks for that host. Use `--jobs N` to set parallelism, `--keep-work` to retain the installation and logs, or `--source-archive` to also rebuild from a Git-less source archive. [Independent toolchain checks](verification/README.md)

The recorded Linux amd64 toolchain and application runs used x86 translation on ARM64. Qualification on physical amd64 hardware is still open.
