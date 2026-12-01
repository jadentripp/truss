# 7. Packages, imports, and providers

A package is a directory with a `package.truss` manifest. The compiler reads the `.truss` sources in that package together. Use ordinary subdirectories to organize sources. A nested directory with its own manifest is a separate package unless the enclosing manifest lists it as a private target variant. Separate packages let a program keep independent examples and test cases in its own tree. [Test packages](12-testing.md)

A package is the unit you publish and version. A contract is a declaration of the behavior callers may rely on. A provider is an implementation of that contract. A contract and its providers can share a package or live in separately versioned packages, including in different repositories.

## Require a contract and bind a provider

The [binary frame project](02-binary-frame.md) has this package manifest.

```truss
package "frame-check" {
    requires FrameLength from "net/frame-length" version "1.0.0"
    bind FrameLength to provider "net/big-endian-frame-length" version "1.0.0"
}
```

The `requires` line makes the published `FrameLength` contract available to the package. The `bind` line chooses an implementation for that contract. Both lines request exact versions. The contract ID `net/frame-length` and provider ID `net/big-endian-frame-length` can belong to independently maintained packages.

A function opts into the dependency using `imports`. This function from [the project source](../../programs/frame-check/main.truss) names the imported contract `Frame` within its body.

```truss
function payload_fits(bytes: &Slice<UInt8>) -> Bool
    imports Frame = FrameLength
    effects { read(bytes) }
{
    match Frame.read(bytes) {
        Success(length) => {
            proof { assert bytes.len >= 2 }
            UnsignedWord(length) <= bytes.len - 2
        },
        Error(_) => false,
    }
}
```

`FrameLength` names the contract in the package manifest. `Frame` is a local alias for calling its functions and naming its public types, as in `Frame.ParseError`. The caller can use the contract's guarantee that success implies a two-byte header. The provider's private helpers and representation stay inside the implementation. See [Writing contracts](09-writing-contracts.md) for the declarations behind those guarantees.

## Select a provider across targets

The `bind` declaration chooses a provider by public package ID and version. The build target chooses which variant of that release to use, if the release has variants. The same filesystem binding works on ARM64 and x86-64 macOS, ARM64 Linux, and Linux amd64.

```truss
package "file-tool" {
    requires Files from "truss/io/files" version "1.0.0"
    bind Files to provider "truss/io/files/local" version "1.0.0"
}
```

Use an ordinary package when its source and dependencies work on every supported target. For example, a program can choose the linear or hash `ScalarMap` provider independently of the output target. When a provider needs target-specific source or dependencies, give it a single public release root. Its `package.truss` contains only `variant` declarations. [ScalarMap providers](../../library/collections/scalar-map/README.md)

```truss
package "truss/io/files/local" {
    variant "aarch64-apple-darwin" path "macos"
    variant "x86_64-apple-darwin" path "macos"
    variant "aarch64-unknown-linux-gnu" path "linux"
    variant "x86_64-unknown-linux-gnu" path "linux"
}
```

Each `path` names a direct child directory of the release root. List each supported target once. Several triples can select the same directory, as the two macOS targets and the two Linux targets do here. Resolution fails when a variant package has no entry for the requested target.

The private variant directory contains the implementation sources, its `package.proof`, and an ordinary `package.truss` with the same package ID as the release root. Put the variant's `requires`, `bind`, and any Git `source` declarations in that private manifest. For the implemented contract, the manifest declares `requires` without a corresponding `bind`. Declare dependencies on their public package IDs and versions. The resolver applies the same output target throughout the dependency graph. Point local path dependencies, workspace mappings, and Git source subdirectories at the public release root. [Files release manifest](../../library/io/files/local/package.truss) · [Linux variant manifest](../../library/io/files/local/linux/package.truss)

Author and check evidence from the release root with the dependencies available locally. For example, this selects the ARM64 Linux variant.

```sh
target=aarch64-unknown-linux-gnu
truss lock --offline --target "$target"
truss proof update --target "$target"
truss proof inspect --target "$target"
truss proof check --target "$target"
truss-bootstrap proof check --target "$target"
```

Publish the target locks at the release root and the proof beside the selected implementation. A shared directory has one published proof. Replay it for each target that selects the directory. Consumers create their own matching target locks, which pin the release and selected variant manifests, sources, and dependency proofs. Use the same target when checking or building. [Lock and proof identities](../compiler/packages-and-evidence.md#packages-and-source-layout)

## Resolve releases from Git

Each published package has an ID and an exact release version. The Git tag for `truss/collections/vec` version `1.0.0` is `truss/collections/vec@1.0.0`. First-party `truss/` packages come from the Truss repository. Truss reads the part of the ID after `truss/` as a path under `library/` at the tagged commit. A third-party dependency declares its repository and directory explicitly.

```truss
package "frame-check" {
    requires FrameLength from "git.example.org/river/frame/contract" version "1.2.0"
    bind FrameLength to provider "git.example.org/river/frame/inline" version "1.1.0"
    source "git.example.org/river/frame/contract" git "https://git.example.org/river/frame.git" subdir "contract"
    source "git.example.org/river/frame/inline" git "https://git.example.org/river/frame.git" subdir "inline"
}
```

For Git releases, publish the contract and provider in separate packages with their own proofs. One repository can host both. Tag a provider with variants once per release, with the selector manifest, private variants, and publisher locks in the tagged commit. In a standalone consumer, run `truss lock --target <triple>` to resolve the tags for that target. The package lock records the exact dependency graph and digests. Its companion source lock records the repositories, commits, and directories used to obtain those inputs. Commit both files. A fresh checkout can run `truss fetch --locked --target <triple>` to restore the locked target's packages to its local store.

For an offline build from a prepared store, use the matching target lock.

```sh
target=x86_64-unknown-linux-gnu
truss fetch --offline --locked --target "$target"
truss build --offline --locked --target "$target"
```

Darwin uses `package.lock` and `package.sources.lock`. Linux uses `package.<target>.lock` and, for Git acquisitions, `package.<target>.sources.lock`. When creating or refreshing a lock with `truss lock --offline --target <triple>`, the selected graph must be available locally. A lock for another target can supply previously approved commits for shared releases. If the requested target selects a different variant of one of those releases, the toolchain checks it against that commit.

For an ordinary consumer package, use `truss outdated` to discover Git upgrades and `truss update --dry-run` to preview them. Run `truss update` to advance eligible packages together or `truss update PACKAGE@VERSION` to request an exact release. `truss update --patch` limits the search to patch releases. These commands use the ordinary lock pair. After applying an update, relock each Linux target you build.

To change the dependencies of a provider with variants, edit the dependency declarations in the relevant private `package.truss`. Run `truss lock --target <triple>` from the public release root for each affected target, then replay the variant's proof against the new lock.

If a Git lock or update is interrupted while publishing files, rerun `truss lock` with the same target to recover the approved inputs. Add `--offline` to refresh the lock after a local manifest edit while preserving existing Git pins.

## Work with local packages

A `truss.workspace` file selects sources for work in a shared checkout. A `package ID VERSION` line selects a first-party package from its path under `library/`. A `package ID VERSION PATH` line can give a package an explicit path relative to the workspace file. A workspace build reads the matching package files in place and uses prepared releases for other coordinates. `truss fetch --locked --target <triple>` can restore previously approved release inputs while you edit the workspace manifest. For a one-time override, run `truss build --override 'truss/collections/vec@1.0.0=../truss/library/collections/vec'`. A workspace `truss lock` saves the selected development graph in `package.dev.lock` for Darwin or `package.<target>.dev.lock` for Linux. `truss build --locked` checks against the saved graph.

A package built alongside a sibling can refer directly to its package directory. These paths resolve relative to the manifest that declares them. Publishable packages use exact release dependencies and can select their live sources through the workspace map during development.

```truss
package "frame-check" {
    requires FrameLength from path "../frame-contract"
    bind FrameLength to provider path "../fast-frame"
}
```

## Resolve dependencies and check pins

The installed toolchain resolves bundled standard-library packages offline during ordinary package commands. For a new package that uses bundled or other local dependencies, write its lock with `truss lock --offline`. Run `truss fetch --offline --locked --target <triple> <package>` to restore dependencies for a specific target. Without `--target`, `truss fetch --locked` reads `package.lock`, including on Linux.

Within a consuming package, the local store uses each dependency's manifest ID and version, such as `packages/truss/io/files/1.0.0/`. A provider has its own ID. The binary frame project includes its own local store in `programs/frame-check/packages/`. The lock records the root manifest, target, resolved dependencies, and content pins. Commit it alongside the manifest for reproducible builds.

To see a content pin catch a change, copy the frame project and first check its existing lockfile.

```sh
work=$(mktemp -d)
frame="$work/frame-check"
mkdir "$frame"
cp programs/frame-check/main.truss programs/frame-check/package.truss programs/frame-check/package.lock "$frame/"
cp -R programs/frame-check/packages "$frame/"
truss check "$frame"
```

Then add a newline to the selected provider in the copy and check again.

```sh
printf '\n' >> "$frame/packages/net/big-endian-frame-length/1.0.0/big_endian.truss"
truss check "$frame"
```

The self-hosted compiler reports `missing or stale package.lock. Run truss lock.` The newline changes the content digest. Restoring the original file restores the pin. For a reviewed change to your own dependencies, use `truss lock "$frame"` and inspect the updated lockfile. [Reusing proofs and checking executables](13-reusing-proofs.md) walks through an intentional provider replacement.

## Own the evidence with the source

The package proof standard defines a `package.proof` beside each implementation's sources. A provider publishes it at the package root or in each private variant directory. The provider's proof covers conformance to the public contract. A contract package can publish evidence for its own public lemmas. An application can publish its caller proof with its source. The proof can use the public contract directly, so a different conforming provider can satisfy the same requirement. The selected packages and their evidence are pinned in the application's lock. The checked store example exercises direct provider publication and pinned import in both compilers. [Publish and check a package proof](13-reusing-proofs.md#publish-and-check-a-package-proof) · [Package proof standard](../compiler/packages-and-evidence.md)

---

← [Errors and cleanup](06-errors-and-cleanup.md) · [Contents](README.md) · [Effects and host interfaces](08-effects-and-host-interfaces.md) →
