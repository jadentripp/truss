# 1. Install and run Truss

A Truss package has a manifest and source files. You'll install the toolchain, write a package that prints a greeting, then check, build, and run it.

## Install from source

Use an ARM64 or x86-64 Mac, an ARM64 GNU/Linux host, or an x86-64 GNU/Linux host. Install Rust and Cargo and the host C linker. On macOS, install the Apple command line tools. Run the installer from a checkout or a fresh extraction of the source archive. It uses pinned local inputs to build the Rust bootstrap and the compiler written in Truss. It replays the compiler's retained proofs and compares two consecutive self-hosted builds before installing the tools. [Linux qualification and platform support](reference-toolchain.md#host-and-target-support)

Run this from the repository root.

```sh
work=$(mktemp -d)
toolchain="$work/toolchain"
sh tools/install-truss.sh "$toolchain"
export PATH="$toolchain/bin:$PATH"
truss --version
```

Keep using this shell for the example commands. The installation stays in the temporary directory until that directory is removed.

The installer keeps each published `package.proof` alongside the package source. The toolchain obtains standard-library dependencies and their proof files from the installation.
[Reuse library proofs](13-reusing-proofs.md#reuse-existing-library-proofs)

- `truss` is the self-hosted compiler you use to check, build, run, and test packages.
- `truss-bootstrap` is the Rust compiler and independent executable verifier.

The installation also ships the [package-authoring skill](../../skills/truss-package-author/SKILL.md) at `share/truss/skills/truss-package-author/SKILL.md`.

## Create a package

Make a fresh directory for this example.

```sh
work=$(mktemp -d)
hello="$work/hello"
mkdir "$hello"
```

Save this as `$hello/package.truss`. The braces are empty because the example uses built-in language operations.

```truss
package "hello" {}
```

Save this as `$hello/main.truss`.

```truss
function main() -> UInt8 effects { write_stdout } {
    write_byte('H')
    write_byte('i')
    write_byte('\n')
    0
}
```

Execution starts at `main`. Its final expression supplies the exit status. Zero means success. The `write_stdout` effect declares what the three calls do outside the function. Other functions have their own effects, which we'll examine in [Effects and host interfaces](08-effects-and-host-interfaces.md).

## Check, build, and run

```sh
truss lock --offline "$hello"
truss check "$hello"
truss build "$hello"
truss run "$hello"
```

The first command writes a lock for your installation target, even for a package with no dependencies. The next command checks the source. The final command builds and runs the program and returns its exit status. You should see one line.

```text
Hi
```

You can also run the built executable directly in the matching host environment. These paths are relative to the package directory at `$hello`.

| Installation target | Lock | Executable |
| --- | --- | --- |
| ARM64 macOS | `package.lock` | `build/aarch64-apple-darwin/hello` |
| x86-64 macOS | `package.x86_64-apple-darwin.lock` | `build/x86_64-apple-darwin/hello` |
| ARM64 GNU/Linux | `package.aarch64-unknown-linux-gnu.lock` | `build/aarch64-unknown-linux-gnu/hello` |
| x86-64 GNU/Linux | `package.x86_64-unknown-linux-gnu.lock` | `build/x86_64-unknown-linux-gnu/hello` |

A package path is optional when the current directory already contains `package.truss`. Use `truss --help` for the self-hosted compiler's commands and the [toolchain reference](reference-toolchain.md) for command and lockfile details. The next project uses a locked package with two dependencies and a checked claim about a frame.

---

[Contents](README.md) · [Project — Check a binary frame](02-binary-frame.md) →
