---
name: truss-package-author
description: Author or revise a Truss contract, provider, or application. Configure package bindings and target variants, and publish proofs for offline replay.
---

# Author a Truss package

Prove public guarantees in the contract package, conformance in the provider, and caller claims in the application. State the effects, ownership, failure, and termination guarantees. Prove generic conformance for every type the contract admits, and keep target-specific premises with the provider.

## Choose the contract and provider

Declare the contract with `requires` and bind a public provider release. Use the same binding in applications, libraries, and the dependencies of private variants.

```truss
requires Files from "truss/io/files" version "1.0.0"
bind Files to provider "truss/io/files/local" version "1.0.0"
```

Use an ordinary provider manifest when one implementation suffices. The compiler emits instructions for the requested target. When the implementation or its dependencies vary by target, put a selector manifest at the public provider root.

```truss
package "truss/io/files/local" {
    variant "aarch64-apple-darwin" path "macos"
    variant "x86_64-apple-darwin" path "macos"
    variant "aarch64-unknown-linux-gnu" path "linux"
    variant "x86_64-unknown-linux-gnu" path "linux"
}
```

Put each implementation in the named direct child directory. Its `package.truss` declares the same public package ID. Use `requires` for the contract it implements, and include a binding for each contract it consumes. Bindings and local dependency paths point to release roots. Truss resolves private variants throughout the dependency graph using the build's output target. List the targets you support, and share a directory across targets when its sources and evidence work for each.

## Lock, prove, and test

Use an explicit target for locking, fetching, and checking a variant. The installed CLI defaults ordinary builds to its installation target. Proof commands and `fetch --locked` default to the ordinary Darwin lock.

1. From the public package root, run `truss lock --offline --target <target>` for prepared inputs. For Git dependencies, use `truss lock --target <target>` to acquire releases and `truss fetch --offline --locked --target <target>` to restore approved local inputs. Review the selected pins. Workspace locks record local development selections. Produce publishable locks from standalone package roots.
2. Use `truss check` and the smallest relevant Truss test while editing. When an implementation's published claims or premises change, run `truss proof update --target <target>` from the public root and inspect coverage with `truss proof inspect --target <target>`. Proof commands use the root target lock and read or write `package.proof` in the selected variant. If an imported proof fails, identify the pinned package and claim and repair it at its source.
3. Before publishing, replay with `truss-bootstrap proof check --target <target>` and `truss proof check --target <target>` for each declared target. For a portable release with an ordinary `package.lock`, use `aarch64-apple-darwin` for its published proof. Run the package's `truss test` suite on the selected native target where supported. State what the proofs and tests cover.
4. Keep the manifest, sources, root package locks, and generated proofs in the same revision. Include any matching Git source locks. Darwin uses `package.lock` and `package.sources.lock`. Linux uses the target-qualified `package.<target>.lock` and `package.<target>.sources.lock`. Keep build outputs and generated dependency caches outside Git.
