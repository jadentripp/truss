#!/bin/sh
set -eu

usage() {
    printf 'usage: sh tools/install-truss.sh <new-install-directory> [expected-version]\n' >&2
    exit 2
}

if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then usage; fi
install_argument=$1
expected_version=${2:-}
case "$expected_version" in --*) usage ;; esac
source_root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd -P)
host="$(uname -s):$(uname -m)"
case "$host" in
    Darwin:arm64) target=aarch64-apple-darwin ;;
    Darwin:x86_64) target=x86_64-apple-darwin ;;
    Linux:aarch64|Linux:arm64) target=aarch64-unknown-linux-gnu ;;
    Linux:x86_64|Linux:amd64) target=x86_64-unknown-linux-gnu ;;
    *)
        printf 'unsupported installation host: %s\n' "$host" >&2
        printf 'Use ARM64 or x86-64 macOS, ARM64 Linux, or amd64 Linux.\n' >&2
        exit 2
        ;;
esac
parent=$(CDPATH= cd -- "$(dirname -- "$install_argument")" && pwd)
name=$(basename -- "$install_argument")
destination="$parent/$name"
if [ -e "$destination" ] || [ -L "$destination" ]; then
    printf 'install directory already exists: %s\n' "$destination" >&2
    exit 1
fi

umask 022
stage=$(mktemp -d "$parent/.truss-install.XXXXXX")
trap 'rm -rf "$stage"' EXIT
trap 'exit 1' HUP INT TERM
compiler="$stage/work/compiler"
install_root="$stage/install/$name"
sources="$stage/sources"
manifest="$stage/source-paths"
author_skill=skills/truss-package-author/SKILL.md
mkdir -p "$sources" "$stage/work" "$install_root/bin" "$install_root/share/truss"
(
    cd "$source_root"
    set -- LICENSE.md truss.workspace tools/truss-cli.sh "$author_skill" \
        bootstrap/Cargo.toml bootstrap/Cargo.lock bootstrap/build.rs bootstrap/src verification compiler library
    if [ -e .git ]; then
        git ls-files --cached --deduplicate -z -- "$@" ':(exclude)library/proof-catalog' \
            ':(exclude,glob)library/**/*.py' > "$manifest"
    else
        # A source archive supplies the inventory through its extracted files.
        find "$@" \( -path library/proof-catalog -o -path '*/packages/.proof-catalog' \
            -o -type d \( -name build -o -name target -o -path '*/packages/truss' \) \) -prune \
            -o \( ! -type d ! -name .DS_Store ! -path 'library/*.py' -print0 \) > "$manifest"
    fi
    # Live fixtures use checkout tooling that is outside the installed library.
    COPYFILE_DISABLE=1 tar -cf "$stage/sources.tar" --no-recursion --null \
        --exclude=library/network/tls-stream/tests/openssl \
        --exclude=library/network/dns/configured/client/tests/loopback \
        --exclude=library/network/http-server/tests/reactor \
        --exclude=library/network/http-two/tests/reactor \
        --exclude=library/database/sql/pool/owned/tests/postgres \
        --exclude=library/database/sql/pool/owned/tests/sqlite \
        --exclude=library/database/postgres/test-fixtures/commit-fault.sql \
        --exclude=library/io/rooted-files/tests/stream-relay/linux \
        --exclude=library/io/rooted-files/tests/stream-relay/check-linux.sh \
        -T "$manifest"
)
COPYFILE_DISABLE=1 tar -xmf "$stage/sources.tar" -C "$sources"
special=$(find "$sources" ! -type d ! -type f -print)
if [ -n "$special" ]; then
    printf 'expected regular installation sources, found %s\n' "$special" >&2
    exit 1
fi
chmod -R u=rwX,go=rX "$sources"

# Cargo gives workspace members path-independent crate identities.
cat > "$sources/Cargo.toml" <<'WORKSPACE'
[workspace]
members = ["bootstrap"]
resolver = "3"
WORKSPACE
cp "$sources/bootstrap/Cargo.lock" "$sources/Cargo.lock"
(
    cd "$sources"
    cargo build --locked --offline --release --manifest-path "$sources/Cargo.toml" \
        --target-dir "$stage/cargo-target" --package truss --bin truss
)
c0="$stage/cargo-target/release/truss"
c1="$stage/work/truss-c1"
c2="$compiler/build/$target/truss-compiler"
version_line=$(env PATH=/nonexistent "$c0" --version)
version=${version_line#truss }
if [ "$version" = "$version_line" ]; then
    printf 'unexpected bootstrap version output: %s\n' "$version_line" >&2
    exit 1
fi
case "$version" in
    ''|*[!a-zA-Z0-9._-]*) printf 'invalid compiler version: %s\n' "$version" >&2; exit 1 ;;
esac
if [ -n "$expected_version" ] && [ "$expected_version" != "$version" ]; then
    printf 'expected Truss %s, built %s\n' "$expected_version" "$version" >&2
    exit 1
fi
set --
mkdir "$compiler"
cp "$sources/compiler/"*.truss "$compiler/"
lock=package.lock
if [ "$target" != aarch64-apple-darwin ]; then
    set -- --target "$target"
    lock=package.$target.lock
fi
cp "$sources/compiler/$lock" "$compiler/"
env PATH=/nonexistent TRUSS_LIBRARY_ROOT="$sources" "$c0" fetch --offline --locked --target "$target" "$compiler"
env PATH=/nonexistent "$c0" build "$compiler" "$@" -o "$c1"
env PATH=/nonexistent "$c1" build "$compiler" "$@"
if [ "$(env PATH=/nonexistent "$c2" --version)" != "$version_line" ]; then
    printf 'bootstrap and self-hosted compiler versions differ\n' >&2
    exit 1
fi
env PATH=/nonexistent "$c2" check "$compiler" --replay-only "$@"
env PATH=/nonexistent "$c2" build "$compiler" "$@" -o "$stage/work/truss-c3"
cmp "$c2" "$stage/work/truss-c3"

cp "$c2" "$install_root/share/truss/truss-compiler"
cp "$sources/tools/truss-cli.sh" "$install_root/bin/truss"
chmod 755 "$install_root/bin/truss"
cp "$c0" "$install_root/bin/truss-bootstrap"
cp "$sources/LICENSE.md" "$install_root/share/truss/LICENSE"
mkdir -p "$install_root/share/truss/$(dirname -- "$author_skill")"
cp "$sources/$author_skill" "$install_root/share/truss/$author_skill"
mv "$sources/library" "$install_root/share/truss/library"
cp "$sources/truss.workspace" "$install_root/share/truss/truss.workspace"
cp -R "$compiler" "$install_root/share/truss/compiler"
printf '%s\n' "$version" > "$install_root/share/truss/VERSION"
if [ "$target" != aarch64-apple-darwin ]; then
    printf '%s\n' "$target" > "$install_root/share/truss/TARGET"
fi
# Moving into the parent preserves the completed directory as the unit of installation.
if ! mv -n "$install_root" "$parent/" || [ -d "$install_root" ]; then
    printf 'could not publish install directory: %s\n' "$destination" >&2
    exit 1
fi
printf 'Installed Truss %s in %s\n' "$version" "$destination"
