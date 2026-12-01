#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
    printf 'usage: sh %s BOOTSTRAP_COMPILER SELF_HOSTED_COMPILER\n' "$0" >&2
    exit 2
fi

bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
backend=$(CDPATH= cd -- "$fixture/../.." && pwd -P)
checkout=$(CDPATH= cd -- "$backend/../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-tls-engine.XXXXXX")
trap 'rm -rf -- "$work"' EXIT

case "$(uname -m)" in
    arm64) target=aarch64-apple-darwin; lock=package.lock ;;
    x86_64) target=x86_64-apple-darwin; lock=package.$target.lock ;;
    *) printf 'unsupported macOS architecture\n' >&2; exit 2 ;;
esac
export TRUSS_LIBRARY_ROOT="$checkout"
mkdir -p "$work/probe" "$work/backend/rustls/adapter"
cp "$fixture/main.truss" "$fixture/package.truss" "$fixture/$lock" "$work/probe/"
cp "$backend/package.truss" "$backend/$lock" "$backend/package.proof" "$backend/tls_backend.truss" \
    "$work/backend/"
cp "$backend/rustls/package.truss" "$backend/rustls/$lock" "$work/backend/rustls/"
cp "$backend/rustls/adapter/package.truss" "$backend/rustls/adapter/package.proof" \
    "$backend/rustls/adapter/rustls_backend.truss" "$work/backend/rustls/adapter/"

for package in "$work/backend" "$work/backend/rustls"; do
    "$bootstrap" fetch --locked --offline --target "$target" "$package"
    "$bootstrap" proof check --target "$target" "$package"
    "$self_hosted" proof check --target "$target" "$package"
done
"$bootstrap" check --target "$target" "$work/probe"
"$self_hosted" check --target "$target" "$work/probe"

bundle=$work/bundle
sh "$backend/tests/stage-native-fixture.sh" "$bootstrap" "$target" "$work/probe" "$bundle"
"$bootstrap" build-native --target "$target" "$work/probe" "$bundle" loopback-bootstrap
"$bootstrap" build-native --compiler "$self_hosted" --target "$target" "$work/probe" "$bundle" loopback-self-hosted
for image in loopback-bootstrap loopback-self-hosted; do
    "$bootstrap" verify-native --target "$target" --bound --package "$work/probe" "$bundle" "$image"
    "$bundle/$image" --system-roots
done
