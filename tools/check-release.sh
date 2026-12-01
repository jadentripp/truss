#!/bin/sh
set -eu

usage() {
    cat <<'USAGE'
usage: sh tools/check-release.sh [--jobs N] [--keep-work] [--source-archive]

Check one clean release candidate on the installer host.
Supported hosts are ARM64 macOS, x86-64 macOS, ARM64 Linux, and amd64 Linux.
--jobs N runs up to N independent checks at once (default 3).
--keep-work retains the candidate and logs after success. Failures always retain them.
--source-archive also checks installation from a Git-less source archive.
USAGE
}

jobs=3
keep_work=false
source_archive=false
while [ "$#" -gt 0 ]; do
    case "$1" in
        --jobs)
            case ${2:-} in
                ''|*[!0-9]*) usage >&2; exit 2 ;;
            esac
            if ! [ "$2" -gt 0 ] 2>/dev/null; then usage >&2; exit 2; fi
            jobs=$2
            shift
            ;;
        --keep-work) keep_work=true ;;
        --source-archive) source_archive=true ;;
        --help|-h) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift
done

root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd -P)
cd "$root"
case "$(uname -s):$(uname -m)" in
    Darwin:arm64) target=aarch64-apple-darwin ;;
    Darwin:x86_64) target=x86_64-apple-darwin ;;
    Linux:aarch64|Linux:arm64) target=aarch64-unknown-linux-gnu ;;
    Linux:x86_64|Linux:amd64) target=x86_64-unknown-linux-gnu ;;
    *) printf 'Release checks require ARM64 or x86-64 macOS, ARM64 Linux, or amd64 Linux.\n' >&2; exit 2 ;;
esac

clean_revision() {
    if [ "$(git rev-parse --show-toplevel)" != "$root" ]; then
        printf 'Run the release check from its Git checkout.\n' >&2
        return 1
    fi
    changes=$(git --no-optional-locks status --porcelain=v1 --untracked-files=normal) || return 1
    if [ -n "$changes" ]; then
        printf 'Release checks require a clean checkout.\n' >&2
        return 1
    fi
    git rev-parse --verify HEAD
}
revision=$(clean_revision)

work=$(mktemp -d "${TMPDIR:-/tmp}/truss-release.XXXXXX")
suite_runner_pid=
cleanup() {
    status=$?
    if [ -n "$suite_runner_pid" ]; then
        kill -TERM "$suite_runner_pid" 2>/dev/null || :
        wait "$suite_runner_pid" || :
    fi
    if [ "$status" -ne 0 ] || [ "$keep_work" = true ]; then
        printf 'Retained release workspace: %s\n' "$work"
    else
        rm -rf "$work"
    fi
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

run_suites() {
    python3 -B tools/run-release-suites.py --jobs "$jobs" --logs "$work/logs" "$@" &
    suite_runner_pid=$!
    status=0
    wait "$suite_runner_pid" || status=$?
    suite_runner_pid=
    return "$status"
}

install="$work/install"
payload="$install/share/truss"
c0="$install/bin/truss-bootstrap"
c2="$install/bin/truss"

candidate_identity() {
    current_revision=$(clean_revision) || return 1
    if [ "$current_revision" != "$revision" ]; then
        printf 'The checkout revision changed during release checks.\n' >&2
        return 1
    fi
    PYTHONPATH="$root/tools" python3 -B - "$install" "$target" "$current_revision" <<'PY'
import json
from pathlib import Path
import sys

from assurance_identity import installation, installed_target

root, target, revision = sys.argv[1:]
root = Path(root)
if installed_target(root) != target:
    raise SystemExit(f"Installed target differs from the installer host {target}")
print(json.dumps({"commit": revision, "target": target, **installation(root)}, sort_keys=True))
PY
}

prepare_model() (
    package="$work/$1"
    mkdir "$package"
    printf 'package "%s" {}\n' "$1" > "$package/package.truss"
    cp "bootstrap/tests/fixtures/$2.truss" "$package/main.truss"
    # verify-core uses ordinary package.lock for its portable source projection.
    env PATH=/nonexistent "$c0" lock --offline "$package"
    env PATH=/nonexistent "$c0" verify-core "$package" --sequential --function "$3" \
        --expect-contract "$4" --model-plan > "$work/$1.plan"
)

printf 'Checking release commit %s for %s\n' "$revision" "$target"
mkdir "$work/logs"
printf 'Installing candidate. Log %s\n' "$work/logs/install.log"
sh tools/install-truss.sh "$install" > "$work/logs/install.log" 2>&1 || {
    status=$?
    cat "$work/logs/install.log" >&2
    exit "$status"
}
candidate_identity > "$work/candidate.json"
cat "$work/candidate.json"

lean_toolchain=$(cat verification/lean-toolchain)
lean_version=$("${LEAN:-lean}" --version)
case "$lean_version" in
    *"version ${lean_toolchain##*:v},"*) ;;
    *) printf 'Expected Lean %s, found %s.\n' "$lean_toolchain" "$lean_version" >&2; exit 1 ;;
esac

{
    prepare_model clear-span compositional-fill clear_span \
        bbd6ae2f238a4ac26604d655c98f875cd19651044bbe0ac68de9fcfd6a07ad6a
    prepare_model portable-prefix-loop compositional-prefix-loop fill_prefix \
        36323123f9c8f2fbdc07d9b642cd472dbcd7b8c14186264e373c7423aaa9bed3
    prepare_model portable-shifted-store compositional-shifted-store replace \
        03e2ba18f4469e6a553eb54fdf58a87362c115065f9d7a0f1a38859a5697d9ab

    byte_order="$work/byte-order"
    mkdir "$byte_order"
    cp bootstrap/tests/fixtures/byte-order/*.truss "$byte_order/"
    env PATH=/nonexistent "$c0" lock --offline --target aarch64-apple-darwin "$byte_order"

    sha256="$work/sha256"
    mkdir "$sha256"
    cp library/crypto/sha256/tests/canonical-digest/*.truss \
        library/crypto/sha256/tests/canonical-digest/package.lock "$sha256/"
    env PATH=/nonexistent "$c0" fetch --offline --locked --target aarch64-apple-darwin "$sha256"

    cp -R "$payload/library/collections/deque" "$work/native-smoke-bootstrap"
    cp -R "$payload/library/collections/deque" "$work/native-smoke-self-hosted"
} > "$work/logs/model-inputs.log" 2>&1

set -- --suite source-distribution python3 -B tools/source_distribution.py "$install" "$work"
if [ "$source_archive" = true ]; then set -- "$@" --archive; fi
set -- "$@" \
    --suite library-proof-replay python3 -B tools/source_distribution.py "$install" "$work" \
        --replay-library --jobs "$jobs" \
    --suite native-smoke-bootstrap env PATH=/nonexistent "$c0" test \
        "$work/native-smoke-bootstrap" --target "$target" \
    --suite native-smoke-self-hosted env PATH=/nonexistent "$c2" test \
        "$work/native-smoke-self-hosted" --target "$target" \
    --suite lean sh verification/check.sh "$work/clear-span.plan" \
        --portable-prefix-loop "$work/portable-prefix-loop.plan" \
        --portable-shifted-store "$work/portable-shifted-store.plan" \
    --suite byte-order env PATH=/nonexistent "$c0" verify-core "$byte_order" --byte-order \
    --suite sha256 env PATH=/nonexistent "$c0" verify-core "$sha256" --sha256-rounds

if [ "$target" = aarch64-apple-darwin ]; then
    # These tests inspect Darwin ARM64 images and adapters.
    set -- "$@" \
        --suite compiler-conformance cargo test --release --locked --offline \
            --manifest-path bootstrap/Cargo.toml --bin truss --test stage_one -- \
            generated_conformance:: \
            memory_artifact::tests::checks_linked_mutex_predicate_and_candidate_effects \
            memory_artifact::tests::checks_resigned_channel_copy_and_publication_mutations \
            core_derivation::verifies_actual_typed_core_and_links_the_loop_and_helper \
            typed_storage::closed_heap_verifier_checks_typed_slots_and_rejects_a_spare_capacity_read \
        --suite proof-cache-decoder env PATH=/nonexistent "$c0" verify "$payload/compiler" \
            --function proof_cache_decode_step --image "$payload/truss-compiler" \
        --suite branch-displacement env PATH=/nonexistent "$c0" verify "$payload/compiler" \
            --function a64_branch_delta --image "$payload/truss-compiler"
elif [ "$target" = x86_64-apple-darwin ]; then
    # These tests inspect Darwin x86-64 images and adapters.
    set -- "$@" \
        --suite compiler-conformance cargo test --release --locked --offline \
            --manifest-path bootstrap/Cargo.toml --bin truss --test macho_amd64 -- \
            amd64_macos_ amd64_decode:: darwin_amd64:: \
        --suite proof-cache-decoder env PATH=/nonexistent "$c0" verify "$payload/compiler" \
            --target "$target" --function proof_cache_decode_step --image "$payload/truss-compiler" \
        --suite branch-displacement env PATH=/nonexistent "$c0" verify "$payload/compiler" \
            --target "$target" --function a64_branch_delta --image "$payload/truss-compiler" \
        --suite host-sites env PATH=/nonexistent "$c0" verify "$payload/compiler" \
            --target "$target" --host --image "$payload/truss-compiler"
else
    case "$target" in
        aarch64-unknown-linux-gnu) elf_test=elf_exec ;;
        x86_64-unknown-linux-gnu) elf_test=elf_amd64 ;;
    esac
    set -- "$@" --suite compiler-conformance cargo test --release --locked --offline \
        --manifest-path bootstrap/Cargo.toml --bin truss --test elf_dynamic --test "$elf_test"
fi

run_suites "$@"
candidate_identity > "$work/final-identity.json"
if ! cmp -s "$work/candidate.json" "$work/final-identity.json"; then
    printf 'The installed candidate changed during release checks.\n' >&2
    exit 1
fi
printf 'Release checks passed for %s at %s.\n' "$target" "$revision"
