#!/bin/sh
set -eu

case $0 in
    */*) executable=$0 ;;
    *) executable=$(command -v "$0") ;;
esac
bin=$(CDPATH= cd -- "${executable%/*}" && pwd -P)
payload=$bin/../share/truss
compiler=$payload/truss-compiler

needs_target() {
    if [ "$1" = batch ]; then
        case ${2-} in check|build) shift ;; *) return 1 ;; esac
    fi
    shift
    case ${1-} in -h|--help) return 1 ;; esac
    while [ "$#" -gt 0 ]; do
        case "$1" in
            --target) return 1 ;;
            --) break ;;
            -o|--output|--override|--case)
                shift
                if [ "$#" -eq 0 ]; then return 1; fi
                ;;
        esac
        shift
    done
    return 0
}

case ${1-} in
    lock|check|build|run|test|batch)
        if [ -f "$payload/TARGET" ] && IFS= read -r target < "$payload/TARGET" && needs_target "$@"
        then
            case "$target" in
                aarch64-unknown-linux-gnu|x86_64-unknown-linux-gnu|x86_64-apple-darwin)
                    action=$1
                    shift
                    if [ "$action" = batch ]; then
                        operation=$1
                        shift
                        set -- "$action" "$operation" --target "$target" "$@"
                    else
                        set -- "$action" --target "$target" "$@"
                    fi
                    ;;
            esac
        fi
        ;;
esac

# An x86-64 macOS installation selects its own target for every command, as
# an ARM64 macOS installation does. The bootstrap reads the same record.
case ${1-} in
    proof|caller-object)
        if [ -f "$payload/TARGET" ] && IFS= read -r target < "$payload/TARGET" &&
            [ "$target" = x86_64-apple-darwin ] && needs_target "$@"
        then
            action=$1
            shift
            if [ "$action" = proof ] && [ "$#" -gt 0 ]; then
                operation=$1
                shift
                set -- "$action" "$operation" --target "$target" "$@"
            else
                set -- "$action" --target "$target" "$@"
            fi
        fi
        ;;
esac

case ${1-} in
    build-native)
        case ${2-} in
            --self-hosted)
                shift 2
                exec "$bin/truss-bootstrap" build-native --compiler "$compiler" "$@"
                ;;
        esac
        exec "$bin/truss-bootstrap" "$@"
        ;;
    fetch|outdated|update|lock|stage-native|verify-native)
        exec "$bin/truss-bootstrap" "$@"
        ;;
    check|build|run|test|proof|batch)
        case ${2-} in
            -h|--help) ;;
            *) "$bin/truss-bootstrap" prepare-build "$@" ;;
        esac
        ;;
esac
exec "$compiler" "$@"
