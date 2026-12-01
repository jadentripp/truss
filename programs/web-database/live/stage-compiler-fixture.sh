stage_trial_compilers() (
    checkout=$1
    work=$2
    mkdir -p "$work/bootstrap" "$work/compiler" "$work/bin"
    cp "$checkout/bootstrap/Cargo.toml" "$checkout/bootstrap/Cargo.lock" "$checkout/bootstrap/build.rs" "$work/bootstrap/"
    cp -R "$checkout/bootstrap/src" "$work/bootstrap/"
    case "$(uname -m)" in
        arm64) target=aarch64-apple-darwin; lock=package.lock ;;
        x86_64) target=x86_64-apple-darwin; lock=package.$target.lock ;;
        *) printf 'unsupported macOS architecture\n' >&2; exit 2 ;;
    esac
    cp "$checkout"/compiler/*.truss "$checkout/compiler/$lock" "$work/compiler/"
    ln -s "$checkout/verification" "$work/verification"
    cargo build --locked --offline --release --target-dir "$work/target" --manifest-path "$work/bootstrap/Cargo.toml"
    TRUSS_LIBRARY_ROOT="$checkout" "$work/target/release/truss" fetch --offline --locked --target "$target" "$work/compiler"
    "$work/target/release/truss" build --offline --target "$target" "$work/compiler" -o "$work/bin/truss-self-hosted"
)
