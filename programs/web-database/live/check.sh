#!/bin/sh
set -eu

if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    printf 'usage: sh check.sh OPENSSL_PREFIX LOCAL_POSTGRES_IMAGE_ID [STAGED_TLS_TRIAL]\n' >&2
    exit 2
fi
prefix=$(CDPATH= cd -- "$1" && pwd -P)
image=$2
context=${TRUSS_DOCKER_CONTEXT:-desktop-linux}
python=${TRUSS_TLS_TEST_PYTHON:-python3}
case "$image" in
    sha256:*) ;;
    *) printf 'supply a local PostgreSQL image ID beginning with sha256:\n' >&2; exit 2 ;;
esac
if ! "$python" -B -c 'import ssl; raise SystemExit(0 if ssl.HAS_TLSv1_3 else 1)'; then
    printf 'set TRUSS_TLS_TEST_PYTHON to a Python interpreter with TLS 1.3 support\n' >&2
    exit 2
fi
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../.." && pwd -P)
case "$(uname -m)" in
    arm64) target=aarch64-apple-darwin; lock=package.lock; native_lock=package.native.lock; platform=linux/arm64 ;;
    x86_64)
        target=x86_64-apple-darwin
        lock=package.$target.lock
        native_lock=package.$target.native.lock
        platform=linux/amd64
        ;;
    *) printf 'unsupported macOS architecture\n' >&2; exit 2 ;;
esac
fixture="$checkout/library/network/tls-stream/tests/openssl"
tls_fixture="$checkout/library/network/tls-stream/engine/backend/tests/stage-native-fixture.sh"
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-web-database-live.XXXXXX")
container=
cleanup() {
    if [ -n "$container" ]; then
        docker --context "$context" rm --force --volumes "$container" >/dev/null 2>&1 || :
    fi
    rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

. "$here/stage-compiler-fixture.sh"
if [ "$#" -eq 3 ]; then
    trial=$(CDPATH= cd -- "$3" && pwd -P)
elif [ -n "${TRUSS_NATIVE_BOOTSTRAP:-}" ] && [ -n "${TRUSS_NATIVE_SELF_HOSTED:-}" ]; then
    trial=
else
    trial="$work/trial"
    stage_trial_compilers "$checkout" "$trial"
fi
bootstrap=${TRUSS_NATIVE_BOOTSTRAP:-"$trial/target/release/truss"}
self_hosted=${TRUSS_NATIVE_SELF_HOSTED:-"$trial/bin/truss-self-hosted"}
if [ ! -x "$bootstrap" ] || [ ! -x "$self_hosted" ]; then
    printf 'supply both stock compiler binaries or a staged compiler trial\n' >&2
    exit 2
fi
app="$work/app"
bundle="$work/bin"
certificates="$work/certificates"
database_certs="$work/database-certs"
mkdir "$app" "$certificates" "$database_certs"
cp "$here/"*.truss "$here/$lock" "$app/"
cp "$here/scheduling/counter_admission.truss" "$app/"
cp "$here/../counter.truss" "$here/../form.truss" "$here/../json.truss" "$here/../request.truss" "$here/../routes.truss" "$app/"
TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target "$target" "$app"
sh "$tls_fixture" "$bootstrap" "$target" "$app" "$bundle"
cmp "$here/$native_lock" "$bundle/$native_lock"

env PATH=/nonexistent "$bootstrap" build-native --target "$target" "$app" "$bundle" web-database-c0
env PATH=/nonexistent "$bootstrap" build-native --compiler "$self_hosted" --target "$target" "$app" "$bundle" web-database-c2
for stage in c0 c2; do
    env PATH=/nonexistent "$bootstrap" verify-native --target "$target" --bound --package "$app" "$bundle" "web-database-$stage"
done
"$bootstrap" verify "$app" --target "$target" --host --image "$bundle/web-database-c2" > "$work/linked.txt"
for symbol in open call close; do
    grep -F "assumption darwin.libtruss-tls-engine.truss_tls_engine_$symbol.v1" "$work/linked.txt" >/dev/null
done
for premise in getentropy.exclusive-byte-span.kernel-entropy pipe.owned-descriptor-pair fork getppid waitpid; do
    grep -F "assumption darwin.libSystem.$premise.v1" "$work/linked.txt" >/dev/null
done

. "$fixture/fixture-certs.sh"
create_fixture_certificates "$prefix/bin/openssl" "$certificates"
create_fixture_certificates "$prefix/bin/openssl" "$database_certs"
password="$work/password"
fixture_password=$(printf '%0256d' 0)
printf '%s' "$fixture_password" > "$password"
container=$(docker --context "$context" run --detach --rm --pull never --platform "$platform" \
    --publish 127.0.0.1::5432/tcp --tmpfs /var/lib/postgresql:rw,size=134217728 \
    --mount "type=bind,source=$database_certs,target=/source,readonly" \
    --env POSTGRES_DB=truss_provider --env POSTGRES_PASSWORD=truss-disposable-admin \
    --env POSTGRES_INITDB_ARGS=--auth-host=scram-sha-256 \
    --env POSTGRES_HOST_AUTH_METHOD=scram-sha-256 --entrypoint /bin/sh "$image" -ceu '
        mkdir /tmp/truss-certs
        cp /source/server.pem /source/server.key /tmp/truss-certs/
        chown -R postgres:postgres /tmp/truss-certs
        chmod 600 /tmp/truss-certs/server.key
        exec /usr/local/bin/docker-entrypoint.sh postgres -c ssl=on \
            -c ssl_cert_file=/tmp/truss-certs/server.pem -c ssl_key_file=/tmp/truss-certs/server.key
    ')

attempts=0
until docker --context "$context" exec "$container" pg_isready -q -h 127.0.0.1; do
    attempts=$((attempts + 1))
    if [ "$attempts" -ge 100 ]; then
        docker --context "$context" logs "$container"
        exit 1
    fi
    sleep 0.2
done
sql() {
    docker --context "$context" exec -i --user postgres "$container" \
        psql -qAt -U postgres -d truss_provider -v ON_ERROR_STOP=1 "$@"
}
docker --context "$context" exec --user postgres "$container" postgres --version
sql -c "CREATE ROLE truss_client LOGIN PASSWORD '$fixture_password'"
sql -c 'CREATE TABLE truss_live_counter (id int4 PRIMARY KEY, value int8 NOT NULL CHECK (value >= 0)); GRANT SELECT, INSERT, UPDATE ON truss_live_counter TO truss_client'
sql -v table=truss_live_counter < "$checkout/library/database/postgres/test-fixtures/commit-fault.sql"
sql < "$here/database-gate.sql"
. "$here/database-gate.sh"

mapping=$(docker --context "$context" port "$container" 5432/tcp)
case "$mapping" in
    127.0.0.1:*) port=${mapping#127.0.0.1:} ;;
    *) printf 'unexpected PostgreSQL loopback mapping\n' >&2; exit 1 ;;
esac
case "$port" in
    ""|*[!0-9]*) printf 'unexpected PostgreSQL port\n' >&2; exit 1 ;;
esac

for stage in c0 c2; do
    sql -c 'TRUNCATE TABLE truss_live_counter'
    start_database_gate "$work/gate-$stage"
    test_result=0
    "$python" -B "$here/test_https.py" "$bundle/web-database-$stage" "$port" "$password" "$certificates" "$database_certs" \
        "$gate_path" || test_result=$?
    finish_database_gate
    [ "$test_result" -eq 0 ]
    value=$(sql -c 'SELECT value FROM truss_live_counter WHERE id = 1')
    [ "$value" = 9223372036854775807 ]
    printf 'PostgreSQL %s confirmed committed value after app restart = %s\n' "$stage" "$value"
done
