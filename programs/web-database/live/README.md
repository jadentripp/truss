# Live HTTPS and PostgreSQL counter

The app serves one HTTP/1.x request per TLS 1.3 connection. It binds an
ephemeral IPv4 loopback port and prints the port to stdout. The Darwin
and Linux profiles share the request, SQL, and response sources.
One TLS reactor holds two peer slots with separate 4,608-byte request
buffers, 512-byte reply buffers, and absolute 15-second peer deadlines.
Two database workers and two cancellation workers start before the
listener opens. Each pair shares a database session lane over separate
nonblocking request, reply, and cancellation pipes. The reactor puts each
complete database request in the FIFO admission queue and grants the
oldest live request to either available worker. A pending request can
expire or disconnect before grant. Each job records the original TLS
slot and generation. The reactor uses a separate nine-byte worker buffer
and sends results only to the matching live peer. Each query worker owns one PostgreSQL pool slot and issues
a checked lease for each job. It publishes an optional eight-byte cancellation
token in a counted frame before executing the SQL. The reactor forwards
a held token only for the detached job and keeps the HTTP loop moving
while the cancellation worker connects. After reading the job result,
the reactor sends one counted keep or retire decision before it admits
another job on that worker's pipe.
[Request and response profile](../README.md) · [ARM64 Linux profile](linux/README.md)

Pass the HTTPS PEM certificate chain and private-key paths as arguments.
Supply a private database target on stdin with up to 1684 bytes. Its
first six LF-terminated fields are the numeric IPv4 address, decimal
port, expected database DNS name, absolute database CA PEM path,
database user, and database name. The password occupies the remaining
1 to 256 bytes. It may contain LF.

The selected PostgreSQL provider negotiates direct TLS 1.3 with
`postgresql` ALPN, verifies the explicit trust root and DNS identity,
then authenticates with SCRAM-SHA-256. Reads give zero before the first
update. A write binds an `int8` value separately from the SQL statement.
Success requires the returned value, COMMIT completion and the idle
status. A confirmed rejection returns 500. A connection lost before
the provider learns the outcome returns 503. A successful read or write
returns an idle connection in autocommit. Its worker can retain it for
the next request. Failed and uncertain operations close their session.
[Darwin PostgreSQL provider](../../../library/database/postgres/client/macos/README.md)

After retiring the request's TLS connection, the app attempts one
LF-terminated JSON outcome record on stderr. It uses a fixed message,
a numeric HTTP status and a boolean for completion of the local TLS
send. Completion means TLS accepted all queued reply bytes. A peer
closed before producing an HTTP outcome has no record. The record fits
in 128 bytes. The log sink uses the selected
standard-stream write contract and a returned short write leaves the
HTTP result intact. [Structured log format](../../../library/log/structured/README.md) · [Log sink](../../../library/log/sink/README.md)

Run the focused checkout check with the approved Rustls library, the
pinned PostgreSQL image for the host architecture, and a Python interpreter
with TLS 1.3 support. The runner selects the ARM64 or x86-64 macOS target,
package lock, and native lock from the host. The OpenSSL 3 executable
generates the test certificates. `TRUSS_DOCKER_CONTEXT` names a Docker
context other than `desktop-linux`, and the context must be able to mount
the temporary directory.
The optional last argument selects a staged compiler trial.
`TRUSS_NATIVE_BOOTSTRAP` and `TRUSS_NATIVE_SELF_HOSTED` select existing
compiler binaries. The runner checks the published native lock and verifies
both images against it. It audits the three Rustls engine calls and the
entropy, pipe, and process bindings in the self-hosted image.
[Rustls engine and staging](../../../library/network/tls-stream/engine/backend/README.md)

```sh
TRUSS_RUSTLS_NATIVE_DIR=/path/to/approved-darwin-engine \
TRUSS_TLS_TEST_PYTHON=/opt/homebrew/bin/python3 sh programs/web-database/live/check.sh \
    /opt/homebrew/opt/openssl@3 sha256:5773fe724c49c42a7a9ca70202e11e1dff21fb7235b335a73f39297d200b73a2
```

The tests use PostgreSQL 18.1, a disposable role, a 256-byte password, and
separate certificate roots for HTTPS and PostgreSQL. They cover HTML,
JSON, HEAD, fragmented multipart, input limits, the maximum signed
64-bit update, app restart, and SIGTERM with an idle TLS client. Stock
`psql` checks the committed value after restart. A deferred trigger
checks the 500 and 503 response bodies, database recovery on the next
request, and the corresponding structured stderr records. The runner checks bad
database name, root and password, exact safe stderr records, and
successful service with a read-only stderr descriptor.

After restart a second authenticated connection reads the committed
value while the first holds an incomplete POST. The client reuses the
second slot for an incomplete request and checks authenticated EOF on
both peers after SIGTERM, listener release, and one stderr record for the
completed request.

An independent PostgreSQL session holds two advisory locks needed by
deferred COMMIT triggers. A separate query observes the first blocked
COMMIT before the sibling HTTPS connection reads the last committed
value. An independent backend observer checks that consecutive healthy
requests share the same PostgreSQL session even after switching TLS
slots. Closing the blocked TLS peer removes the database waiter within
three seconds while both locks remain held. The original backend exits,
and later requests complete on another worker session. The fixture
starts a second blocked COMMIT on the other lock, sends
SIGTERM, and checks authenticated EOF and worker reaping before
releasing either lock.

Qualification uses local loopback, stable fixture files, and the exact
native bundle. The reactor observes termination signals between turns
and bounds an idle wait to five milliseconds. On SIGTERM it closes
HTTPS and spends up to one second draining active jobs so their
cancellation workers can reach PostgreSQL before they are reaped.
It retains the exact reply slice across a TLS write retry. Process
ownership assumes a single-threaded parent at fork and returning
counted pipe operations.
A peer disconnect or deadline detaches the reply and queues a cancel
request for an available token. The cancellation worker sends it on
a fresh TLS connection with the database's configured identity and
trust. PostgreSQL can complete an operation before cancellation arrives.
The original connection determines the outcome. The worker can park it
only after successful cleanup and a complete keep frame. The reactor
issues keep only for a peer still attached at the result with no
cancellation submission. A detached job or an invalid or missing return
frame retires the connection. Any cancellation still in flight can
target only the retired session. The next job granted to that worker
opens a fresh session. The application has two TLS peers and two
workers. The offline Truss dispatch cases check two queued requests
behind busy workers, FIFO grant, detached and expired tickets, and
rejection of a mismatched peer generation.
