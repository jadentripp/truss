# Standard library and toolchain limits

Browse the [standard-library index](../../library/README.md) for package source and documentation. Declare the package versions you use in `package.truss`. The installed toolchain resolves its bundled releases offline.

## Find a capability

| Group | Use it for |
| --- | --- |
| [Collections](../../library/collections/) | Vectors, bounded deques and min-heaps, maps, in-place sorting, and bounded word collections. |
| [Memory](../../library/memory/) | Owned byte regions and buffers, arenas, and bounded byte operations. |
| [Encoding](../../library/encoding/) | Byte order, UTF-8, typed JSON fields, counted JSON and CSV streams, Base64, hexadecimal bytes, variable-length integers, exact decimals, and journal record framing. |
| [Hashing](../../library/hash/) | Streaming Adler-32, CRC-32, and CRC-32C checksums. |
| [Archives](../../library/archive/) | Counted ustar and local PAX member headers, classic ZIP and ZIP64 member decoding, deterministic multi-entry ZIP writing, and rooted extraction. |
| [Compression](../../library/compress/) | Raw DEFLATE, gzip, and zlib decoding and writing, with counted incremental readers and fixed-Huffman writers. |
| [MIME](../../library/mime/) | Media-type parsing and bounded streaming multipart framing. |
| [I/O](../../library/io/) | Native byte paths, validated relative path components, files and rooted directories, reusable byte windows, and counted transfers through native file and pipe streams. |
| [Network](../../library/network/) | IPv4 and IPv6 addresses, DNS resolution and message framing, TCP, UDP, Unix pathname streams and readiness, TLS streams and readiness, URL references, HTTP/1.x dispatch and counted request bodies, shared HTTP routing, conditional static-file responses, and HTTP/2 framing, flow control, response streaming, and HPACK. |
| [System](../../library/system/) | Clocks, deadlines, cancellation, shutdown signals, counted environment lookup, explicit subprocess environments, deadline-aware child pipe readiness, process workers, and nonblocking pipes. |
| [Database](../../library/database/) | Shared `Sql` over file-backed SQLite and TLS-protected PostgreSQL with SCRAM on ARM64 Darwin and Linux. Scripted sessions, checked pooling and FIFO admission, and PostgreSQL query cancellation. |
| [Cryptography](../../library/crypto/) | Streaming SHA-256, HMAC-SHA-256, PBKDF2-SHA-256, and system randomness on ARM64 Darwin and Linux. |
| [Logging](../../library/log/structured/) | Bounded text or JSON records with levels, typed fields, optional Unix timestamps, and counted delivery to [standard streams](../../library/log/sink/). |
| [Text](../../library/text/) | Owned validated UTF-8, scalar iteration, boundary-checked copies, counted formatting, Unicode properties, default uppercasing, lowercasing and case folding, NFC and NFD normalization, and regular expressions. |
| [Testing](../../library/testing/) | Scripted HTTP/1.x handler exchanges. |

Look for a capability's public contract to see what the caller can rely on. The provider’s source and documentation describe its checked evidence, tests, and host assumptions.

## Provider availability

For a provider with target variants, read its release manifest to see which targets select an implementation. The same contract can have different providers and host premises on each target. [Provider selection](07-packages-and-providers.md#select-a-provider-across-targets)

| Capability or example | Scope |
| --- | --- |
| `spawn`, `parallel_each`, channels, mutexes | ARM64 and x86-64 macOS and static ARM64 and amd64 Linux executables. [Concurrency](16-concurrency.md) |
| `http-client` and Keychain TLS | The example binds the macOS TLS client and system DNS providers. For the Linux HTTPS and PostgreSQL path, use the live web database example and its managed Rustls bundle. [HTTP client manifest](../../programs/http-client/package.truss) · [Linux HTTPS example](17-http-service.md#run-the-live-https-application) |
| Native streams, rooted ZIP extraction, configured DNS | The system providers select the same Linux implementation on ARM64 and amd64. [Native stream variants](../../library/io/stream/native/system/package.truss) · [Rooted ZIP variants](../../library/archive/zip/extract/system/package.truss) · [Configured DNS variants](../../library/network/dns/configured/client/system/package.truss) |
| Owned SQLite and PostgreSQL pools | Both Linux architectures select the Linux pool providers. Use the matching native bundle for the database backend. [SQLite pool variants](../../library/database/sql/pool/owned/sqlite/package.truss) · [PostgreSQL pool variants](../../library/database/sql/pool/owned/postgres/package.truss) |
| SQLite and managed Rustls | Use the approved native bundle and lock for the target and the selected profile. [Native build commands](reference-toolchain.md#build-with-pinned-native-libraries) |

## Foreign dependencies

Collections, codecs, compression, archive formats, text processing, URL parsing, and HTTP framing run in Truss. File access, storage allocation, and network I/O use the corresponding host providers.

| Capability | Where the work runs | Evidence and host premises |
| --- | --- | --- |
| TLS streams, reactors, and the macOS TLS client | Truss owns TCP, readiness, deadline policy, and counted transfers. An isolated Rustls adapter with `ring` handles the TLS protocol, certificate validation, and cryptography through three foreign calls. Explicit PEM roots are supported. The macOS HTTP client can also use Security.framework for host trust. | The checked Truss providers validate the operation and transfer bounds. The managed linker binds the exact approved adapter and loader dependencies. TLS protocol and cryptographic behavior remain engine premises. [Engine boundary](../../library/network/tls-stream/engine/backend/README.md) · [TLS client](../../library/network/tls/README.md) |
| Darwin Keychain TLS server | Secure Transport handles TLS 1.2. Security and CoreFoundation provide certificate and identity handling. The private key stays in the Keychain. | Truss checks the socket and context ownership, readiness, and transfer bounds. The Security framework supplies the approved private-key operation and handshake behavior. [Keychain server](../../library/network/tls-server/README.md) |
| SQLite | The database engine is the macOS system SQLite library or the approved Linux SQLite bundle. Truss wraps the selected connection, statement, binding, and column operations. | Source checks cover Truss ownership and callers' use of the contract. SQLite supplies SQL execution, transactions, and persistence. [SQLite source](../../library/database/sqlite/system/) · [Native bundle approval](../compiler/native-code.md#native-bundle-approval) |
| PostgreSQL | Truss implements message framing, query and parameter handling, cancellation, and SCRAM. The underlying TLS connection uses the Rustls engine. | Truss checks the client against its protocol and transport contracts. The server supplies database behavior, and the TLS engine supplies peer authentication. [Wire protocol](../../library/database/postgres/wire/README.md) · [SCRAM](../../library/database/postgres/scram/README.md) |
| Name resolution | The macOS system provider calls `getaddrinfo` and `freeaddrinfo`. The DNS wire parser and the configured UDP and TCP resolver run in Truss. | The system provider checks names and copies bounded results under the host resolver premises. The configured resolver uses caller-supplied endpoints, deadlines, and the selected network transport. [DNS providers](../../library/network/dns/README.md) |
| OS capabilities | Files, memory mapping, sockets, clocks, pipes, processes, and signals use target host interfaces. The randomness provider uses kernel entropy. SHA-256, HMAC-SHA-256, and PBKDF2-SHA-256 run in Truss. | The linked checks cover the supported adapters and report the OS assumptions. [Host effects](08-effects-and-host-interfaces.md) · [Crypto sources](../../library/crypto/) |

The TLS engine contract is the replacement boundary for a future Truss TLS implementation. The transport, configuration codec, and callers bind that contract independently of the Rustls adapter. The configured DNS resolver already offers a Truss path when callers can select their resolver endpoints. A replacement for the Keychain server would still need a host interface for non-exportable private keys. [TLS engine contract](../../library/network/tls-stream/engine/backend/tls_backend.truss) · [Resolver policy](../../library/network/dns/resolver/README.md)

## Supported behavior and limits

- **Target.** Bind providers by their public package IDs. The output target selects any [provider variants](07-packages-and-providers.md#select-a-provider-across-targets). The installed toolchain defaults to the installation target for ordinary builds. Use `--target <triple>` to cross-build against a matching package lock.
- **Function layout.** An ordinary Truss function accepts up to eight parameters. On ARM64, the first eight argument words travel in registers and any further words travel on the stack. Results of up to eight words return in registers. For results of nine through fifteen words the caller supplies storage. Use slices or owned storage for large collections. [Calling conventions by target](../compiler/native-code.md)
- **Generics and collections.** The compiler checks each linked specialization at its explicit type arguments. The generic `Map` uses built-in key equality, and `Sort` offers operations for integer or byte keys. `OwningMap` offers a table owner for 64-bit keys and values, with a choice of linear or hash provider. Both providers check that a hit returns the associated value and a miss proves the key absent. [Generic contracts](11-generics-storage-collections.md#parameterize-a-record-and-a-function) · [Sort](../../library/collections/sort/README.md) · [Owning map](../../library/collections/owning-map/table.md)
- **Proofs.** A source contract can express arithmetic bounds, quantified claims over initialized sequences, and user-defined model predicates and lemmas. A linked check identifies the executable code it covers and the premises for that result. [Source proofs](10-proving-a-contract.md) · [Reading an evidence report](13-reusing-proofs.md)
- **Tasks.** `spawn` starts named terminating workers with transferable arguments and restricted effects. Use explicit cancellation checks and join the worker. The channel API provides one sender, one receiver, and bounded nonblocking operations. The web database service handles HTTPS through a reactor and uses separate processes for database work. [Concurrency](16-concurrency.md) · [Web database](../../programs/web-database/live/README.md)

---

[Contents](README.md)
