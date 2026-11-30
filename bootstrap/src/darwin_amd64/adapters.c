// Copyright Bret Taylor

// Host adapters for x86-64 macOS.
//
// Each function projects one audited Truss host operation onto libSystem. The
// compilers call an adapter with the SysV convention: the flattened argument
// words arrive in order, and a result of up to two words returns in RAX and
// RDX. An adapter mirrors the ARM64 macOS adapter of the same operation, so a
// Truss provider observes the same results on both Apple architectures.
//
// Adapters are position independent and self-contained. They hold no static
// storage and reference no constants outside their own instructions, and the
// only relocations they produce are direct calls to loader-bound functions.
// tools/generate-darwin-amd64-adapters.py enforces these rules and writes the
// byte tables that the compilers embed.

#include <crt_externs.h>
#include <errno.h>
#include <fcntl.h>
#include <mach-o/dyld.h>
#include <mach-o/loader.h>
#include <netdb.h>
#include <netinet/in.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <stdio.h>
#include <stdint.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int16_t i16;
typedef int32_t i32;
typedef int64_t i64;

#define ADAPTER(result, name) result truss_##name
#define FAILURE32 0xffffffffu
#define FAILURE64 0xffffffffffffffffull

typedef struct {
    u64 first;
    u64 second;
} Pair;

// ---------------------------------------------------------------------------
// Files

// errno, as the ARM64 adapter reads it through ___error.
ADAPTER(u32, host_errno)(void) { return (u32)errno; }

ADAPTER(u32, set_close_on_exec)(u32 descriptor) {
    return (u32)fcntl((i32)descriptor, F_SETFD, FD_CLOEXEC);
}

// The length of a regular file, or UInt64.max for any other descriptor.
ADAPTER(u64, regular_file_length)(u32 descriptor) {
    struct stat status;
    if (fstat((i32)descriptor, &status) != 0) return FAILURE64;
    if ((status.st_mode & S_IFMT) != S_IFREG) return FAILURE64;
    if (status.st_size < 0) return FAILURE64;
    return (u64)status.st_size;
}

// The canonical path of an open descriptor. The kernel writes up to
// MAXPATHLEN bytes, so a shorter destination is rejected before the call.
ADAPTER(u32, store_descriptor_path)(u32 descriptor, u8 *output, u64 extent) {
    if (extent < 1024) return FAILURE32;
    return (u32)fcntl((i32)descriptor, F_GETPATH_NOFIRMLINK, output);
}

// ---------------------------------------------------------------------------
// Process

ADAPTER(u64, process_argc)(void) { return (u32)*_NSGetArgc(); }

// Copy one NUL-terminated argument, including its terminator. Return the
// copied length, zero for an index outside argv, or extent + 1 when the
// destination is too small.
ADAPTER(u64, process_copy_arg)(u64 index, u8 *output, u64 extent) {
    if (index >= (u64)(u32)*_NSGetArgc()) return 0;
    const u8 *argument = (const u8 *)(*_NSGetArgv())[index];
    for (u64 copied = 0;;) {
        if (copied >= extent) return extent + 1;
        u8 byte = argument[copied];
        output[copied] = byte;
        copied += 1;
        if (byte == 0) return copied;
    }
}

// Run a child to completion. `arguments` packs NUL-terminated strings that
// follow argv[0], which is the checked path. Return the exit status, 128 plus
// the terminating signal, or 256 when the child could not be run.
ADAPTER(u32, process_run)(const char *path, const char *arguments, u64 extent) {
    u64 count = 1;
    for (u64 at = 0; at < extent;) {
        if (++count == 0) return 256;
        for (;;) {
            if (at >= extent) return 256;
            if (arguments[at++] == 0) break;
        }
    }
    if (count + 4 < count || (count + 4) >> 61 != 0) return 256;
    const char **vector = __builtin_alloca((count + 1) * sizeof(char *));
    vector[0] = path;
    count = 1;
    for (u64 at = 0; at < extent;) {
        vector[count++] = arguments + at;
        while (arguments[at++] != 0) {
        }
    }
    vector[count] = 0;
    pid_t child;
    if (posix_spawn(&child, path, 0, 0, (char *const *)vector, *_NSGetEnviron()) != 0) return 256;
    for (;;) {
        i32 status = 0;
        if (waitpid(child, &status, 0) < 0) {
            if (errno == EINTR) continue;
            return 256;
        }
        u32 signal = (u32)status & 0x7f;
        if (signal == 0x7f) continue; // Stopped, not terminated.
        if (signal != 0) return 128 + signal;
        return ((u32)status >> 8) & 0xff;
    }
}

// The LC_UUID of the running executable. Return 1 after writing 16 bytes.
ADAPTER(u64, process_image_uuid)(u8 *output, u64 extent) {
    if (extent < 16) return 0;
    const struct mach_header_64 *header = (const struct mach_header_64 *)_dyld_get_image_header(0);
    if (header == 0 || header->magic != MH_MAGIC_64 || header->filetype != MH_EXECUTE) return 0;
    const u8 *command = (const u8 *)(header + 1);
    u32 remaining = header->sizeofcmds;
    for (u32 index = header->ncmds; index != 0; index -= 1) {
        if (remaining < 8) return 0;
        const struct load_command *load = (const struct load_command *)command;
        u32 size = load->cmdsize;
        if (size < 8 || size > remaining || (size & 7) != 0) return 0;
        if (load->cmd == LC_UUID) {
            if (size != 24) return 0;
            const u64 *identity = (const u64 *)(command + 8);
            if ((identity[0] | identity[1]) == 0) return 0;
            ((u64 *)output)[0] = identity[0];
            ((u64 *)output)[1] = identity[1];
            return 1;
        }
        command += size;
        remaining -= size;
    }
    return 0;
}

// Run a child with an explicit environment and wait for it. `arguments` and
// `environment` pack NUL-terminated strings. The result follows process_run.
static inline __attribute__((always_inline)) i32 unpack(const char **vector, u64 count, u64 limit,
                                                         const char *bytes, u64 extent) {
    for (u64 at = 0; at < extent;) {
        if (count >= limit) return -1;
        vector[count++] = bytes + at;
        for (;;) {
            char byte = bytes[at++];
            if (byte == 0) break;
            if (at >= extent) return -1;
        }
    }
    vector[count] = 0;
    return 0;
}

ADAPTER(u32, darwin_subprocess_replace)(const char *path, u64 path_extent, const char *arguments,
                                        u64 arguments_extent, const char *environment,
                                        u64 environment_extent) {
    const char *vector[128];
    const char *variables[128];
    if (path_extent < 2 || path_extent > 4096 || path[0] == 0 || path[path_extent - 1] != 0) {
        return 256;
    }
    if (arguments_extent > 65536 || environment_extent > 65536) return 256;
    vector[0] = path;
    if (unpack(vector, 1, 121, arguments, arguments_extent) != 0) return 256;
    if (unpack(variables, 0, 120, environment, environment_extent) != 0) return 256;
    pid_t child;
    if (posix_spawn(&child, path, 0, 0, (char *const *)vector, (char *const *)variables) != 0) {
        return 256;
    }
    for (;;) {
        i32 status = 0;
        pid_t waited = waitpid(child, &status, 0);
        if (waited != child) {
            if (waited < 0 && errno == EINTR) continue;
            return 256;
        }
        u32 signal = (u32)status & 0x7f;
        if (signal == 0x7f) continue;
        if (signal != 0) return 128 + signal;
        return ((u32)status >> 8) & 0xff;
    }
}

// Start a child whose standard input and output are the two descriptors
// packed into `descriptors`. Return its process identifier.
ADAPTER(u32, darwin_subprocess_spawn_stdio)(const char *path, u64 path_extent,
                                            const char *arguments, u64 arguments_extent,
                                            const char *environment, u64 environment_extent,
                                            u64 descriptors) {
    const char *vector[128];
    const char *variables[128];
    i32 input = (i32)(u32)descriptors;
    i32 output = (i32)(u32)(descriptors >> 32);
    if (input < 3 || output < 3 || input == output) return FAILURE32;
    if (path_extent < 2 || path_extent > 4096 || path[path_extent - 1] != 0) return FAILURE32;
    for (u64 at = 0; at < path_extent - 1; at += 1) {
        if (path[at] == 0) return FAILURE32;
    }
    if (arguments_extent > 65536 || environment_extent > 65536) return FAILURE32;
    vector[0] = path;
    if (unpack(vector, 1, 121, arguments, arguments_extent) != 0) return FAILURE32;
    if (unpack(variables, 0, 120, environment, environment_extent) != 0) return FAILURE32;
    if (fcntl(input, F_SETFL, 0) != 0) return FAILURE32;
    if (fcntl(output, F_SETFL, 0) != 0) return FAILURE32;
    posix_spawn_file_actions_t actions = 0;
    if (posix_spawn_file_actions_init(&actions) != 0) return FAILURE32;
    pid_t child = 0;
    u32 result = FAILURE32;
    if (posix_spawn_file_actions_adddup2(&actions, input, 0) == 0 &&
        posix_spawn_file_actions_adddup2(&actions, output, 1) == 0 &&
        posix_spawn(&child, path, &actions, 0, (char *const *)vector,
                    (char *const *)variables) == 0) {
        result = (u32)child;
    }
    posix_spawn_file_actions_destroy(&actions);
    return result;
}

ADAPTER(u64, process_wait)(u32 child, u32 no_hang) {
    if ((i32)child <= 0) return FAILURE32;
    i32 status = 0;
    i32 waited = waitpid((pid_t)child, &status, (i32)no_hang);
    u64 observed = waited > 0 ? (u64)(u32)status : 0;
    return (u64)(u32)waited | observed << 32;
}

ADAPTER(u32, process_terminate)(u32 child, u32 force) {
    if ((i32)child <= 0) return FAILURE32;
    return (u32)kill((pid_t)child, force == 0 ? SIGTERM : SIGKILL);
}

ADAPTER(void, process_exit)(u8 status) {
    _exit(status);
    __builtin_trap();
}

ADAPTER(u32, process_pause)(u32 milliseconds) {
    i32 timeout = (i32)milliseconds >= 0 ? (i32)milliseconds : 0x7fffffff;
    return (u32)poll(0, 0, timeout);
}

#define TERMINATION_SIGNALS 0x4002u // SIGINT and SIGTERM

ADAPTER(u32, process_block_termination)(void) {
    sigset_t signals = TERMINATION_SIGNALS;
    return (u32)sigprocmask(SIG_BLOCK, &signals, 0);
}

ADAPTER(u32, process_termination_pending)(void) {
    sigset_t signals = 0;
    i32 status = sigpending(&signals);
    return status == 0 ? (u32)signals : (u32)status;
}

// Block or unblock termination signals. Return the previous mask, or the
// negated error.
ADAPTER(u32, signal_mask)(u32 signals, u32 block) {
    sigset_t requested = signals & TERMINATION_SIGNALS;
    sigset_t previous = 0;
    i32 status = pthread_sigmask(block != 0 ? SIG_BLOCK : SIG_UNBLOCK, &requested, &previous);
    return status == 0 ? (u32)previous & TERMINATION_SIGNALS : (u32)-status;
}

// Wait for one of the requested termination signals and return its number.
ADAPTER(u32, signal_take_pending)(u32 signals) {
    sigset_t requested = signals & TERMINATION_SIGNALS;
    if (requested == 0) return 0;
    i32 signal = 0;
    i32 status = sigwait(&requested, &signal);
    return status == 0 ? (u32)signal : (u32)-status;
}

ADAPTER(u64, wall_clock_seconds)(void) { return (u64)time(0); }

// ---------------------------------------------------------------------------
// Environment

// Find `name` in the process environment. Return the address of its value,
// zero when it is absent or the name is invalid, or one when the scan limit
// is reached.
ADAPTER(u64, env_darwin_find)(const u8 *name, u64 extent) {
    char ***holder = _NSGetEnviron();
    char **variable = holder != 0 ? *holder : 0;
    if (extent == 0 || extent > 255 || variable == 0) return 0;
    for (u64 remaining = 4096; remaining != 0; remaining -= 1, variable += 1) {
        const u8 *entry = (const u8 *)*variable;
        if (entry == 0) return 0;
        u64 at = 0;
        for (;;) {
            if (at >= extent) {
                if (entry[at] == '=') return (u64)(entry + at + 1);
                break;
            }
            if (entry[at] == 0 || entry[at] != name[at]) break;
            at += 1;
        }
    }
    return 1;
}

ADAPTER(u8, env_value_byte)(const u8 *value, u64 index) {
    if ((u64)value <= 1 || index > 65535) return 0;
    return value[index];
}

// ---------------------------------------------------------------------------
// Pipes

// Both descriptors as one scalar: the read end in the low lane.
ADAPTER(u64, pipe_create)(void) {
    union {
        i32 descriptors[2];
        u64 packed;
    } ends;
    ends.packed = 0;
    return pipe(ends.descriptors) == 0 ? ends.packed : FAILURE64;
}

ADAPTER(u32, pipe_no_signal)(u32 descriptor) {
    return (u32)fcntl((i32)descriptor, F_SETNOSIGPIPE, 1);
}

// ---------------------------------------------------------------------------
// Trusted store

ADAPTER(u32, store_descriptor_stat)(u32 descriptor, u8 *output, u64 extent) {
    if (extent < sizeof(struct stat)) return FAILURE32;
    return (u32)fstat((i32)descriptor, (struct stat *)output);
}

ADAPTER(u32, store_open_at)(u32 directory, const char *path, u64 extent, u32 flags, u16 mode) {
    if (extent == 0 || path[extent - 1] != 0) return FAILURE32;
    return (u32)openat((i32)directory, path, (i32)flags, mode);
}

ADAPTER(u32, store_rename_at)(u32 directory, const char *source, u64 source_extent,
                              const char *destination, u64 destination_extent) {
    if (source_extent == 0 || destination_extent == 0) return FAILURE32;
    if (source[source_extent - 1] != 0 || destination[destination_extent - 1] != 0) {
        return FAILURE32;
    }
    return (u32)renameat((i32)directory, source, (i32)directory, destination);
}

ADAPTER(u32, store_unlink_at)(u32 directory, const char *path, u64 extent) {
    if (extent == 0 || path[extent - 1] != 0) return FAILURE32;
    return (u32)unlinkat((i32)directory, path, 0);
}

ADAPTER(u32, store_executable_path)(char *output, u64 extent) {
    if (extent < 1024) return FAILURE32;
    u32 size = 1024;
    return (u32)_NSGetExecutablePath(output, &size);
}

// ---------------------------------------------------------------------------
// Readiness

// Poll a batch of at most sixteen pollfd rows for at most 50 milliseconds.
ADAPTER(u32, darwin_poll_batch)(struct pollfd *rows, u64 extent, u32 milliseconds) {
    if (extent < 8 || extent > 128 || (extent & 7) != 0 || ((u64)rows & 3) != 0 ||
        milliseconds > 50) {
        return (u32)-22;
    }
    return (u32)poll(rows, (nfds_t)(extent >> 3), (i32)milliseconds);
}

// Poll one descriptor. Return the reported events, or the negative status.
ADAPTER(u32, socket_poll)(u32 descriptor, u16 events, u32 milliseconds) {
    struct pollfd row;
    row.fd = (i32)descriptor;
    row.events = (i16)events;
    row.revents = 0;
    i32 timeout = (i32)milliseconds >= 0 ? (i32)milliseconds : 0x7fffffff;
    i32 status = poll(&row, 1, timeout);
    return status < 0 ? (u32)status : (u32)(u16)row.revents;
}

// ---------------------------------------------------------------------------
// Sockets

ADAPTER(u32, accept)(u32 descriptor) { return (u32)accept((i32)descriptor, 0, 0); }

static inline __attribute__((always_inline)) u32 socket_name(u32 descriptor, u8 *output,
                                                             u64 extent) {
    socklen_t length = (socklen_t)extent;
    return (u32)getsockname((i32)descriptor, (struct sockaddr *)output, &length);
}
ADAPTER(u32, getsockname_ipv4)(u32 descriptor, u8 *output, u64 extent) {
    return socket_name(descriptor, output, extent);
}
ADAPTER(u32, getsockname_ipv6)(u32 descriptor, u8 *output, u64 extent) {
    return socket_name(descriptor, output, extent);
}

ADAPTER(u32, socket_pending_error)(u32 descriptor, u8 *output, u64 extent) {
    socklen_t length = (socklen_t)extent;
    u32 status = (u32)getsockopt((i32)descriptor, SOL_SOCKET, SO_ERROR, output, &length);
    return length == 4 ? status : 1;
}

ADAPTER(u64, recv)(u32 descriptor, u8 *output, u64 extent) {
    return (u64)recv((i32)descriptor, output, extent, 0);
}

ADAPTER(u64, send_no_signal)(u32 descriptor, const u8 *bytes, u64 extent) {
    return (u64)send((i32)descriptor, bytes, extent, MSG_NOSIGNAL);
}

ADAPTER(u32, socket_shutdown_write)(u32 descriptor) {
    return (u32)shutdown((i32)descriptor, SHUT_WR);
}

ADAPTER(u32, set_socket_reuse)(u32 descriptor) {
    i32 enabled = 1;
    return (u32)setsockopt((i32)descriptor, SOL_SOCKET, SO_REUSEADDR, &enabled, 4);
}

ADAPTER(u32, set_ipv6_only)(u32 descriptor) {
    i32 enabled = 1;
    return (u32)setsockopt((i32)descriptor, IPPROTO_IPV6, IPV6_V6ONLY, &enabled, 4);
}

ADAPTER(u32, set_socket_nonblocking)(u32 descriptor) {
    i32 enabled = 1;
    return (u32)ioctl((i32)descriptor, FIONBIO, &enabled);
}

// Send one datagram. An invalid payload or address returns -2.
ADAPTER(u64, darwin_udp_sendto)(u32 descriptor, const u8 *bytes, u64 extent, const u8 *address,
                                u64 address_extent) {
    if (extent > 65527 || (address_extent != 16 && address_extent != 28) ||
        address[0] != address_extent) {
        return (u64)-2;
    }
    return (u64)sendto((i32)descriptor, bytes, extent, MSG_NOSIGNAL,
                       (const struct sockaddr *)address, (socklen_t)address_extent);
}

// Receive one datagram and its source address. Bit 16 of the result reports
// truncation. An invalid request or address family returns -2.
ADAPTER(u64, darwin_udp_recvmsg)(u32 descriptor, u8 *output, u64 extent, u8 *address,
                                 u64 address_extent) {
    if (extent > 65527 || (address_extent != 16 && address_extent != 28)) return (u64)-2;
    u64 scratch = 0;
    struct iovec vector;
    vector.iov_base = extent != 0 ? (void *)output : (void *)&scratch;
    vector.iov_len = extent != 0 ? extent : 1;
    struct msghdr message;
    message.msg_name = address;
    message.msg_namelen = (socklen_t)address_extent;
    message.msg_iov = &vector;
    message.msg_iovlen = 1;
    message.msg_control = 0;
    message.msg_controllen = 0;
    message.msg_flags = 0;
    i64 received = recvmsg((i32)descriptor, &message, 0);
    if (received < 0) return (u64)received;
    if (message.msg_namelen != address_extent) return (u64)-2;
    if (extent == 0) {
        if ((u64)received > 1) return (u64)-2;
        if (received != 0) return 0x10000;
    } else if ((u64)received > extent) {
        return (u64)-2;
    }
    return (u64)received + ((message.msg_flags & MSG_TRUNC) != 0 ? 0x10000 : 0);
}

// Resolve one address of the requested family. The name is a NUL-terminated
// host name, and the output holds exactly the address bytes.
static inline __attribute__((always_inline)) u32 resolve(const char *name, u64 extent, u8 *output,
                                                         u64 output_extent, i32 family,
                                                         u32 address_bytes, u32 start,
                                                         u32 copied) {
    if (extent < 2 || extent > 254 || name[extent - 1] != 0 || output_extent != copied) {
        __builtin_trap();
    }
    struct addrinfo hints;
    u64 *clear = (u64 *)&hints;
    for (u32 word = 0; word < sizeof(hints) / 8; word += 1) clear[word] = 0;
    hints.ai_family = family;
    hints.ai_socktype = SOCK_STREAM;
    struct addrinfo *found = 0;
    i32 status = getaddrinfo(name, 0, &hints, &found);
    if (status != 0) return (u32)status;
    if (found == 0) return FAILURE32;
    u32 result = FAILURE32;
    const u8 *address = (const u8 *)found->ai_addr;
    if (found->ai_family == family && found->ai_addrlen == address_bytes && address != 0 &&
        *(const u16 *)address == 256 * (u32)family + address_bytes) {
        for (u32 at = 0; at < copied; at += 4) {
            *(u32 *)(output + at) = *(const u32 *)(address + start + at);
        }
        result = 0;
    }
    freeaddrinfo(found);
    return result;
}
ADAPTER(u32, dns_resolve_ipv4)(const char *name, u64 extent, u8 *output, u64 output_extent) {
    return resolve(name, extent, output, output_extent, AF_INET, 16, 4, 4);
}
ADAPTER(u32, dns_resolve_ipv6)(const char *name, u64 extent, u8 *output, u64 output_extent) {
    return resolve(name, extent, output, output_extent, AF_INET6, 28, 8, 20);
}

// ---------------------------------------------------------------------------
// Secure Transport

typedef const void *Reference;
typedef i32 OSStatus;
Reference CFDataCreate(Reference allocator, const u8 *bytes, i64 length);
Reference CFArrayCreate(Reference allocator, const void **values, i64 count, Reference callbacks);
Reference SecCertificateCreateWithData(Reference allocator, Reference data);
OSStatus SecKeychainOpen(const char *path, Reference *keychain);
OSStatus SecIdentityCreateWithCertificate(Reference keychain, Reference certificate,
                                          Reference *identity);
Reference SSLCreateContext(Reference allocator, i32 side, i32 type);
OSStatus SSLSetProtocolVersionMin(Reference context, i32 version);
typedef OSStatus (*SSLTransfer)(void *connection, void *data, size_t *length);
OSStatus SSLSetIOFuncs(Reference context, SSLTransfer read, SSLTransfer write);
OSStatus SSLSetConnection(Reference context, void *connection);
OSStatus SSLHandshake(Reference context);
OSStatus SSLClose(Reference context);
OSStatus SSLRead(Reference context, void *data, size_t length, size_t *processed);
OSStatus SSLWrite(Reference context, const void *data, size_t length, size_t *processed);
void *malloc(size_t size);

#define SSL_WOULD_BLOCK (-9803)
#define SSL_CLOSED_ABORT (-9806)

// The private state of one TLS socket: its descriptor and the poll interest
// that the most recent transfer left pending.
typedef struct {
    i32 descriptor;
    u32 interest;
} TlsSocket;

ADAPTER(Reference, cf_data_create)(const u8 *bytes, u64 extent) {
    if (extent >> 63 != 0) return 0;
    return CFDataCreate(0, bytes, (i64)extent);
}

ADAPTER(Reference, cf_array_create_one)(const void *value) {
    return CFArrayCreate(0, &value, 1, 0);
}

ADAPTER(Reference, sec_certificate_create)(Reference data) {
    return SecCertificateCreateWithData(0, data);
}

ADAPTER(Reference, sec_keychain_open)(const char *path, u64 extent) {
    if (extent == 0 || path[extent - 1] != 0) return 0;
    Reference keychain = 0;
    return SecKeychainOpen(path, &keychain) == 0 ? keychain : 0;
}

ADAPTER(Reference, sec_identity_find)(Reference keychain, Reference certificate) {
    Reference identity = 0;
    return SecIdentityCreateWithCertificate(keychain, certificate, &identity) == 0 ? identity : 0;
}

ADAPTER(Reference, ssl_server_context)(void) { return SSLCreateContext(0, 0, 0); }

ADAPTER(u32, ssl_minimum_tls12)(Reference context) {
    return (u32)SSLSetProtocolVersionMin(context, 8);
}

ADAPTER(void *, tls_socket_allocate)(u32 descriptor) {
    u64 *state = malloc(8);
    if (state != 0) *state = descriptor;
    return state;
}

static inline __attribute__((always_inline)) OSStatus transfer(TlsSocket *socket, void *data,
                                                               size_t *length, u32 interest) {
    size_t requested = *length;
    if (requested == 0) {
        socket->interest = 0;
        return 0;
    }
    i64 moved = interest == POLLIN ? recv(socket->descriptor, data, requested, 0)
                                   : send(socket->descriptor, data, requested, MSG_NOSIGNAL);
    if (moved < 0) {
        i32 error = errno;
        if (error == EINTR || error == EAGAIN) {
            *length = 0;
            socket->interest = interest;
            return SSL_WOULD_BLOCK;
        }
    } else if (moved != 0 && (u64)moved <= requested) {
        *length = (size_t)moved;
        if ((u64)moved == requested) {
            socket->interest = 0;
            return 0;
        }
        socket->interest = interest;
        return SSL_WOULD_BLOCK;
    }
    *length = 0;
    socket->interest = 0;
    return SSL_CLOSED_ABORT;
}
OSStatus body_ssl_read(void *connection, void *data, size_t *length) {
    return transfer(connection, data, length, POLLIN);
}
OSStatus body_ssl_write(void *connection, void *data, size_t *length) {
    return transfer(connection, data, length, POLLOUT);
}

// Install the two transfer callbacks on a private Secure Transport context.
ADAPTER(u32, ssl_attach_socket)(Reference context, void *socket) {
    OSStatus status = SSLSetIOFuncs(context, body_ssl_read, body_ssl_write);
    if (status != 0) return (u32)status;
    return (u32)SSLSetConnection(context, socket);
}

// Pack OSStatus [0,32) and poll interest [32,64).
ADAPTER(u64, ssl_handshake_step)(Reference context, TlsSocket *socket) {
    socket->interest = 0;
    u32 status = (u32)SSLHandshake(context);
    return (u64)status | (u64)socket->interest << 32;
}
ADAPTER(u64, ssl_close_step)(Reference context, TlsSocket *socket) {
    socket->interest = 0;
    u32 status = (u32)SSLClose(context);
    return (u64)status | (u64)socket->interest << 32;
}

// Pack OSStatus [0,32), byte count [32,48), and poll interest [48,64).
ADAPTER(u64, ssl_receive_step)(Reference context, TlsSocket *socket, void *data, u64 extent) {
    socket->interest = 0;
    size_t processed = 0;
    u32 status = (u32)SSLRead(context, data, extent <= 16384 ? extent : 16384, &processed);
    return (u64)status | (u64)processed << 32 | (u64)socket->interest << 48;
}
ADAPTER(u64, ssl_send_step)(Reference context, TlsSocket *socket, const void *data, u64 extent) {
    socket->interest = 0;
    size_t processed = 0;
    u32 status = (u32)SSLWrite(context, data, extent <= 16384 ? extent : 16384, &processed);
    return (u64)status | (u64)processed << 32 | (u64)socket->interest << 48;
}

// ---------------------------------------------------------------------------
// SQLite

i32 sqlite3_open_v2(const char *name, void **database, i32 flags, const char *vfs);
i32 sqlite3_open(const char *name, void **database);
i32 sqlite3_close_v2(void *database);
i32 sqlite3_prepare_v2(void *database, const char *sql, i32 bytes, void **statement,
                       const char **tail);
i32 sqlite3_finalize(void *statement);
i32 sqlite3_bind_text64(void *statement, i32 index, const char *text, u64 bytes,
                        void (*release)(void *), u8 encoding);
i32 sqlite3_bind_blob64(void *statement, i32 index, const void *bytes, u64 count,
                        void (*release)(void *));
const u8 *sqlite3_column_text(void *statement, i32 column);
const void *sqlite3_column_blob(void *statement, i32 column);
i32 sqlite3_column_bytes(void *statement, i32 column);
#define SQLITE_TRANSIENT ((void (*)(void *)) - 1)

static inline __attribute__((always_inline)) void *opened(i32 status, void *database) {
    if (status == 0) return database;
    if (database != 0) sqlite3_close_v2(database);
    return 0;
}

ADAPTER(void *, sqlite_open_memory)(void) {
    // ":memory:" as an immediate, so the adapter needs no constant section.
    u64 name[2];
    name[0] = 0x3a79726f6d656d3aull;
    name[1] = 0;
    void *database = 0;
    return opened(sqlite3_open_v2((const char *)name, &database, 6, 0), database);
}

ADAPTER(void *, sqlite_open_file)(const char *path, u64 extent) {
    if (extent < 2 || path[extent - 1] != 0) return 0;
    void *database = 0;
    return opened(sqlite3_open(path, &database), database);
}

// Prepare exactly one statement that spans the complete SQL text.
ADAPTER(void *, sqlite_prepare_one)(void *database, const char *sql, u64 extent) {
    if (extent == 0 || extent >> 31 != 0) return 0;
    void *statement = 0;
    const char *tail = 0;
    i32 status = sqlite3_prepare_v2(database, sql, (i32)extent, &statement, &tail);
    if (statement == 0) return 0;
    if (status != 0 || tail != sql + extent) {
        sqlite3_finalize(statement);
        return 0;
    }
    return statement;
}

ADAPTER(u32, sqlite_bind_text)(void *statement, u32 index, const char *bytes, u64 extent) {
    u64 empty = 0;
    if (extent == 0) bytes = (const char *)&empty;
    return (u32)sqlite3_bind_text64(statement, (i32)index, bytes, extent, SQLITE_TRANSIENT, 1);
}

ADAPTER(u32, sqlite_bind_blob)(void *statement, u32 index, const u8 *bytes, u64 extent) {
    u64 empty = 0;
    if (extent == 0) bytes = (const u8 *)&empty;
    return (u32)sqlite3_bind_blob64(statement, (i32)index, bytes, extent, SQLITE_TRANSIENT);
}

ADAPTER(u32, sqlite_column_length)(void *statement, u32 column, u32 text) {
    if (text != 0) {
        sqlite3_column_text(statement, (i32)column);
    } else {
        sqlite3_column_blob(statement, (i32)column);
    }
    return (u32)sqlite3_column_bytes(statement, (i32)column);
}

ADAPTER(u32, sqlite_column_byte)(void *statement, u32 column, u32 text, u32 index) {
    const u8 *payload = text != 0 ? sqlite3_column_text(statement, (i32)column)
                                  : (const u8 *)sqlite3_column_blob(statement, (i32)column);
    u32 length = (u32)sqlite3_column_bytes(statement, (i32)column);
    if (index >= length || payload == 0) return 256;
    return payload[index];
}

// ---------------------------------------------------------------------------
// Runtime operations
//
// The amd64 lowering calls these with its private register convention, which
// it shares with the Linux syscall thunks: the inputs arrive in the registers
// named below, and the call preserves every register except RAX, RCX, R11,
// and the named results. PRESERVING wraps a C body accordingly and aligns
// the stack for libSystem.

#define PRESERVING(name, body, restore_rdx)                                     \
    __attribute__((naked)) void truss_runtime_##name(void) {                    \
        __asm__("push %rbp\n"                                                   \
                "mov %rsp, %rbp\n"                                              \
                "push %rdi\n"                                                   \
                "push %rsi\n"                                                   \
                "push %rdx\n"                                                   \
                "push %r8\n"                                                    \
                "push %r9\n"                                                    \
                "push %r10\n"                                                   \
                "and $-16, %rsp\n"                                              \
                "call _" #body "\n"                                             \
                "lea -48(%rbp), %rsp\n"                                         \
                "pop %r10\n"                                                    \
                "pop %r9\n"                                                     \
                "pop %r8\n"                                                     \
                restore_rdx                                                     \
                "pop %rsi\n"                                                    \
                "pop %rdi\n"                                                    \
                "pop %rbp\n"                                                    \
                "ret\n");                                                       \
    }
#define KEEP_RDX "pop %rdx\n"
#define RESULT_RDX "add $8, %rsp\n"

// RDI holds the requested extent. Return the base in RAX and the mapped
// extent in RDX, or zero in both when the request is empty, exceeds
// Int64.max, or the OS declines it.
Pair body_map(u64 extent) {
    Pair region = {0, 0};
    if (extent == 0 || extent > 0x7fffffffffffffffull) return region;
    void *base = mmap(0, extent, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (base == MAP_FAILED) return region;
    region.first = (u64)base;
    region.second = extent;
    return region;
}
PRESERVING(map, body_map, RESULT_RDX)

// RDI holds the base and RSI the owned extent. Releasing a live mapping must
// succeed; an empty owner has no mapping.
u64 body_unmap(void *base, u64 extent) {
    if (extent != 0 && munmap(base, extent) != 0) __builtin_trap();
    return 0;
}
PRESERVING(unmap, body_unmap, KEEP_RDX)
