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

typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef int i32;
typedef long long i64;

#define ADAPTER(result, name) result truss_##name

typedef struct {
    u64 first;
    u64 second;
} Pair;

int *__error(void);

// errno, as the ARM64 adapter reads it through ___error.
ADAPTER(u32, host_errno)(void) { return (u32)*__error(); }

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

void *mmap(void *address, u64 length, i32 protection, i32 flags, i32 descriptor, i64 offset);
i32 munmap(void *address, u64 length);

// RDI holds the requested extent. Return the base in RAX and the mapped
// extent in RDX, or zero in both when the request is empty, exceeds
// Int64.max, or the OS declines it.
Pair body_map(u64 extent) {
    Pair region = {0, 0};
    if (extent == 0 || extent > 0x7fffffffffffffffull) return region;
    void *base = mmap(0, extent, 3, 0x1002, -1, 0); // PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON
    if (base == (void *)-1) return region;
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
