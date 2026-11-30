// Copyright Bret Taylor

// Source for the x86-64 macOS host adapters emitted by both compilers.
//
// Each entry projects one audited Truss host operation onto libSystem. An
// entry is position independent and self-contained: it holds no static
// storage, and its only relocations are direct branches to loader-bound
// functions.
//
// A host adapter uses the AMD64 System V convention. It receives the
// operation's flattened Truss argument words in order: a scalar is one word
// and a slice is its address followed by its extent. A result of up to two
// words returns in RAX and RDX, and the caller normalizes a narrow result to
// its width. The adapter performs the argument checks that the ARM64 macOS
// lowering emits inline, so a provider observes the same results and the same
// traps on both Apple architectures.
//
// A runtime adapter honors the contract of the static Linux thunk of the same
// name, including the registers that thunk preserves.
.intel_syntax noprefix
.text

.set FAILURE32, 0xffffffff
.set TERMINATION_SIGNALS, 0x4002        // SIGINT and SIGTERM
.set MSG_NOSIGNAL, 0x80000
.set MAP_PRIVATE_ANON, 0x1002
.set STAT_BYTES, 144                    // struct stat with 64-bit inodes
.set STAT_MODE, 4
.set STAT_SIZE, 96

.macro entry name
    .globl _adapter_\name
_adapter_\name:
.endm

// Branch to `fail` unless the slice is nonempty and ends in NUL.
.macro terminated bytes, extent, fail
    test \extent, \extent
    jz \fail
    cmp byte ptr [\bytes + \extent - 1], 0
    jne \fail
.endm

// ---------------------------------------------------------------------------
// Files

entry read
    jmp _read

entry write
    jmp _write

entry close
    jmp _close

// RDI path, RSI extent, EDX flags, ECX mode. The mode is variadic.
entry open
    terminated rdi, rsi, 9f
    mov esi, edx
    mov edx, ecx
    xor eax, eax
    jmp _open
9:  ud2

entry open_checked
    terminated rdi, rsi, 9f
    mov esi, edx
    mov edx, ecx
    xor eax, eax
    jmp _open
9:  mov eax, FAILURE32
    ret

entry mkstemp
    terminated rdi, rsi, 9f
    jmp _mkstemp
9:  ud2

entry mkstemp_checked
    terminated rdi, rsi, 9f
    jmp _mkstemp
9:  mov eax, FAILURE32
    ret

// RDI source, RSI extent, RDX destination, RCX extent.
entry rename
    terminated rdi, rsi, 9f
    terminated rdx, rcx, 9f
    mov rsi, rdx
    jmp _rename
9:  ud2

entry rename_checked
    terminated rdi, rsi, 9f
    terminated rdx, rcx, 9f
    mov rsi, rdx
    jmp _rename
9:  mov eax, FAILURE32
    ret

entry unlink
    terminated rdi, rsi, 9f
    jmp _unlink
9:  ud2

entry unlink_checked
    terminated rdi, rsi, 9f
    jmp _unlink
9:  mov eax, FAILURE32
    ret

// RDI path, RSI extent, EDX mode.
entry mkdir
    terminated rdi, rsi, 9f
    mov esi, edx
    jmp _mkdir
9:  ud2

entry mkdir_checked
    terminated rdi, rsi, 9f
    mov esi, edx
    jmp _mkdir
9:  mov eax, FAILURE32
    ret

entry fchmod
    jmp _fchmod

entry file_read_at
    jmp _pread

entry file_write_at
    jmp _pwrite

entry file_sync
    jmp _fsync

entry file_resize
    jmp _ftruncate

// EDI descriptor, RSI attribute list, RDX its word count, RCX output,
// R8 extent, R9 options. The list is one six-word struct attrlist.
entry getattrlistbulk
    cmp rdx, 6
    jne 9f
    mov rdx, rcx
    mov rcx, r8
    mov r8, r9
    jmp _getattrlistbulk
9:  ud2

entry getentropy
    jmp _getentropy

entry monotonic_clock
    jmp _clock_gettime_nsec_np

entry host_errno
    sub rsp, 8
    call ___error
    mov eax, dword ptr [rax]
    add rsp, 8
    ret

entry set_close_on_exec
    mov esi, 2                          // F_SETFD
    mov edx, 1                          // FD_CLOEXEC
    xor eax, eax
    jmp _fcntl

// The length of a regular file, or UInt64.max for any other descriptor.
entry regular_file_length
    sub rsp, STAT_BYTES + 8
    mov rsi, rsp
    call "_fstat$INODE64"
    test eax, eax
    jnz 9f
    movzx eax, word ptr [rsp + STAT_MODE]
    and eax, 0xf000                     // S_IFMT
    cmp eax, 0x8000                     // S_IFREG
    jne 9f
    mov rax, qword ptr [rsp + STAT_SIZE]
    test rax, rax
    jns 8f
9:  mov rax, -1
8:  add rsp, STAT_BYTES + 8
    ret

// EDI descriptor, RSI output, RDX extent. The kernel writes up to MAXPATHLEN
// bytes, so a shorter destination is rejected before the call.
entry store_descriptor_path
    cmp rdx, 1024
    jb 9f
    mov rdx, rsi
    mov esi, 102                        // F_GETPATH_NOFIRMLINK
    xor eax, eax
    jmp _fcntl
9:  mov eax, FAILURE32
    ret

entry store_descriptor_stat
    cmp rdx, STAT_BYTES
    jb 9f
    jmp "_fstat$INODE64"
9:  mov eax, FAILURE32
    ret

// EDI directory, RSI path, RDX extent, ECX flags, R8W mode.
entry store_open_at
    terminated rsi, rdx, 9f
    mov edx, ecx
    movzx ecx, r8w
    xor eax, eax
    jmp _openat
9:  mov eax, FAILURE32
    ret

// EDI directory, RSI source, RDX extent, RCX destination, R8 extent.
entry store_rename_at
    terminated rsi, rdx, 9f
    terminated rcx, r8, 9f
    mov edx, edi
    jmp _renameat
9:  mov eax, FAILURE32
    ret

entry store_unlink_at
    terminated rsi, rdx, 9f
    xor edx, edx
    jmp _unlinkat
9:  mov eax, FAILURE32
    ret

entry store_effective_user
    jmp _geteuid

// RDI output, RSI extent.
entry store_executable_path
    cmp rsi, 1024
    jb 9f
    sub rsp, 24
    mov dword ptr [rsp], 1024
    mov rsi, rsp
    call __NSGetExecutablePath
    add rsp, 24
    ret
9:  mov eax, FAILURE32
    ret

// ---------------------------------------------------------------------------
// Standard streams
//
// The byte built-ins use buffered standard I/O for input and output and an
// unbuffered write for errors, as the ARM64 macOS lowering does.

entry byte_read
    sub rsp, 8
    call _getchar
    mov ecx, 256                        // End of input.
    test eax, eax
    cmovs eax, ecx
    add rsp, 8
    ret

entry byte_write
    cmp rdi, 255
    ja 9f
    sub rsp, 8
    call _putchar
    test eax, eax
    js 9f
    add rsp, 8
    ret
9:  ud2

entry byte_write_error
    cmp rdi, 255
    ja 9f
    sub rsp, 24
    mov byte ptr [rsp], dil
    mov edi, 2
    mov rsi, rsp
    mov edx, 1
    call _write
    cmp rax, 1
    jne 9f
    add rsp, 24
    ret
9:  ud2

// ---------------------------------------------------------------------------
// Process

entry process_argc
    sub rsp, 8
    call __NSGetArgc
    mov eax, dword ptr [rax]
    add rsp, 8
    ret

// RDI index, RSI output, RDX extent. Copy one NUL-terminated argument with
// its terminator. Return the copied length, zero for an index outside argv,
// or extent + 1 when the destination is too small.
entry process_copy_arg
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    call __NSGetArgc
    mov eax, dword ptr [rax]
    cmp rbx, rax
    jae 3f
    call __NSGetArgv
    mov rax, qword ptr [rax]
    mov rcx, qword ptr [rax + rbx * 8]
    xor eax, eax
1:  cmp rax, r13
    jae 2f
    movzx edx, byte ptr [rcx + rax]
    mov byte ptr [r12 + rax], dl
    inc rax
    test dl, dl
    jnz 1b
    jmp 4f
2:  lea rax, [r13 + 1]
    jmp 4f
3:  xor eax, eax
4:  pop r13
    pop r12
    pop rbx
    ret

// Decode a wait status in EAX. Branch to `again` for a stopped child. Leave
// the exit status, or 128 plus the terminating signal, in EAX.
.macro exit_status again
    mov ecx, eax
    and ecx, 0x7f
    cmp ecx, 0x7f
    je \again
    test ecx, ecx
    jnz 1f
    shr eax, 8
    and eax, 0xff
    jmp 2f
1:  lea eax, [rcx + 128]
2:
.endm

// Run a child to completion. RDI holds the checked path, RSI the packed
// NUL-terminated arguments that follow argv[0], and RDX their extent. Return
// the exit status, 128 plus the terminating signal, or 256 when the child
// could not be run. The argv vector and the status words stay in this frame.
.macro run_process
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov ecx, 1                          // argv entries so far
    xor eax, eax
    test r13, r13
    jz 13f
11: inc rcx
    jz 16f
12: cmp rax, r13
    jae 16f
    cmp byte ptr [r12 + rax], 0
    lea rax, [rax + 1]
    jne 12b
    cmp rax, r13
    jb 11b
13: lea rax, [rcx + 1]                  // The terminating null pointer.
    shl rax, 3
    add rax, 15
    and rax, -16
14: cmp rax, 4096                       // Touch each page of the vector.
    jb 15f
    sub rsp, 4096
    mov qword ptr [rsp], 0
    sub rax, 4096
    jmp 14b
15: sub rsp, rax
    mov r14, rsp
    mov qword ptr [r14], rbx
    mov ecx, 1
    xor eax, eax
    test r13, r13
    jz 23f
21: lea rdx, [r12 + rax]
    mov qword ptr [r14 + rcx * 8], rdx
    inc rcx
22: cmp byte ptr [r12 + rax], 0
    lea rax, [rax + 1]
    jne 22b
    cmp rax, r13
    jb 21b
23: mov qword ptr [r14 + rcx * 8], 0
    sub rsp, 16                         // The child and its status.
    call __NSGetEnviron
    mov r9, qword ptr [rax]
    mov rdi, rsp
    mov rsi, rbx
    xor edx, edx
    xor ecx, ecx
    mov r8, r14
    call _posix_spawn
    test eax, eax
    jnz 16f
31: mov edi, dword ptr [rsp]
    lea rsi, [rsp + 4]
    xor edx, edx
    call _waitpid
    test eax, eax
    jns 32f
    call ___error
    cmp dword ptr [rax], 4              // EINTR
    je 31b
16: mov eax, 256
    jmp 33f
32: mov eax, dword ptr [rsp + 4]
    exit_status 31b
33: lea rsp, [rbp - 32]
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret
.endm

// RDI path, RSI extent, RDX arguments, RCX extent.
entry process_run
    terminated rdi, rsi, 9f
    mov rsi, rdx
    mov rdx, rcx
    run_process
9:  ud2

entry process_run_checked
    terminated rdi, rsi, 9f
    mov rsi, rdx
    mov rdx, rcx
    run_process
9:  mov eax, 256
    ret

entry process_fork
    jmp _fork

entry process_identity
    jmp _getpid

entry process_parent
    jmp _getppid

// RDI output, RSI extent. Write the LC_UUID of the running executable and
// return 1, or return 0.
entry process_image_uuid
    cmp rsi, 16
    jb 9f
    push rbx
    mov rbx, rdi
    xor edi, edi
    call __dyld_get_image_header
    test rax, rax
    jz 8f
    cmp dword ptr [rax], 0xfeedfacf     // MH_MAGIC_64
    jne 8f
    cmp dword ptr [rax + 12], 2         // MH_EXECUTE
    jne 8f
    mov ecx, dword ptr [rax + 16]       // ncmds
    mov edx, dword ptr [rax + 20]       // sizeofcmds
    add rax, 32
1:  test ecx, ecx
    jz 8f
    cmp edx, 8
    jb 8f
    mov esi, dword ptr [rax]
    mov edi, dword ptr [rax + 4]
    cmp edi, 8
    jb 8f
    cmp edi, edx
    ja 8f
    test edi, 7
    jnz 8f
    cmp esi, 27                         // LC_UUID
    je 2f
    add rax, rdi
    sub edx, edi
    dec ecx
    jmp 1b
2:  cmp edi, 24
    jne 8f
    mov rsi, qword ptr [rax + 8]
    mov rdi, qword ptr [rax + 16]
    mov rcx, rsi
    or rcx, rdi
    jz 8f
    mov qword ptr [rbx], rsi
    mov qword ptr [rbx + 8], rdi
    mov eax, 1
    pop rbx
    ret
8:  xor eax, eax
    pop rbx
    ret
9:  xor eax, eax
    ret

// Split packed NUL-terminated strings into a pointer vector at RSP + `base`.
// `bytes` and `extent` name the packed span. The vector starts at `first` and
// holds fewer than `limit` entries before its terminating null pointer.
.macro unpack base, first, limit, bytes, extent, fail
    mov r10d, \first
    xor eax, eax
    test \extent, \extent
    jz 43f
41: cmp r10, \limit
    jae \fail
    lea r11, [\bytes + rax]
    mov qword ptr [rsp + r10 * 8 + \base], r11
    inc r10
42: movzx r11d, byte ptr [\bytes + rax]
    inc rax
    test r11b, r11b
    jz 44f
    cmp rax, \extent
    jb 42b
    jmp \fail
44: cmp rax, \extent
    jb 41b
43: mov qword ptr [rsp + r10 * 8 + \base], 0
.endm

.set SPAWN_VECTOR, 32                   // argv, 128 pointers
.set SPAWN_VARIABLES, 1056              // envp, 128 pointers

// Run a child with an explicit environment and wait for it. RDI path,
// RSI extent, RDX arguments, RCX extent, R8 environment, R9 extent. The
// result follows process_run.
entry darwin_subprocess_replace
    cmp rsi, 2
    jb 9f
    cmp rsi, 4096
    ja 9f
    cmp byte ptr [rdi], 0
    je 9f
    cmp byte ptr [rdi + rsi - 1], 0
    jne 9f
    cmp rcx, 65536
    ja 9f
    cmp r9, 65536
    ja 9f
    push rbx
    sub rsp, 2080
    mov rbx, rdi
    mov qword ptr [rsp + SPAWN_VECTOR], rdi
    unpack SPAWN_VECTOR, 1, 121, rdx, rcx, 6f
    unpack SPAWN_VARIABLES, 0, 120, r8, r9, 6f
    mov rdi, rsp
    mov rsi, rbx
    xor edx, edx
    xor ecx, ecx
    lea r8, [rsp + SPAWN_VECTOR]
    lea r9, [rsp + SPAWN_VARIABLES]
    call _posix_spawn
    test eax, eax
    jnz 6f
5:  mov edi, dword ptr [rsp]
    lea rsi, [rsp + 4]
    xor edx, edx
    call _waitpid
    cmp eax, dword ptr [rsp]
    je 7f
    test eax, eax
    jns 6f
    call ___error
    cmp dword ptr [rax], 4              // EINTR
    je 5b
6:  mov eax, 256
    jmp 8f
7:  mov eax, dword ptr [rsp + 4]
    exit_status 5b
8:  add rsp, 2080
    pop rbx
    ret
9:  mov eax, 256
    ret

// Start a child whose standard input and output are the two descriptors
// packed into the seventh word, and return its process identifier. The first
// six words follow darwin_subprocess_replace.
entry darwin_subprocess_spawn_stdio
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    sub rsp, 2088
    mov rax, qword ptr [rbp + 16]
    mov r12d, eax                       // standard input
    shr rax, 32
    mov r13d, eax                       // standard output
    cmp r12d, 3
    jl 9f
    cmp r13d, 3
    jl 9f
    cmp r12d, r13d
    je 9f
    cmp rsi, 2
    jb 9f
    cmp rsi, 4096
    ja 9f
    cmp byte ptr [rdi + rsi - 1], 0
    jne 9f
    lea r11, [rsi - 1]
    xor eax, eax
1:  cmp byte ptr [rdi + rax], 0         // The path has no interior NUL.
    je 9f
    inc rax
    cmp rax, r11
    jb 1b
    cmp rcx, 65536
    ja 9f
    cmp r9, 65536
    ja 9f
    mov rbx, rdi
    mov qword ptr [rsp + SPAWN_VECTOR], rdi
    unpack SPAWN_VECTOR, 1, 121, rdx, rcx, 9f
    unpack SPAWN_VARIABLES, 0, 120, r8, r9, 9f
    mov edi, r12d
    mov esi, 4                          // F_SETFL: clear the status flags.
    xor edx, edx
    xor eax, eax
    call _fcntl
    test eax, eax
    jnz 9f
    mov edi, r13d
    mov esi, 4
    xor edx, edx
    xor eax, eax
    call _fcntl
    test eax, eax
    jnz 9f
    mov qword ptr [rsp], 0              // The file actions.
    mov rdi, rsp
    call _posix_spawn_file_actions_init
    test eax, eax
    jnz 9f
    mov rdi, rsp
    mov esi, r12d
    xor edx, edx
    call _posix_spawn_file_actions_adddup2
    test eax, eax
    jnz 8f
    mov rdi, rsp
    mov esi, r13d
    mov edx, 1
    call _posix_spawn_file_actions_adddup2
    test eax, eax
    jnz 8f
    lea rdi, [rsp + 8]
    mov rsi, rbx
    mov rdx, rsp
    xor ecx, ecx
    lea r8, [rsp + SPAWN_VECTOR]
    lea r9, [rsp + SPAWN_VARIABLES]
    call _posix_spawn
    test eax, eax
    jnz 8f
    mov rdi, rsp
    call _posix_spawn_file_actions_destroy
    mov eax, dword ptr [rsp + 8]
    jmp 7f
8:  mov rdi, rsp
    call _posix_spawn_file_actions_destroy
9:  mov eax, FAILURE32
7:  lea rsp, [rbp - 24]
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

// EDI child, ESI no-hang flag. Pack the waited identifier in the low word
// and the status, when a child was reaped, in the high word.
entry process_wait
    test edi, edi
    jle 9f
    sub rsp, 24
    mov dword ptr [rsp], 0
    mov edx, esi
    mov rsi, rsp
    call _waitpid
    mov ecx, dword ptr [rsp]
    xor edx, edx
    test eax, eax
    cmovle ecx, edx
    mov eax, eax
    shl rcx, 32
    or rax, rcx
    add rsp, 24
    ret
9:  mov eax, FAILURE32
    ret

// EDI child, ESI force flag.
entry process_terminate
    test edi, edi
    jle 9f
    mov eax, 15                         // SIGTERM
    mov ecx, 9                          // SIGKILL
    test esi, esi
    cmovnz eax, ecx
    mov esi, eax
    jmp _kill
9:  mov eax, FAILURE32
    ret

entry process_exit
    movzx edi, dil
    sub rsp, 8
    call __exit
    ud2

// EDI milliseconds. A negative count waits without bound.
entry process_pause
    mov edx, edi
    mov eax, 0x7fffffff
    test edx, edx
    cmovs edx, eax
    xor edi, edi
    xor esi, esi
    jmp _poll

entry process_block_termination
    sub rsp, 24
    mov dword ptr [rsp], TERMINATION_SIGNALS
    mov edi, 1                          // SIG_BLOCK
    mov rsi, rsp
    xor edx, edx
    call _sigprocmask
    add rsp, 24
    ret

entry process_termination_pending
    sub rsp, 24
    mov dword ptr [rsp], 0
    mov rdi, rsp
    call _sigpending
    test eax, eax
    jnz 1f
    mov eax, dword ptr [rsp]
1:  add rsp, 24
    ret

// EDI signals, ESI block flag. Return the previous mask or the negated error.
entry signal_mask
    sub rsp, 24
    and edi, TERMINATION_SIGNALS
    mov dword ptr [rsp], edi
    mov dword ptr [rsp + 8], 0
    mov edi, 2                          // SIG_UNBLOCK
    mov eax, 1                          // SIG_BLOCK
    test esi, esi
    cmovnz edi, eax
    mov rsi, rsp
    lea rdx, [rsp + 8]
    call _pthread_sigmask
    test eax, eax
    jnz 1f
    mov eax, dword ptr [rsp + 8]
    and eax, TERMINATION_SIGNALS
    jmp 2f
1:  neg eax
2:  add rsp, 24
    ret

// EDI signals. Wait for one of them and return its number or the negated error.
entry signal_take_pending
    and edi, TERMINATION_SIGNALS
    jz 9f
    sub rsp, 24
    mov dword ptr [rsp], edi
    mov dword ptr [rsp + 8], 0
    mov rdi, rsp
    lea rsi, [rsp + 8]
    call _sigwait
    test eax, eax
    jnz 1f
    mov eax, dword ptr [rsp + 8]
    jmp 2f
1:  neg eax
2:  add rsp, 24
    ret
9:  xor eax, eax
    ret

entry wall_clock_seconds
    xor edi, edi
    jmp _time

// ---------------------------------------------------------------------------
// Environment

// RDI name, RSI extent. Return the address of the value, zero when the name
// is absent or invalid, or one when the scan limit is reached.
entry env_darwin_find
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    call __NSGetEnviron
    xor edx, edx
    test rax, rax
    jz 1f
    mov rdx, qword ptr [rax]
1:  xor eax, eax
    test r12, r12
    jz 9f
    cmp r12, 255
    ja 9f
    test rdx, rdx
    jz 9f
    mov ecx, 4096
2:  mov r8, qword ptr [rdx]
    test r8, r8
    jz 8f
    xor r9d, r9d
3:  cmp r9, r12
    jae 4f
    movzx r10d, byte ptr [r8 + r9]
    test r10b, r10b
    jz 5f
    cmp r10b, byte ptr [rbx + r9]
    jne 5f
    inc r9
    jmp 3b
4:  cmp byte ptr [r8 + r9], 61          // '='
    jne 5f
    lea rax, [r8 + r9 + 1]
    jmp 9f
5:  add rdx, 8
    dec ecx
    jnz 2b
    mov eax, 1
    jmp 9f
8:  xor eax, eax
9:  add rsp, 8
    pop r12
    pop rbx
    ret

// RDI value address, RSI index.
entry env_value_byte
    xor eax, eax
    cmp rdi, 1
    jbe 1f
    cmp rsi, 65535
    ja 1f
    movzx eax, byte ptr [rdi + rsi]
1:  ret

// ---------------------------------------------------------------------------
// Pipes

// Both descriptors as one scalar, with the read end in the low lane.
entry pipe_create
    sub rsp, 24
    mov qword ptr [rsp], 0
    mov rdi, rsp
    call _pipe
    test eax, eax
    mov rax, qword ptr [rsp]
    jz 1f
    mov rax, -1
1:  add rsp, 24
    ret

entry pipe_no_signal
    mov esi, 73                         // F_SETNOSIGPIPE
    mov edx, 1
    xor eax, eax
    jmp _fcntl

// ---------------------------------------------------------------------------
// Readiness

// RDI pollfd rows, RSI extent, EDX milliseconds. Poll at most sixteen rows
// for at most 50 milliseconds.
entry darwin_poll_batch
    cmp rsi, 8
    jb 9f
    cmp rsi, 128
    ja 9f
    test rsi, 7
    jnz 9f
    test rdi, 3
    jnz 9f
    cmp edx, 50
    ja 9f
    shr rsi, 3
    jmp _poll
9:  mov eax, -22
    ret

// EDI descriptor, SI events, EDX milliseconds. Return the reported events or
// the negative status.
entry socket_poll
    sub rsp, 24
    mov dword ptr [rsp], edi
    mov word ptr [rsp + 4], si
    mov word ptr [rsp + 6], 0
    mov eax, 0x7fffffff
    test edx, edx
    cmovs edx, eax
    mov rdi, rsp
    mov esi, 1
    call _poll
    test eax, eax
    js 1f
    movzx eax, word ptr [rsp + 6]
1:  add rsp, 24
    ret

// ---------------------------------------------------------------------------
// Sockets

entry socket
    jmp _socket

entry listen
    jmp _listen

// EDI descriptor, RSI address, RDX extent. An address slice holds exactly one
// socket address of its family.
.macro address_operation name, symbol, bytes
entry \name
    cmp rdx, \bytes
    jne 9f
    jmp \symbol
9:  ud2
.endm

address_operation bind_ipv4, _bind, 16
address_operation bind_ipv6, _bind, 28
address_operation bind_unix, _bind, 106
address_operation connect_ipv4, _connect, 16
address_operation connect_ipv6, _connect, 28
address_operation connect_unix, _connect, 106

entry accept
    xor esi, esi
    xor edx, edx
    jmp _accept

.macro socket_name name, bytes
entry \name
    cmp rdx, \bytes
    jne 9f
    sub rsp, 24
    mov dword ptr [rsp], edx
    mov rdx, rsp
    call _getsockname
    add rsp, 24
    ret
9:  ud2
.endm

socket_name getsockname_ipv4, 16
socket_name getsockname_ipv6, 28

// EDI descriptor, RSI output, RDX extent.
entry socket_pending_error
    cmp rdx, 4
    jne 9f
    sub rsp, 24
    mov dword ptr [rsp], edx
    mov rcx, rsi
    mov esi, 0xffff                     // SOL_SOCKET
    mov edx, 0x1007                     // SO_ERROR
    mov r8, rsp
    call _getsockopt
    cmp dword ptr [rsp], 4
    je 1f
    mov eax, 1
1:  add rsp, 24
    ret
9:  ud2

entry recv
    xor ecx, ecx
    jmp _recv

entry send_no_signal
    mov ecx, MSG_NOSIGNAL
    jmp _send

entry socket_shutdown_write
    mov esi, 1                          // SHUT_WR
    jmp _shutdown

.macro enable_option name, level, option
entry \name
    sub rsp, 24
    mov dword ptr [rsp], 1
    mov esi, \level
    mov edx, \option
    mov rcx, rsp
    mov r8d, 4
    call _setsockopt
    add rsp, 24
    ret
.endm

enable_option set_socket_reuse, 0xffff, 4       // SOL_SOCKET, SO_REUSEADDR
enable_option set_ipv6_only, 41, 27             // IPPROTO_IPV6, IPV6_V6ONLY

entry set_socket_nonblocking
    sub rsp, 24
    mov dword ptr [rsp], 1
    mov esi, 0x8004667e                 // FIONBIO
    mov rdx, rsp
    xor eax, eax
    call _ioctl
    add rsp, 24
    ret

// EDI descriptor, RSI bytes, RDX extent, RCX address, R8 extent. An invalid
// payload or address returns -2.
entry darwin_udp_sendto
    cmp rdx, 65527
    ja 9f
    cmp r8, 16
    je 1f
    cmp r8, 28
    jne 9f
1:  movzx eax, byte ptr [rcx]           // sa_len
    cmp rax, r8
    jne 9f
    mov r9, r8
    mov r8, rcx
    mov ecx, MSG_NOSIGNAL
    jmp _sendto
9:  mov rax, -2
    ret

// EDI descriptor, RSI output, RDX extent, RCX address, R8 extent. Bit 16 of
// the result reports truncation. An invalid request or family returns -2.
// The frame holds an iovec at 0, a msghdr at 16, and a scratch byte at 80.
entry darwin_udp_recvmsg
    cmp rdx, 65527
    ja 9f
    cmp r8, 16
    je 1f
    cmp r8, 28
    jne 9f
1:  push rbx
    push r12
    sub rsp, 88
    mov rbx, rdx
    mov r12, r8
    mov qword ptr [rsp + 80], 0
    test rdx, rdx
    jnz 2f
    lea rsi, [rsp + 80]                 // An empty output still drains one byte.
    mov edx, 1
2:  mov qword ptr [rsp], rsi
    mov qword ptr [rsp + 8], rdx
    mov qword ptr [rsp + 16], rcx       // msg_name
    mov qword ptr [rsp + 24], r8        // msg_namelen
    mov qword ptr [rsp + 32], rsp       // msg_iov
    mov qword ptr [rsp + 40], 1         // msg_iovlen
    mov qword ptr [rsp + 48], 0         // msg_control
    mov qword ptr [rsp + 56], 0         // msg_controllen and msg_flags
    lea rsi, [rsp + 16]
    xor edx, edx
    call _recvmsg
    test rax, rax
    js 7f
    mov ecx, dword ptr [rsp + 24]
    cmp rcx, r12
    jne 6f
    test rbx, rbx
    jnz 3f
    cmp rax, 1
    ja 6f
    test rax, rax
    jz 4f
    mov eax, 0x10000
    jmp 7f
3:  cmp rax, rbx
    ja 6f
4:  mov ecx, dword ptr [rsp + 60]       // msg_flags
    shr ecx, 4                          // MSG_TRUNC
    and ecx, 1
    shl ecx, 16
    add rax, rcx
    jmp 7f
6:  mov rax, -2
7:  add rsp, 88
    pop r12
    pop rbx
    ret
9:  mov rax, -2
    ret

// RDI name, RSI extent, RDX output, RCX extent. Resolve one address of the
// family. The name is a NUL-terminated host name and the output holds exactly
// the address bytes. The frame holds the hints at 0 and the result at 48.
.macro resolve name, family, address_bytes, start, copied
entry \name
    cmp rsi, 2
    jb 9f
    cmp rsi, 254
    ja 9f
    cmp byte ptr [rdi + rsi - 1], 0
    jne 9f
    cmp rcx, \copied
    jne 9f
    push rbx
    push r12
    sub rsp, 72
    mov rbx, rdx
    xor eax, eax
    mov qword ptr [rsp], rax
    mov qword ptr [rsp + 8], rax
    mov qword ptr [rsp + 16], rax
    mov qword ptr [rsp + 24], rax
    mov qword ptr [rsp + 32], rax
    mov qword ptr [rsp + 40], rax
    mov qword ptr [rsp + 48], rax
    mov dword ptr [rsp + 4], \family    // ai_family
    mov dword ptr [rsp + 8], 1          // SOCK_STREAM
    xor esi, esi
    mov rdx, rsp
    lea rcx, [rsp + 48]
    call _getaddrinfo
    test eax, eax
    jnz 8f
    mov r12, qword ptr [rsp + 48]
    test r12, r12
    jz 7f
    cmp dword ptr [r12 + 4], \family
    jne 5f
    cmp dword ptr [r12 + 16], \address_bytes    // ai_addrlen
    jne 5f
    mov rcx, qword ptr [r12 + 32]       // ai_addr
    test rcx, rcx
    jz 5f
    cmp word ptr [rcx], 256 * \family + \address_bytes  // sa_len, sa_family
    jne 5f
    .set copy_at, 0
    .rept \copied / 4
    mov eax, dword ptr [rcx + \start + copy_at]
    mov dword ptr [rbx + copy_at], eax
    .set copy_at, copy_at + 4
    .endr
    xor ebx, ebx
    jmp 6f
5:  mov ebx, FAILURE32
6:  mov rdi, r12
    call _freeaddrinfo
    mov eax, ebx
    jmp 8f
7:  mov eax, FAILURE32
8:  add rsp, 72
    pop r12
    pop rbx
    ret
9:  ud2
.endm

resolve dns_resolve_ipv4, 2, 16, 4, 4
resolve dns_resolve_ipv6, 30, 28, 8, 20

// ---------------------------------------------------------------------------
// Secure Transport
//
// A TLS socket's private state holds its descriptor at 0 and, at 4, the poll
// interest that the most recent transfer left pending.

.set SSL_WOULD_BLOCK, -9803
.set SSL_CLOSED_ABORT, -9806

// RDI bytes, RSI extent.
entry cf_data_create
    test rsi, rsi
    js 9f
    mov rdx, rsi
    mov rsi, rdi
    xor edi, edi
    jmp _CFDataCreate
9:  xor eax, eax
    ret

entry cf_array_create_one
    sub rsp, 24
    mov qword ptr [rsp], rdi
    xor edi, edi
    mov rsi, rsp
    mov edx, 1
    xor ecx, ecx
    call _CFArrayCreate
    add rsp, 24
    ret

entry cf_release
    jmp _CFRelease

entry sec_certificate_create
    mov rsi, rdi
    xor edi, edi
    jmp _SecCertificateCreateWithData

// RDI path, RSI extent.
entry sec_keychain_open
    terminated rdi, rsi, 9f
    sub rsp, 24
    mov qword ptr [rsp], 0
    mov rsi, rsp
    call _SecKeychainOpen
    test eax, eax
    mov eax, 0
    jnz 1f
    mov rax, qword ptr [rsp]
1:  add rsp, 24
    ret
9:  xor eax, eax
    ret

// RDI keychain, RSI certificate.
entry sec_identity_find
    sub rsp, 24
    mov qword ptr [rsp], 0
    mov rdx, rsp
    call _SecIdentityCreateWithCertificate
    test eax, eax
    mov eax, 0
    jnz 1f
    mov rax, qword ptr [rsp]
1:  add rsp, 24
    ret

entry ssl_server_context
    xor edi, edi
    xor esi, esi                        // kSSLServerSide
    xor edx, edx                        // kSSLStreamType
    jmp _SSLCreateContext

entry ssl_minimum_tls12
    mov esi, 8                          // kTLSProtocol12
    jmp _SSLSetProtocolVersionMin

entry ssl_set_certificate
    jmp _SSLSetCertificate

entry tls_socket_allocate
    push rbx
    mov ebx, edi
    mov edi, 8
    call _malloc
    test rax, rax
    jz 1f
    mov qword ptr [rax], rbx            // The descriptor, with no pending interest.
1:  pop rbx
    ret

entry tls_socket_release
    jmp _free

// RDI context, RSI socket state. Install the two exact transfer callbacks on
// a private Secure Transport context.
entry ssl_attach_socket
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    lea rsi, [rip + 2f]
    lea rdx, [rip + 3f]
    call _SSLSetIOFuncs
    test eax, eax
    jnz 1f
    mov rdi, rbx
    mov rsi, r12
    call _SSLSetConnection
1:  add rsp, 8
    pop r12
    pop rbx
    ret
2:  xor ecx, ecx                        // SSLReadFunc
    mov r8d, 1                          // POLLIN
    jmp 4f
3:  mov ecx, MSG_NOSIGNAL               // SSLWriteFunc
    mov r8d, 4                          // POLLOUT
4:  push rbx                            // RDI state, RSI data, RDX points to the count.
    push r12
    push r13
    push r14
    sub rsp, 8
    mov rbx, rdi
    mov r12, rdx
    mov r13d, r8d
    mov r14, qword ptr [rdx]
    test r14, r14
    jz 10f
    mov edi, dword ptr [rbx]
    mov rdx, r14
    cmp r13d, 1
    jne 5f
    call _recv
    jmp 6f
5:  call _send
6:  test rax, rax
    js 7f
    jz 8f
    cmp rax, r14
    ja 8f
    mov qword ptr [r12], rax
    je 10f
    jmp 9f                              // A short transfer keeps its count.
7:  call ___error
    mov eax, dword ptr [rax]
    cmp eax, 4                          // EINTR
    je 11f
    cmp eax, 35                         // EAGAIN
    je 11f
8:  mov qword ptr [r12], 0
    mov dword ptr [rbx + 4], 0
    mov eax, SSL_CLOSED_ABORT
    jmp 12f
11: mov qword ptr [r12], 0
9:  mov dword ptr [rbx + 4], r13d
    mov eax, SSL_WOULD_BLOCK
    jmp 12f
10: mov dword ptr [rbx + 4], 0
    xor eax, eax
12: add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

// RDI context, RSI socket state. Pack OSStatus [0,32) and poll interest [32,64).
.macro ssl_step name, symbol
entry \name
    push rbx
    mov rbx, rsi
    mov dword ptr [rsi + 4], 0
    call \symbol
    mov eax, eax
    mov ecx, dword ptr [rbx + 4]
    shl rcx, 32
    or rax, rcx
    pop rbx
    ret
.endm

ssl_step ssl_handshake_step, _SSLHandshake
ssl_step ssl_close_step, _SSLClose

// RDI context, RSI socket state, RDX bytes, RCX extent. Pack OSStatus [0,32),
// byte count [32,48), and poll interest [48,64).
.macro ssl_transfer name, symbol
entry \name
    push rbx
    sub rsp, 16
    mov rbx, rsi
    mov dword ptr [rsi + 4], 0
    mov qword ptr [rsp], 0
    mov rsi, rdx
    mov edx, 16384
    cmp rcx, rdx
    cmovbe rdx, rcx
    mov rcx, rsp
    call \symbol
    mov eax, eax
    mov rcx, qword ptr [rsp]
    shl rcx, 32
    or rax, rcx
    mov ecx, dword ptr [rbx + 4]
    shl rcx, 48
    or rax, rcx
    add rsp, 16
    pop rbx
    ret
.endm

ssl_transfer ssl_receive_step, _SSLRead
ssl_transfer ssl_send_step, _SSLWrite

// ---------------------------------------------------------------------------
// SQLite

// Return the opened database at RSP + 16, or close it and return zero when
// the status in EAX reports a failure. Release the 40-byte frame.
.macro open_result
    mov ecx, eax
    mov rax, qword ptr [rsp + 16]
    test ecx, ecx
    jz 2f
    test rax, rax
    jz 1f
    mov rdi, rax
    call _sqlite3_close_v2
1:  xor eax, eax
2:  add rsp, 40
    ret
.endm

entry sqlite_open_memory
    sub rsp, 40
    mov rax, 0x3a79726f6d656d3a         // ":memory:"
    mov qword ptr [rsp], rax
    mov qword ptr [rsp + 8], 0
    mov qword ptr [rsp + 16], 0
    mov rdi, rsp
    lea rsi, [rsp + 16]
    mov edx, 6                          // READWRITE | CREATE
    xor ecx, ecx
    call _sqlite3_open_v2
    open_result

// RDI path, RSI extent.
entry sqlite_open_file
    cmp rsi, 2
    jb 9f
    cmp byte ptr [rdi + rsi - 1], 0
    jne 9f
    sub rsp, 40
    mov qword ptr [rsp + 16], 0
    lea rsi, [rsp + 16]
    call _sqlite3_open
    open_result
9:  xor eax, eax
    ret

// RDI database, RSI SQL, RDX extent. Prepare exactly one statement that spans
// the complete text. The frame holds the statement, the tail, and the end.
entry sqlite_prepare_one
    test rdx, rdx
    jz 9f
    mov rax, rdx
    shr rax, 31
    jnz 9f
    sub rsp, 40
    lea rax, [rsi + rdx]
    mov qword ptr [rsp + 16], rax
    mov qword ptr [rsp], 0
    mov qword ptr [rsp + 8], 0
    mov rcx, rsp
    lea r8, [rsp + 8]
    call _sqlite3_prepare_v2
    mov ecx, eax
    mov rax, qword ptr [rsp]
    test rax, rax
    jz 2f
    test ecx, ecx
    jnz 1f
    mov rcx, qword ptr [rsp + 8]
    cmp rcx, qword ptr [rsp + 16]
    je 2f
1:  mov rdi, rax
    call _sqlite3_finalize
    xor eax, eax
2:  add rsp, 40
    ret
9:  xor eax, eax
    ret

entry sqlite_finalize
    jmp _sqlite3_finalize

entry sqlite_close
    jmp _sqlite3_close_v2

entry sqlite_step
    jmp _sqlite3_step

entry sqlite_parameter_count
    jmp _sqlite3_bind_parameter_count

entry sqlite_bind_null
    jmp _sqlite3_bind_null

entry sqlite_bind_integer
    jmp _sqlite3_bind_int64

// RDI statement, ESI index, RDX bytes, RCX extent. SQLite copies the value.
// An empty value still needs an address.
entry sqlite_bind_text
    sub rsp, 24
    test rcx, rcx
    jnz 1f
    mov qword ptr [rsp], 0
    mov rdx, rsp
1:  mov r8, -1                          // SQLITE_TRANSIENT
    mov r9d, 1                          // SQLITE_UTF8
    call _sqlite3_bind_text64
    add rsp, 24
    ret

entry sqlite_bind_blob
    sub rsp, 24
    test rcx, rcx
    jnz 1f
    mov qword ptr [rsp], 0
    mov rdx, rsp
1:  mov r8, -1                          // SQLITE_TRANSIENT
    call _sqlite3_bind_blob64
    add rsp, 24
    ret

entry sqlite_column_count
    jmp _sqlite3_column_count

entry sqlite_column_type
    jmp _sqlite3_column_type

entry sqlite_column_integer
    jmp _sqlite3_column_int64

// RDI statement, ESI column, EDX text flag.
entry sqlite_column_length
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12d, esi
    test edx, edx
    jz 1f
    call _sqlite3_column_text
    jmp 2f
1:  call _sqlite3_column_blob
2:  mov rdi, rbx
    mov esi, r12d
    call _sqlite3_column_bytes
    add rsp, 8
    pop r12
    pop rbx
    ret

// RDI statement, ESI column, EDX text flag, ECX index. Return the byte, or
// 256 outside the payload.
entry sqlite_column_byte
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov rbx, rdi
    mov r12d, esi
    mov r13d, ecx
    test edx, edx
    jz 1f
    call _sqlite3_column_text
    jmp 2f
1:  call _sqlite3_column_blob
2:  mov r14, rax
    mov rdi, rbx
    mov esi, r12d
    call _sqlite3_column_bytes
    cmp r13d, eax
    jae 3f
    test r14, r14
    jz 3f
    movzx eax, byte ptr [r14 + r13]
    jmp 4f
3:  mov eax, 256
4:  add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

entry sqlite_autocommit
    jmp _sqlite3_get_autocommit

// ---------------------------------------------------------------------------
// Managed TLS engine

entry truss_tls_engine_open
    jmp _truss_tls_engine_open

entry truss_tls_engine_call
    jmp _truss_tls_engine_call

entry truss_tls_engine_close
    jmp _truss_tls_engine_close

// ---------------------------------------------------------------------------
// Memory

// RDI extent. Return the base and extent of a private, anonymous read/write
// mapping, or zero in both when the request is empty, exceeds Int64.max, or
// the OS declines it.
entry memory_map
    test rdi, rdi
    jle 9f
    push rbx
    mov rbx, rdi
    mov rsi, rdi
    xor edi, edi
    mov edx, 3                          // PROT_READ | PROT_WRITE
    mov ecx, MAP_PRIVATE_ANON
    mov r8d, -1
    xor r9d, r9d
    call _mmap
    mov rdx, rbx
    pop rbx
    cmp rax, -1                         // MAP_FAILED
    jne 8f
9:  xor eax, eax
    xor edx, edx
8:  ret

// RDI base, RSI extent. Releasing a live mapping must succeed. An empty owner
// has no mapping.
entry memory_unmap
    test rsi, rsi
    jz 1f
    sub rsp, 8
    call _munmap
    test eax, eax
    jnz 9f
    add rsp, 8
1:  ret
9:  ud2

// ---------------------------------------------------------------------------
// Runtime operations
//
// The amd64 lowering calls these exactly as it calls the static Linux thunks.
// Like a Linux syscall, each preserves every register except RAX, RCX, R11,
// and its results. The frame also aligns the stack for libSystem.

.macro runtime_enter
    push rbp
    mov rbp, rsp
    push rdi
    push rsi
    push rdx
    push r8
    push r9
    push r10
    and rsp, -16
.endm

.set SAVED_RDI, -8
.set SAVED_RSI, -16

// Return with RDX restored.
.macro runtime_leave
    lea rsp, [rbp - 48]
    pop r10
    pop r9
    pop r8
    pop rdx
    pop rsi
    pop rdi
    pop rbp
    ret
.endm

// Return with a second result in RDX.
.macro runtime_leave_pair
    lea rsp, [rbp - 48]
    pop r10
    pop r9
    pop r8
    add rsp, 8
    pop rsi
    pop rdi
    pop rbp
    ret
.endm

// RDI holds the requested extent. Return the base in RAX and the mapped
// extent in RDX, or zero in both.
entry runtime_map
    runtime_enter
    test rdi, rdi
    jle 9f
    mov rsi, rdi
    xor edi, edi
    mov edx, 3
    mov ecx, MAP_PRIVATE_ANON
    mov r8d, -1
    xor r9d, r9d
    call _mmap
    cmp rax, -1
    je 9f
    mov rdx, qword ptr [rbp + SAVED_RDI]
    jmp 8f
9:  xor eax, eax
    xor edx, edx
8:  runtime_leave_pair

// RDI holds the base and RSI the owned extent.
entry runtime_unmap
    runtime_enter
    test rsi, rsi
    jz 1f
    call _munmap
    test eax, eax
    jnz 9f
1:  xor eax, eax
    runtime_leave
9:  ud2

// A handle owns one task record: the thread at 0, the worker adapter at 8,
// and its context at 16.
.set TASK_BYTES, 24
.set TASK_WORKER, 8
.set TASK_CONTEXT, 16
.set THREAD_STACK, 0x100000             // The extent of the Linux worker stack.
.set ATTRIBUTE_BYTES, 64                // pthread_attr_t

// RDI points to the worker adapter, RSI holds its context. Return the handle,
// or zero when the thread could not be started. The frame holds the thread
// attributes at 0 and the task at ATTRIBUTE_BYTES.
entry runtime_thread_spawn
    runtime_enter
    sub rsp, ATTRIBUTE_BYTES + 16
    mov edi, TASK_BYTES
    call _malloc
    test rax, rax
    jz 9f
    mov qword ptr [rsp + ATTRIBUTE_BYTES], rax
    mov rcx, qword ptr [rbp + SAVED_RDI]
    mov qword ptr [rax + TASK_WORKER], rcx
    mov rcx, qword ptr [rbp + SAVED_RSI]
    mov qword ptr [rax + TASK_CONTEXT], rcx
    mov rdi, rsp
    call _pthread_attr_init
    test eax, eax
    jnz 8f
    mov rdi, rsp
    mov esi, THREAD_STACK
    call _pthread_attr_setstacksize
    test eax, eax
    jnz 7f
    mov rdi, qword ptr [rsp + ATTRIBUTE_BYTES]
    mov rsi, rsp
    lea rdx, [rip + 2f]
    mov rcx, rdi
    call _pthread_create
    test eax, eax
    jnz 7f
    mov rdi, rsp
    call _pthread_attr_destroy
    mov rax, qword ptr [rsp + ATTRIBUTE_BYTES]
    jmp 1f
7:  mov rdi, rsp
    call _pthread_attr_destroy
8:  mov rdi, qword ptr [rsp + ATTRIBUTE_BYTES]
    call _free
9:  xor eax, eax
1:  runtime_leave
2:  push rbp                            // pthread enters here with the task in RDI.
    mov rbp, rsp
    push rbx                            // The worker is checked Truss code with a
    push r12                            // private register convention, so preserve
    push r13                            // every callee-saved register around it.
    push r14
    push r15
    sub rsp, 8
    mov rax, qword ptr [rdi + TASK_WORKER]
    mov rdi, qword ptr [rdi + TASK_CONTEXT]
    call rax
    xor eax, eax
    add rsp, 8
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

// RDI holds the handle. Joining makes the worker's completed writes visible,
// then releases the task.
entry runtime_thread_join
    runtime_enter
    mov rdi, qword ptr [rdi]
    xor esi, esi
    call _pthread_join
    test eax, eax
    jnz 9f
    mov rdi, qword ptr [rbp + SAVED_RDI]
    call _free
    xor eax, eax
    runtime_leave
9:  ud2

// A zeroed 32-bit lock word is an unlocked os_unfair_lock, as on ARM64 macOS.
entry runtime_mutex_try_lock
    runtime_enter
    call _os_unfair_lock_trylock
    movzx eax, al
    runtime_leave

entry runtime_mutex_lock
    runtime_enter
    call _os_unfair_lock_lock
    xor eax, eax
    runtime_leave

entry runtime_mutex_unlock
    runtime_enter
    call _os_unfair_lock_unlock
    xor eax, eax
    runtime_leave

// Single-producer, single-consumer ring. Cursor and close flag accesses
// are aligned 64-bit MOVs, using x86 load-acquire and store-release order.
.set HEAD, 0
.set TAIL, 8
.set SENDER_CLOSED, 16
.set RECEIVER_CLOSING, 24
.set HEADER_BYTES, 32

// RDI capacity, RSI payload stride. Return base and slots, or zero
// and AllocationError. One spare slot distinguishes empty from full.
entry runtime_channel_create
    runtime_enter
    sub rsp, 16
    inc rdi
    jz 9f
    mov rax, rdi
    mul rsi
    test rdx, rdx
    jnz 9f
    add rax, HEADER_BYTES
    jc 9f
    js 9f
    mov qword ptr [rsp], rdi
    mov rsi, rax
    xor edi, edi
    mov edx, 3
    mov ecx, MAP_PRIVATE_ANON
    mov r8d, -1
    xor r9d, r9d
    call _mmap
    cmp rax, -1
    je 8f
    mov rdx, qword ptr [rsp]
    jmp 7f
9:  xor eax, eax
    xor edx, edx
    jmp 7f
8:  xor eax, eax
    mov edx, 1
7:  runtime_leave_pair

// RDI base, RSI slot count, RDX packed payload buffer, RCX stride.
entry runtime_channel_send
    cmp qword ptr [rdi + RECEIVER_CLOSING], 0
    jne 2f
    mov r8, rdi
    mov rax, qword ptr [rdi + TAIL]
    lea r9, [rax + 1]
    xor r10d, r10d
    cmp r9, rsi
    cmove r9, r10
    cmp r9, qword ptr [rdi + HEAD]
    je 1f
    imul rax, rcx
    lea rdi, [r8 + rax + HEADER_BYTES]
    mov rsi, rdx
    rep movsb
    mov qword ptr [r8 + TAIL], r9
    xor eax, eax
    ret
1:  mov eax, 1
    ret
2:  mov eax, 2
    ret

entry runtime_channel_receive
    mov r8, rdi
    mov r10, qword ptr [rdi + SENDER_CLOSED]  // Observe close before tail.
    mov rax, qword ptr [rdi + HEAD]
    cmp rax, qword ptr [rdi + TAIL]
    je 1f
    lea r9, [rax + 1]
    xor r10d, r10d
    cmp r9, rsi
    cmove r9, r10
    imul rax, rcx
    lea rsi, [r8 + rax + HEADER_BYTES]
    mov rdi, rdx
    mov qword ptr [rdi], 0                  // Pad a narrow scalar to a word.
    rep movsb
    mov qword ptr [r8 + HEAD], r9
    xor eax, eax
    ret
1:  lea rax, [r10 + 1]
    ret

// RDI base, RSI slot count, RDX stride. A busy receiver remains live.
entry runtime_channel_reclaim
    cmp qword ptr [rdi + SENDER_CLOSED], 0
    je 1f
    mov rcx, qword ptr [rdi + TAIL]
    cmp qword ptr [rdi + HEAD], rcx
    jne 1f
    runtime_enter
    imul rsi, rdx
    add rsi, HEADER_BYTES
    call _munmap
    test eax, eax
    jnz 9f
    xor eax, eax
    runtime_leave
1:  mov eax, 1
    ret
9:  ud2
