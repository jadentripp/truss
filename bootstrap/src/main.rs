// Copyright Bret Taylor

mod artifact;
mod asm;
mod caller_derivation;
mod constants;
mod core_codegen;
mod core_derivation;
mod core_validate;
mod darwin_amd64;
mod diagnostic;
mod elaborate;
mod amd64_codegen;
mod amd64_decode;
mod elf_amd64;
mod elf_amd64_dynamic;
mod elf_exec;
mod elf_sqlite;
mod elf_tls;
mod format;
mod format_command;
mod host;
mod ir;
mod linear;
mod linked;
mod linked_elf;
mod linked_elf_amd64;
mod linked_probe;
mod linux_amd64_concurrency;
mod linux_elf_dependencies;
mod linux_runtime;
mod linux_sqlite_bundle;
mod linux_tls_bundle;
mod macho_amd64;
mod macho_exec;
#[cfg(test)]
mod macho_object;
mod memory_artifact;
mod native;
mod native_bundle_stage;
mod native_dependencies;
mod native_evidence;
mod native_modulo;
mod native_validate;
mod package;
mod package_acquisition;
mod package_commands;
mod package_lowering;
mod package_proof;
mod package_tests;
mod parser;
mod portable_affine;
mod portable_control;
mod portable_logic;
mod portable_resource_control;
mod portable_slice_copy;
mod portable_storage;
mod proof;
mod proof_budget;
mod proof_cache;
mod provider_artifact;
mod source_map;
mod syntax;
mod target;
mod verify;
mod verify_image;

use std::{
    env,
    ffi::OsString,
    fs,
    io::Read,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

use diagnostic::{Code, Diagnostic};
use package::{Inputs, Loaded, PackageWork, TARGET};
use proof_cache::{Cache, ProofSession};
use target::Target;

const USAGE: &str = "Usage:
  truss --version
  truss lock [package] [--offline] [--target <target>]
  truss fetch [--locked] [--offline] [--target <target>] [package ...]
  truss outdated [--package <path>]
  truss update [<id>[@<version>] ...] [--patch] [--dry-run] [--package <path>]
  truss proof update|check|inspect [package] [--target <target>]
  truss check [package] [--target <target>] [--replay-only | --proof-work-stats] [--diagnostic-format=json]
  truss build [package] [--target <target>] [--debug-traps] [--replay-only | --proof-work-stats] [--diagnostic-format=json] [-o <path>]
  truss build-native PACKAGE BUNDLE_DIRECTORY IMAGE_NAME
  truss build-native --self-hosted LINUX_PROFILE [--target TARGET] [--replay-only] PACKAGE BUNDLE_DIRECTORY IMAGE_NAME
  truss build-native --linux-sqlite-probe [--target TARGET] PACKAGE BUNDLE_DIRECTORY IMAGE_NAME
  truss verify-native [--compiler COMPILER] LINUX_PROFILE [--target TARGET] [--replay-only] PACKAGE BUNDLE_DIRECTORY IMAGE_NAME
  truss build-native --linux-sqlite-lifecycle PACKAGE BUNDLE_DIRECTORY IMAGE_NAME
  truss build-native --linux-sqlite-query PACKAGE BUNDLE_DIRECTORY IMAGE_NAME
  truss build-native --linux-sqlite-shared PACKAGE BUNDLE_DIRECTORY IMAGE_NAME
  truss build-native --linux-sqlite-tool PACKAGE BUNDLE_DIRECTORY IMAGE_NAME
  truss build-native --linux-tls-engine [--target TARGET] [--replay-only] PACKAGE BUNDLE_DIRECTORY IMAGE_NAME
  truss build-native --self-hosted --linux-tls-engine [--target TARGET] [--replay-only] PACKAGE BUNDLE_DIRECTORY IMAGE_NAME
  truss verify-native --linux-tls-engine [--target TARGET] [--replay-only] PACKAGE BUNDLE_DIRECTORY IMAGE_NAME
  truss verify-native --compiler COMPILER --linux-tls-engine [--target TARGET] [--replay-only] PACKAGE BUNDLE_DIRECTORY IMAGE_NAME
  truss stage-native [--rustls] PACKAGE PREBUILT_DIRECTORY BUNDLE_DIRECTORY
  truss batch <check|build> [--target <target>] [--package-work-stats] [--replay-only | --proof-work-stats] [--diagnostic-format=json] <package>...
  truss run [package] [--target <target>] [-- <args>...]
  truss test [package] [--target <target>] [--list [--paths]] [--affected | --case <name> ...]
  truss format [--check | --stdout] [--] <file.truss>...
  truss verify [package] --image <executable> [--target <target>] [--function <name> | --host | --heap | --mutex]
      --function <name> can take --probe-package <package> --probe-image <executable>
  truss verify --compiler <executable> --target <Linux target> [--replay-only] [package] --image <executable>
  truss verify-native [--bound] [--package PACKAGE] BUNDLE_DIRECTORY [IMAGE_NAME]
  truss verify-core [package] --function <name>
  truss verify-core [package] --sequential --function <name> [--model-plan] [--expect-contract <sha256>] [--replay-only]
  truss portable-judgment <package> <function>
  truss portable-program <package> <function>
  truss prove-portable <judgment>
  truss replay-portable <judgment> <proof>
  truss symbolize [package] --image <executable> [--text-offset <offset>]
  truss publish-provider [package] [--target <macOS target>] --image <executable> -o <artifact> [--heap]
  truss prove-caller [package] [--target <macOS target>] -o <evidence>
  truss check-caller [package] [--target <macOS target>] --caller-evidence <evidence> --caller-pin <sha256>
  truss lock-providers [package] [--target <macOS target>] --artifact <release> --pin <sha256> ...
  truss link-providers [package] [--target <macOS target>] --artifact <release> ...
      --compiler <executable> --caller-evidence <evidence> --caller-pin <sha256> -o <path>
      [--function <name> --probe-package <package> --probe-image <executable>]
      [--stdout-control <name> | --stdout-return-frames <name>]
  truss check-provider [package] [--target <macOS target>] --artifact <artifact> --pin <sha256>
      --caller-evidence <evidence> --caller-pin <sha256> --image <executable>
  truss check-linked-providers [package] [--target <macOS target>] --artifact <release> ... --image <executable>
      --caller-evidence <evidence> --caller-pin <sha256>
      [--function <name> --probe-package <package> --probe-image <executable>]
      [--stdout-control <name> | --stdout-return-frames <name>]
  truss assemble <assembly> [--target <target>] -o <path>

The package defaults to the current directory. The bootstrap defaults to aarch64-apple-darwin.
The supported targets are aarch64-apple-darwin, aarch64-unknown-linux-gnu, x86_64-unknown-linux-gnu,
and x86_64-apple-darwin.
Lock, check, build, and run accept --override <id>@<version>=<path>.
Workspace builds use local inputs. Use --offline to disable fetching for a build.";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Action {
    Lock,
    Check,
    Build,
    Run,
    TestRun,
    Verify,
    Symbolize,
    Assemble,
}

struct Options {
    action: Action,
    target: Target,
    input: PathBuf,
    output: Option<PathBuf>,
    image: Option<PathBuf>,
    text_offset: Option<usize>,
    function: Option<String>,
    probe: Option<linked_probe::Probe>,
    host: bool,
    heap: bool,
    mutex: bool,
    replay_only: bool,
    proof_work_stats: bool,
    diagnostic_json: bool,
    debug_traps: bool,
    native_build: Option<NativeBuild>,
    linux_compiler: Option<PathBuf>,
    offline: bool,
    locked: bool,
    overrides: Vec<(package::Coordinate, PathBuf)>,
    program_args: Vec<OsString>,
}

enum NativeBuild {
    Bootstrap,
    SelfHosted(PathBuf),
    LinuxSqlite(linux_sqlite_bundle::Profile),
    LinuxTls,
}

fn main() -> ExitCode {
    match execute(env::args_os().skip(1)) {
        Ok(status) => status,
        Err(error) => {
            eprintln!("truss: {error}");
            ExitCode::FAILURE
        }
    }
}

fn execute(mut args: impl Iterator<Item = OsString>) -> Result<ExitCode, String> {
    let Some(command) = args.next() else {
        return Err(format!("expected a command\n{USAGE}"));
    };
    let args: Vec<_> = args.collect();
    if command == "--version" {
        if !args.is_empty() {
            return Err("--version takes no arguments".into());
        }
        println!("truss {}", env!("CARGO_PKG_VERSION"));
        return Ok(ExitCode::SUCCESS);
    }
    if matches!(command.to_str(), Some("--help" | "-h" | "help"))
        || args
            .first()
            .is_some_and(|arg| arg == "--help" || arg == "-h")
    {
        println!("{USAGE}");
        return Ok(ExitCode::SUCCESS);
    }
    let action = match command.to_str() {
        Some("lock") => Action::Lock,
        Some("fetch") => return package_commands::fetch(&args).map(|()| ExitCode::SUCCESS),
        Some("outdated") => return package_commands::outdated(&args).map(|()| ExitCode::SUCCESS),
        Some("update") => {
            return package_commands::update(&args, verify_package_update)
                .map(|()| ExitCode::SUCCESS);
        }
        Some("prepare-build") => return prepare_installed_build(args),
        Some("proof") => return package_proof::execute(&args),
        Some("check") => Action::Check,
        Some("build") => Action::Build,
        Some("build-native") => return compile_native_bundle(Action::Build, &args),
        Some("stage-native") => return native_bundle_stage::execute(&args),
        Some("batch") => return compile_batch(args.into_iter(), false),
        Some("run") => Action::Run,
        Some("test") => return package_tests::execute(args.into_iter()),
        Some("format") => return format_command::execute(&args),
        Some("verify") => Action::Verify,
        Some("verify-native") if args.first().is_some_and(|arg| {
            matches!(arg.to_str(), Some("--linux-sqlite-probe" | "--linux-sqlite-lifecycle"
                | "--linux-sqlite-query" | "--linux-sqlite-shared" | "--linux-sqlite-tool"
                | "--linux-tls-engine" | "--compiler"))
        }) => {
            return compile_native_bundle(Action::Verify, &args);
        }
        Some("verify-native") => return native_dependencies::execute(&args),
        Some("symbolize") => Action::Symbolize,
        Some("verify-core") => return core_derivation::execute(args),
        Some("portable-judgment") => return core_derivation::export_portable_judgment(args),
        Some("portable-program") => return portable_logic::export_program(args),
        Some("prove-portable") => return portable_logic::execute(false, args),
        Some("replay-portable") => return portable_logic::execute(true, args),
        Some("assemble") => Action::Assemble,
        Some(
            command @ ("publish-provider"
            | "prove-caller"
            | "check-caller"
            | "check-provider"
            | "lock-providers"
            | "link-providers"
            | "check-linked-providers"),
        ) => {
            return provider_artifact::execute(command, args);
        }
        _ => return Err(format!("unknown command {:?}\n{USAGE}", command)),
    };
    let options = Options::parse(action, args.into_iter())?;
    compile_package(options, None, None, None).map_err(String::from)
}

fn compile_native_bundle(action: Action, args: &[OsString]) -> Result<ExitCode, String> {
    let (compiler, args) = match args {
        [flag, path, tail @ ..] if flag == "--compiler" => {
            (Some(absolute_path(PathBuf::from(path))?), tail)
        }
        _ => (None, args),
    };
    let (stage, args) = match args {
        [flag, arguments @ ..] if flag == "--linux-sqlite-probe" =>
            (NativeBuild::LinuxSqlite(linux_sqlite_bundle::Profile::Version), arguments),
        [flag, arguments @ ..] if flag == "--linux-sqlite-lifecycle" =>
            (NativeBuild::LinuxSqlite(linux_sqlite_bundle::Profile::Lifecycle), arguments),
        [flag, arguments @ ..] if flag == "--linux-sqlite-query" =>
            (NativeBuild::LinuxSqlite(linux_sqlite_bundle::Profile::Query), arguments),
        [flag, arguments @ ..] if flag == "--linux-sqlite-shared" =>
            (NativeBuild::LinuxSqlite(linux_sqlite_bundle::Profile::Shared), arguments),
        [flag, arguments @ ..] if flag == "--linux-sqlite-tool" =>
            (NativeBuild::LinuxSqlite(linux_sqlite_bundle::Profile::Tool), arguments),
        [flag, arguments @ ..] if flag == "--linux-tls-engine" =>
            (NativeBuild::LinuxTls, arguments),
        _ => match &compiler {
            Some(path) => (NativeBuild::SelfHosted(path.clone()), args),
            None => (NativeBuild::Bootstrap, args),
        },
    };
    let linux = matches!(stage, NativeBuild::LinuxSqlite(_) | NativeBuild::LinuxTls);
    if action == Action::Verify && compiler.is_some() && !linux {
        return Err("verify-native --compiler requires a Linux native profile".into());
    }
    let (target, args) = match args {
        [flag, target, args @ ..] if linux && flag == "--target" => {
            let target = Target::parse(target).ok_or("unknown Linux native target")?;
            match (&stage, target) {
                (_, Target::LinuxArm64)
                | (NativeBuild::LinuxSqlite(_) | NativeBuild::LinuxTls, Target::LinuxAmd64) => {
                    (target, args)
                }
                _ => return Err("native profile is unavailable for the requested Linux target".into()),
            }
        }
        // A macOS bundle names its target unless it is the default.
        [flag, target, args @ ..] if !linux && flag == "--target" => (
            Target::parse(target)
                .filter(|target| matches!(target, Target::DarwinArm64 | Target::DarwinAmd64))
                .ok_or("native bundle requires a macOS target")?,
            args,
        ),
        _ if linux => (Target::LinuxArm64, args),
        _ => (Target::DarwinArm64, args),
    };
    let (replay_only, args) = match args {
        [flag, remaining @ ..] if linux && flag == "--replay-only" => (true, remaining),
        _ => (false, args),
    };
    let [package, directory, image] = args else {
        return Err(
            "expected PACKAGE BUNDLE_DIRECTORY IMAGE_NAME after the native profile and target"
                .into(),
        );
    };
    if package.is_empty() || package.as_encoded_bytes().starts_with(b"-") {
        return Err("expected a package directory".into());
    }
    let output = native_dependencies::build_destination(Path::new(directory), image)?;
    if linux
        && linux_sqlite_bundle::FILES
            .into_iter()
            .chain(linux_sqlite_bundle::AMD64_FILES)
            .chain([
                linux_sqlite_bundle::LOCK,
                linux_sqlite_bundle::AMD64_LOCK,
                linux_tls_bundle::LOCK,
                linux_tls_bundle::ENGINE_FILE,
                linux_tls_bundle::GCC_RUNTIME,
                target.lock_name(false),
                target.lock_name(true),
            ])
            .any(|reserved| reserved.as_bytes().eq_ignore_ascii_case(image.as_encoded_bytes()))
    {
        return Err("native output would replace a reserved Linux bundle file".into());
    }
    let mut options = Vec::new();
    if linux || target != Target::DarwinArm64 {
        options.extend([
            OsString::from("--target"),
            OsString::from(target.name()),
        ]);
    }
    let image_option = if action == Action::Verify { "--image" } else { "-o" };
    options.extend([
        OsString::from(image_option),
        output.into_os_string(),
        package.clone(),
    ]);
    let mut options = Options::parse(action, options.into_iter())?;
    options.offline = true;
    options.locked = true;
    options.replay_only = replay_only;
    options.linux_compiler = if linux { compiler } else { None };
    options.native_build = Some(stage);
    compile_package(options, None, None, None).map_err(String::from)
}

fn prepare_installed_build(args: Vec<OsString>) -> Result<ExitCode, String> {
    let mut args = args.into_iter();
    let action = match args
        .next()
        .as_deref()
        .and_then(|argument| argument.to_str())
    {
        Some("check") => Action::Check,
        Some("build") => Action::Build,
        Some("run") => Action::Run,
        Some("test") => return package_tests::prepare(args),
        Some("proof") => return package_proof::prepare(&args.collect::<Vec<_>>()),
        Some("batch") => return compile_batch(args, true),
        _ => return Err("prepare-build requires a package command".into()),
    };
    let options = Options::parse(action, args)?;
    prepare_build(&options)?;
    Ok(ExitCode::SUCCESS)
}

fn prepare_build(options: &Options) -> Result<(), String> {
    if matches!(options.action, Action::Check | Action::Build | Action::Run) && options.overrides.is_empty() {
        let allow_git = matches!(options.action, Action::Build | Action::Run)
            && !options.offline
            && !options.replay_only;
        package_commands::prepare_package(&options.input, options.target, allow_git)?;
    }
    Ok(())
}

fn verify_package_update(root: &Path) -> Result<(), String> {
    let options = Options::parse(Action::Check, [root.as_os_str().to_owned()].into_iter())?;
    if compile_package(options, None, None, None)? != ExitCode::SUCCESS {
        return Err("candidate did not pass the package check".into());
    }
    Ok(())
}

fn compile_batch(mut args: impl Iterator<Item = OsString>, prepare_only: bool) -> Result<ExitCode, String> {
    let action = match args.next().as_deref().and_then(|arg| arg.to_str()) {
        Some("check") => Action::Check,
        Some("build") => Action::Build,
        _ => return Err("batch requires check or build".into()),
    };
    let mut flags = Vec::new();
    let mut packages = Vec::new();
    let mut statistics = false;
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--target") => {
                flags.push(arg);
                flags.push(args.next().ok_or("--target requires a value")?);
            }
            Some("--package-work-stats") => {
                if statistics {
                    return Err("specify --package-work-stats once".into());
                }
                statistics = true;
            }
            Some("--replay-only" | "--proof-work-stats" | "--diagnostic-format=json") => {
                flags.push(arg)
            }
            Some(flag) if flag.starts_with('-') => {
                return Err(format!("unknown batch option {flag}"));
            }
            _ => packages.push(arg),
        }
    }
    if packages.is_empty() {
        return Err("batch requires at least one package path".into());
    }
    let mut package_work = PackageWork::default();
    let mut checked_providers = proof::CheckedProviderBodies::default();
    let mut proof_session = ProofSession::default();
    for package in packages {
        let mut options = Options::parse(action, flags.iter().cloned().chain([package]))?;
        options.offline = true;
        if prepare_only {
            prepare_build(&options)?;
            continue;
        }
        let reuse_providers =
            action == Action::Check && !options.replay_only && !options.proof_work_stats;
        let share_proofs = !options.replay_only;
        let path = statistics.then(|| options.input.clone());
        let before = package_work.counts();
        let contracts_before = (
            proof_session.contracts.replayed,
            proof_session.contracts.reused,
        );
        let status = compile_package(
            options,
            Some(&mut package_work),
            reuse_providers.then_some(&mut checked_providers),
            share_proofs.then_some(&mut proof_session),
        )?;
        if status != ExitCode::SUCCESS {
            return Ok(status);
        }
        if let Some(path) = path {
            let after = package_work.counts();
            eprintln!(
                "package-work parsed={} reused={} {}",
                after.parsed - before.parsed,
                after.reused - before.reused,
                path.display(),
            );
            if reuse_providers {
                eprintln!(
                    "provider-work reused={} {}",
                    checked_providers.reused,
                    path.display()
                );
            }
            if share_proofs && proof_session.replayed != 0 {
                eprintln!(
                    "session-proof replayed={} {}",
                    proof_session.replayed,
                    path.display()
                );
            }
            let replayed = proof_session.contracts.replayed - contracts_before.0;
            let reused = proof_session.contracts.reused - contracts_before.1;
            if replayed != 0 || reused != 0 {
                eprintln!(
                    "contract-proof-work replayed={replayed} reused={reused} {}",
                    path.display()
                );
            }
        }
    }
    Ok(ExitCode::SUCCESS)
}

enum CompileError {
    Other(String),
    Source(Diagnostic),
}

impl From<String> for CompileError {
    fn from(message: String) -> Self {
        Self::Other(message)
    }
}

impl From<&str> for CompileError {
    fn from(message: &str) -> Self {
        Self::Other(message.into())
    }
}

impl From<CompileError> for String {
    fn from(error: CompileError) -> Self {
        match error {
            CompileError::Other(message) => message,
            CompileError::Source(diagnostic) => diagnostic.into(),
        }
    }
}

fn compile_package(
    options: Options,
    package_work: Option<&mut PackageWork>,
    checked_providers: Option<&mut proof::CheckedProviderBodies>,
    proof_session: Option<&mut ProofSession>,
) -> Result<ExitCode, CompileError> {
    if options.action == Action::Assemble {
        let output = absolute_path(options.output.ok_or("assemble requires --output")?)?;
        let assembly = fs::read_to_string(&options.input)
            .map_err(|error| format!("{}: {error}", options.input.display()))?;
        if options.target == Target::LinuxArm64 {
            native::link_linux_assembly(&assembly, &output)?.install(&output)?;
        } else {
            native::link_assembly(&assembly, &output)?.install(&output)?;
        }
        return Ok(ExitCode::SUCCESS);
    }
    prepare_build(&options)?;
    if options.action == Action::Lock {
        package_commands::lock(
            &options.input,
            options.offline,
            &options.overrides,
            options.target,
        )?;
        return Ok(ExitCode::SUCCESS);
    }
    let inputs =
        Inputs::resolve_with_overrides(&options.input, &options.overrides, options.target)?;
    if options.locked {
        inputs.check_saved_workspace_lock()?;
    }
    let loaded = if let Some(package_work) = package_work {
        inputs.load_checked_lock_with_package_work(package_work)?
    } else {
        inputs.load_checked_lock()?
    };
    compile_loaded_package(
        options,
        &inputs,
        &loaded,
        None,
        checked_providers,
        proof_session,
    )
}

fn compile_loaded_package(
    options: Options,
    inputs: &Inputs,
    loaded: &Loaded,
    replay_evidence: Option<&[u8]>,
    checked_providers: Option<&mut proof::CheckedProviderBodies>,
    mut proof_session: Option<&mut ProofSession>,
) -> Result<ExitCode, CompileError> {
    let producer = options
        .linux_compiler
        .as_deref()
        .map(|compiler| native::LinuxCompiler {
            compiler,
            package: &inputs.root,
            replay_only: options.replay_only,
        });
    if options.action == Action::Verify
        && options.native_build.is_none()
        && let Some(ref producer) = producer
    {
        let image = options.image.ok_or("verify requires --image")?;
        let report = producer.verify_static(&image, inputs.target, loaded)?;
        let current = Inputs::resolve_with_overrides(&inputs.root, &[], inputs.target)?;
        current.check_saved_workspace_lock()?;
        let current = current.load_checked_lock()?;
        if current.lock_id != loaded.lock_id || current.source_id != loaded.source_id {
            return Err("Linux static build inputs changed during verification".into());
        }
        println!("{report}");
        return Ok(ExitCode::SUCCESS);
    }
    if options.action == Action::Check && !loaded.client.contracts.is_empty() {
        return match package_proof::check_contract_root(inputs, loaded, options.replay_only) {
            Ok(()) => Ok(ExitCode::SUCCESS),
            Err(error) if options.diagnostic_json => {
                eprintln!("{}", error.json());
                Ok(ExitCode::FAILURE)
            }
            Err(error) => Err(CompileError::Source(error)),
        };
    }
    let mut checked_providers = checked_providers;
    let build_directory = package_build_directory(inputs);
    let cache_path = build_directory.join(".proof-cache");
    let work_path = build_directory.join(".proof-work");
    let (program, mut cache) = match check_source(
        inputs,
        loaded,
        &build_directory,
        &options,
        replay_evidence,
        checked_providers.as_deref_mut(),
        proof_session.as_deref_mut(),
    ) {
        Ok(checked) => checked,
        Err(error) if options.diagnostic_json => {
            eprintln!("{}", error.json());
            return Ok(ExitCode::FAILURE);
        }
        Err(error) => return Err(CompileError::Source(error)),
    };
    if let (Some(session), Some(cache)) = (proof_session, &cache) {
        session.remember(cache);
    }
    if options.action == Action::Check {
        // A fast check leaves any complete on-disk work intact. The in-memory
        // provider result does not carry certificates for skipped functions.
        if let Some(cache) = &cache
            && checked_providers
                .as_ref()
                .is_none_or(|checked| checked.reused == 0)
        {
            publish_proof_work(cache, &work_path, loaded, options.proof_work_stats);
        }
        return Ok(ExitCode::SUCCESS);
    }
    if options.action == Action::Symbolize {
        let image = options.image.ok_or("symbolize requires --image")?;
        let report = source_map::symbolize(&image, options.text_offset, inputs, loaded, &program)?;
        println!("{report}");
        return Ok(ExitCode::SUCCESS);
    }
    if options.action == Action::Verify {
        let image = options.image.ok_or("verify requires --image")?;
        let report = if let Some(NativeBuild::LinuxSqlite(profile)) = options.native_build {
            let directory = image.parent().ok_or("expected a SQLite native bundle")?;
            let approval = linux_sqlite_bundle::approve_for_target(
                directory, loaded.lock_id, profile, inputs.target,
            )?;
            let report = native::verify_linux_sqlite(
                &image, &program, loaded.source_id, &approval, producer,
            )?;
            if linux_sqlite_bundle::approve_for_target(
                directory, loaded.lock_id, profile, inputs.target,
            )? != approval {
                return Err("SQLite native approval changed during verification".into());
            }
            report
        } else if let Some(NativeBuild::LinuxTls) = options.native_build {
            let directory = image.parent().ok_or("expected a Linux TLS bundle directory")?;
            let approval = approved_linux_tls(loaded, directory, inputs.target)?;
            let report = native::verify_linux_tls(&image, &program, loaded.source_id, &approval, producer)?;
            if approved_linux_tls(loaded, directory, inputs.target)? != approval {
                return Err("Linux TLS approval changed during verification".into());
            }
            report
        } else if inputs.target == Target::DarwinAmd64 {
            let scope = if let Some((name, probe)) = options.function.as_ref().zip(options.probe.as_ref()) {
                verify_image::amd64::Scope::Probe(name, probe)
            } else if let Some(name) = &options.function {
                verify_image::amd64::Scope::Function(name)
            } else if options.heap {
                verify_image::amd64::Scope::Heap
            } else if options.mutex {
                verify_image::amd64::Scope::Mutex
            } else if options.host {
                verify_image::amd64::Scope::Host
            } else {
                verify_image::amd64::Scope::Closed
            };
            native::verify_darwin_amd64(
                &image,
                &program,
                loaded.lock_id,
                loaded.source_id,
                scope,
            )?
        } else if inputs.target == Target::LinuxAmd64 {
            native::verify_linux_amd64(&image, &program, loaded.lock_id, loaded.source_id)?
        } else if inputs.target == Target::LinuxArm64 {
            native::verify_linux(&image, &program, loaded.lock_id, loaded.source_id)?
        } else if let Some((name, probe)) = options.function.as_ref().zip(options.probe) {
            linked_probe::verify(
                &image,
                &program,
                loaded.lock_id,
                loaded.source_id,
                name,
                &probe,
            )?
        } else if let Some(name) = options.function {
            memory_artifact::verify(&image, &program, loaded.lock_id, loaded.source_id, &name)?
        } else if options.host {
            verify_image::native_host::verify(&image, &program, loaded.lock_id, loaded.source_id)?
        } else if options.mutex {
            verify_image::native_host::verify_mutex(
                &image,
                &program,
                loaded.lock_id,
                loaded.source_id,
            )?
        } else if options.heap {
            verify_image::native_host::verify_heap(
                &image,
                &program,
                loaded.lock_id,
                loaded.source_id,
            )?
        } else {
            artifact::verify(&image, &program, loaded.lock_id, loaded.source_id)?
        };
        println!("{report}");
        return Ok(ExitCode::SUCCESS);
    }
    let default_output = options.output.is_none();
    let publish_native_receipt = matches!(options.native_build, Some(NativeBuild::LinuxSqlite(_) | NativeBuild::LinuxTls));
    let destination = match options.output {
        Some(path) => absolute_path(path)?,
        None => build_directory.join(&inputs.name),
    };
    let mut native_report = None;
    let mut linux_report = None;
    let executable = if let Some(NativeBuild::LinuxSqlite(profile)) = options.native_build {
        let directory = destination
            .parent()
            .ok_or("expected a SQLite native bundle output file")?;
        let approval = linux_sqlite_bundle::approve_for_target(
            directory, loaded.lock_id, profile, inputs.target,
        )?;
        let (executable, image) = native::link_linux_sqlite(
            &program, loaded.source_id, &destination, &approval, producer,
        )?;
        if linux_sqlite_bundle::approve_for_target(
            directory, loaded.lock_id, profile, inputs.target,
        )? != approval {
            return Err("SQLite native approval changed during compilation".into());
        }
        linux_report = Some((approval.evidence.lock, approval.evidence.package, image));
        executable
    } else if let Some(NativeBuild::LinuxTls) = options.native_build {
        let directory = destination.parent().ok_or("expected a Linux TLS bundle output file")?;
        let approval = approved_linux_tls(loaded, directory, inputs.target)?;
        let (executable, image) = native::link_linux_tls(
            &program, loaded.source_id, &destination, &approval, producer,
        )?;
        if approved_linux_tls(loaded, directory, inputs.target)? != approval {
            return Err("Linux TLS approval changed during compilation".into());
        }
        linux_report = Some((approval.evidence.lock, approval.evidence.package, image));
        executable
    } else if let Some(stage) = options.native_build {
        let directory = destination
            .parent()
            .ok_or("expected a native bundle output file")?;
        let approval = native_dependencies::approve_build(directory, loaded.lock_id, inputs.target)?;
        let (executable, image) = match stage {
            NativeBuild::Bootstrap => native::link_approved(
                &program,
                loaded.lock_id,
                loaded.source_id,
                &destination,
                &approval,
                inputs.target,
            )?,
            NativeBuild::SelfHosted(compiler) => native::link_self_hosted(
                &compiler,
                &inputs.root,
                &program,
                loaded,
                &destination,
                &approval,
                inputs.target,
            )?,
            NativeBuild::LinuxSqlite(_) | NativeBuild::LinuxTls => {
                return Err("unexpected Linux native link mode".into());
            }
        };
        native_report = Some((approval, image));
        executable
    } else if inputs.target == Target::DarwinAmd64 {
        native::link_darwin_amd64(
            &program,
            loaded.lock_id,
            loaded.source_id,
            &destination,
            options.debug_traps,
        )?
    } else if inputs.target == Target::LinuxAmd64 {
        native::link_linux_amd64(&program, &destination)?
    } else if inputs.target == Target::LinuxArm64 {
        native::link_linux(&program, loaded.lock_id, loaded.source_id, &destination)?
    } else if options.debug_traps {
        native::link_with_traps(
            &program,
            loaded.lock_id,
            loaded.source_id,
            &destination,
            true,
        )?
    } else {
        native::link(&program, loaded.lock_id, loaded.source_id, &destination)?
    };
    if matches!(options.action, Action::Run | Action::TestRun) {
        if options.action == Action::TestRun
            && let Some(cache) = &mut cache
        {
            publish_proof_work(cache, &work_path, loaded, false);
            if let Err(error) = publish_receipt(cache, &cache_path) {
                eprintln!("truss: warning: could not publish proof receipt: {error}");
            }
        }
        let status = Command::new(&executable.path)
            .args(options.program_args)
            .status()
            .map_err(|error| format!("{}: {error}", executable.path.display()))?;
        let code = status
            .code()
            .ok_or_else(|| format!("program exited with {status}"))?;
        return Ok(ExitCode::from(code as u8));
    }
    executable.install(&destination)?;
    if let Some((approval, image)) = native_report {
        approval.report(image);
    }
    if let Some((native_lock, package_lock, image)) = linux_report {
        println!("native-lock-sha256 {native_lock}\npackage-lock-sha256 {package_lock}\nimage-sha256 {image}");
    }
    if let Some(cache) = &mut cache {
        publish_proof_work(cache, &work_path, loaded, options.proof_work_stats);
        if (default_output || publish_native_receipt)
            && !options.replay_only
            && let Err(error) = publish_receipt(cache, &cache_path)
        {
            eprintln!("truss: warning: could not publish proof receipt: {error}");
        }
    }
    Ok(ExitCode::SUCCESS)
}

fn approved_linux_tls(
    loaded: &Loaded,
    directory: &Path,
    target: Target,
) -> Result<linux_tls_bundle::TargetApproval, String> {
    if !loaded.bindings.iter().any(|binding| native_dependencies::approved_rustls_engine(
        &binding.contract_scope, &binding.provider_scope, binding.provider_definition_id,
    )) {
        return Err("Linux TLS build requires the exact approved Linux provider".into());
    }
    linux_tls_bundle::approve_engine_for_target(directory, loaded.lock_id, target)
}

fn package_build_directory(inputs: &Inputs) -> PathBuf {
    let mut directory = inputs.root.join("build").join(inputs.target.name());
    if inputs.is_development() {
        directory.push("workspace");
    }
    directory
}

fn publish_receipt(cache: &mut Cache, path: &Path) -> Result<(), String> {
    // Existing entries remain available for portable replay. Ordinary proof
    // selection has already completed against the scoped work cache.
    let previous = load_proof_cache(path, false, false).map_err(String::from)?;
    cache.merge(previous)?;
    native::atomic_write(path, &cache.receipt()?)
}

fn check_source(
    inputs: &Inputs,
    loaded: &Loaded,
    build_directory: &Path,
    options: &Options,
    replay_evidence: Option<&[u8]>,
    checked_providers: Option<&mut proof::CheckedProviderBodies>,
    mut proof_session: Option<&mut ProofSession>,
) -> Result<(ir::Program, Option<Cache>), Diagnostic> {
    let mut program = loaded.elaborate_diagnostic(options.action != Action::Check)?;
    let emit_native = matches!(
        options.action,
        Action::Build | Action::Run | Action::TestRun
    ) || (inputs.target != Target::DarwinArm64
        && options.action == Action::Verify);
    core_validate::validate(&program).map_err(|error| {
        Diagnostic::new(Code::InvalidCore, error).with_context("invalid typed core")
    })?;
    if inputs.target == Target::LinuxArm64 && options.action == Action::Check {
        core_codegen::check_linux_operations(&program)
            .map_err(|error| Diagnostic::new(Code::Elaboration, error))?;
    }
    if inputs.target == Target::LinuxAmd64 && options.action == Action::Check {
        amd64_codegen::generate(&program)
            .map_err(|error| Diagnostic::new(Code::Elaboration, error))?;
    }
    if inputs.target == Target::DarwinAmd64 && options.action == Action::Check {
        amd64_codegen::generate_darwin(&program, false)
            .map_err(|error| Diagnostic::new(Code::Elaboration, error))?;
    }
    let published = package_proof::replay_imports(
        inputs,
        loaded,
        &program,
        proof_session
            .as_deref_mut()
            .map(|session| &mut session.contracts),
    )
    .map_err(|error| Diagnostic::new(Code::InvalidEvidence, error))?;
    if replay_evidence.is_none()
        && let Some(result) = package_proof::replay_root(inputs, loaded, &program, &published)
    {
        match result.and_then(|choices| {
            package_proof::require_import_coverage(loaded, &published.providers)?;
            Ok(choices)
        }) {
            Ok(choices) => {
                if emit_native {
                    for choice in published.lowering.iter().copied().chain(choices) {
                        choice.apply(&mut program);
                    }
                }
                return Ok((program, None));
            }
            Err(error) if options.replay_only => {
                return Err(Diagnostic::new(Code::InvalidEvidence, error));
            }
            Err(_) => {}
        }
    }
    let remaining = loaded
        .bindings
        .iter()
        .enumerate()
        .any(|(scope, binding)| !binding.is_owned() && !published.providers.contains(&scope));
    let mut cache = match options.action {
        Action::Verify if !options.replay_only => Cache::default(),
        Action::Check | Action::Build | Action::TestRun if !options.replay_only => {
            Cache::with_work(
                inputs.proof_work_scopes(loaded),
                &read_proof_work(&build_directory.join(".proof-work")).unwrap_or_default(),
            )
        }
        _ if let Some(bytes) = replay_evidence => {
            let mut cache = read_proof_cache(bytes)?;
            cache.require_replay();
            cache.allow_portable_candidates();
            cache
        }
        _ => load_proof_cache(
            &build_directory.join(".proof-cache"),
            options.replay_only,
            !remaining && !published.providers.is_empty(),
        )?,
    };
    if let Some(session) = proof_session {
        cache.use_session(session);
    }
    if remaining
        && options.action == Action::Check
        && !options.replay_only
        && !options.proof_work_stats
        && let Some(retained) = checked_providers
    {
        let subjects: Vec<_> = loaded
            .bindings
            .iter()
            .enumerate()
            .map(|(scope, binding)| {
                proof::provider_body_subject(inputs.provider_subject(binding), &program, scope)
            })
            .collect();
        proof::verify_with_local_providers(&program, &mut cache, &subjects, &published, retained)
    } else {
        if let Some(retained) = checked_providers {
            retained.reused = 0;
        }
        proof::verify_with_published_claims(&program, &mut cache, &published)
    }
    .map_err(|error| error.with_context("source verification failed"))?;
    if options.proof_work_stats {
        for scope in published.providers {
            let binding = &loaded.bindings[scope];
            eprintln!(
                "package-proof {}@{}:{} replayed",
                binding.provider_scope.0, binding.provider_scope.1, binding.contract.name
            );
        }
    }
    if emit_native {
        for choice in published.lowering {
            choice.apply(&mut program);
        }
    }
    Ok((program, Some(cache)))
}

fn read_proof_work(path: &Path) -> Option<Vec<u8>> {
    let limit = proof_cache::MAX_WORK_BYTES;
    let metadata = fs::symlink_metadata(path).ok()?;
    if !metadata.is_file() || metadata.len() > limit as u64 {
        return None;
    }
    let file = fs::File::open(path).ok()?;
    if !file.metadata().ok()?.is_file() {
        return None;
    }
    let mut bytes = Vec::new();
    file.take(limit as u64 + 1).read_to_end(&mut bytes).ok()?;
    (bytes.len() <= limit).then_some(bytes)
}

fn publish_proof_work(cache: &Cache, path: &Path, loaded: &Loaded, show_stats: bool) {
    if let Some(bytes) = cache.updated_work() {
        let _ = native::atomic_write(path, &bytes);
    }
    if !show_stats {
        return;
    }
    let counts = cache.work_counts();
    let caller = counts[0];
    eprintln!(
        "proof-work caller replayed={} searched={}",
        caller.replayed, caller.searched
    );
    for (binding, count) in loaded.bindings.iter().zip(&counts[1..]) {
        let (package, version) = &binding.provider_scope;
        eprintln!(
            "proof-work provider {package}@{version}:{} replayed={} searched={}",
            binding.contract.name, count.replayed, count.searched
        );
    }
}

fn load_proof_cache(
    path: &Path,
    replay_only: bool,
    published_imports: bool,
) -> Result<Cache, Diagnostic> {
    let cache = match fs::File::open(path) {
        Ok(file) => read_proof_cache(file),
        // A cold consumer can have no arithmetic obligations of its own.
        // Its already-replayed dependencies never need a local receipt.
        Err(error) if published_imports && error.kind() == std::io::ErrorKind::NotFound => {
            Ok(Cache::default())
        }
        Err(error) => Err(Diagnostic::new(
            Code::MissingEvidence,
            format!("could not read retained proof cache: {error}"),
        )),
    };
    if replay_only {
        let mut cache = cache?;
        cache.require_replay();
        cache.allow_portable_candidates();
        Ok(cache)
    } else {
        Ok(cache.unwrap_or_default())
    }
}

fn read_proof_cache(reader: impl Read) -> Result<Cache, Diagnostic> {
    Cache::read_from(reader).map_err(|error| {
        Diagnostic::new(Code::InvalidEvidence, error).with_context("invalid retained proof cache")
    })
}

fn absolute_path(path: PathBuf) -> Result<PathBuf, String> {
    if path.is_absolute() {
        Ok(path)
    } else {
        Ok(env::current_dir()
            .map_err(|error| error.to_string())?
            .join(path))
    }
}

impl Options {
    fn parse(action: Action, mut args: impl Iterator<Item = OsString>) -> Result<Self, String> {
        let mut input = None;
        let mut target = None;
        let mut output = None;
        let mut image = None;
        let mut linux_compiler = None;
        let mut text_offset = None;
        let mut function = None;
        let mut probe_package = None;
        let mut probe_image = None;
        let mut host = false;
        let mut heap = false;
        let mut mutex = false;
        let mut replay_only = false;
        let mut proof_work_stats = false;
        let mut diagnostic_json = false;
        let mut debug_traps = false;
        let mut offline = false;
        let mut locked = false;
        let mut overrides = Vec::new();
        let mut program_args = Vec::new();
        while let Some(arg) = args.next() {
            match arg.to_str() {
                Some("--") if action == Action::Run => {
                    program_args.extend(args);
                    break;
                }
                Some("--target") => {
                    if target.is_some() {
                        return Err("specify the target once".into());
                    }
                    target = Some(args.next().ok_or("--target requires a value")?);
                }
                Some("--output" | "-o") if matches!(action, Action::Build | Action::Assemble) => {
                    if output.is_some() {
                        return Err("specify the output once".into());
                    }
                    output = Some(PathBuf::from(
                        args.next().ok_or("--output requires a path")?,
                    ));
                }
                Some("--image") if matches!(action, Action::Verify | Action::Symbolize) => {
                    if image.is_some() {
                        return Err("specify the image once".into());
                    }
                    image = Some(PathBuf::from(args.next().ok_or("--image requires a path")?));
                }
                Some("--compiler") if action == Action::Verify => {
                    if linux_compiler.is_some() {
                        return Err("specify the compiler once".into());
                    }
                    linux_compiler = Some(absolute_path(PathBuf::from(
                        args.next().ok_or("--compiler requires a path")?,
                    ))?);
                }
                Some("--text-offset") if action == Action::Symbolize => {
                    if text_offset.is_some() {
                        return Err("specify the text offset once".into());
                    }
                    text_offset = Some(source_map::text_offset(
                        &args
                            .next()
                            .ok_or("--text-offset requires an address")?
                            .into_string()
                            .map_err(|_| "--text-offset requires a UTF-8 address")?,
                    )?);
                }
                Some("--function") if action == Action::Verify => {
                    if function.is_some() {
                        return Err("specify the function once".into());
                    }
                    function = Some(
                        args.next()
                            .ok_or("--function requires a name")?
                            .into_string()
                            .map_err(|_| "--function requires a UTF-8 name")?,
                    );
                }
                Some(flag @ ("--probe-package" | "--probe-image")) if action == Action::Verify => {
                    let path = if flag == "--probe-package" {
                        &mut probe_package
                    } else {
                        &mut probe_image
                    };
                    if path.is_some() {
                        return Err(format!("specify {flag} once"));
                    }
                    *path = Some(PathBuf::from(
                        args.next()
                            .ok_or_else(|| format!("{flag} requires a path"))?,
                    ));
                }
                Some("--host") if action == Action::Verify => {
                    if host {
                        return Err("specify --host once".into());
                    }
                    host = true;
                }
                Some("--heap") if action == Action::Verify => {
                    if heap {
                        return Err("specify --heap once".into());
                    }
                    heap = true;
                }
                Some("--mutex") if action == Action::Verify => {
                    if mutex {
                        return Err("specify --mutex once".into());
                    }
                    mutex = true;
                }
                Some("--debug-traps") if action == Action::Build && !debug_traps => {
                    debug_traps = true;
                }
                Some("--offline")
                    if matches!(
                        action,
                        Action::Lock | Action::Check | Action::Build | Action::Run
                    ) =>
                {
                    offline = true;
                }
                Some("--locked")
                    if matches!(action, Action::Check | Action::Build | Action::Run) =>
                {
                    locked = true;
                    offline = true;
                }
                Some("--override")
                    if matches!(
                        action,
                        Action::Lock | Action::Check | Action::Build | Action::Run
                    ) =>
                {
                    let argument = args.next().ok_or("--override requires id@version=path")?;
                    let argument = argument.to_str().ok_or("--override must be UTF-8")?;
                    let (coordinate, path) = argument
                        .split_once('=')
                        .ok_or("--override requires id@version=path")?;
                    let coordinate = package_commands::coordinate(coordinate)?;
                    if path.is_empty() {
                        return Err("--override requires a package path".into());
                    }
                    overrides.push((coordinate, PathBuf::from(path)));
                }
                Some("--replay-only")
                    if matches!(action, Action::Check | Action::Build | Action::Verify) =>
                {
                    replay_only = true;
                }
                Some("--proof-work-stats") if matches!(action, Action::Check | Action::Build) => {
                    proof_work_stats = true;
                }
                Some("--diagnostic-format=json")
                    if matches!(action, Action::Check | Action::Build) =>
                {
                    if diagnostic_json {
                        return Err("specify the diagnostic format once".into());
                    }
                    diagnostic_json = true;
                }
                Some(flag) if flag.starts_with('-') => {
                    return Err(format!("unknown option {flag}"));
                }
                _ => {
                    if input.replace(PathBuf::from(arg)).is_some() {
                        return Err("specify one input path".into());
                    }
                }
            }
        }
        let target = match target.as_deref() {
            None => Target::DarwinArm64,
            Some(name) => Target::parse(name)
                .filter(|target| {
                    *target == Target::DarwinArm64
                        || matches!(
                            action,
                            Action::Lock
                                | Action::Check
                                | Action::Build
                                | Action::Run
                                | Action::TestRun
                                | Action::Assemble
                                | Action::Verify
                        )
                        || *target == Target::DarwinAmd64 && action == Action::Symbolize
                })
                .ok_or_else(|| format!("unsupported target {name:?}; expected {TARGET}"))?,
        };
        if !matches!(target, Target::DarwinArm64 | Target::DarwinAmd64) && debug_traps {
            return Err("only macOS packages support --debug-traps".into());
        }
        if action == Action::Assemble && input.is_none() {
            return Err("assemble requires an assembly input file".into());
        }
        if action == Action::Assemble && matches!(target, Target::LinuxAmd64 | Target::DarwinAmd64) {
            return Err("amd64 currently builds checked Truss source rather than assembly".into());
        }
        if action == Action::Verify && image.is_none() {
            return Err("verify requires --image".into());
        }
        if linux_compiler.is_some() {
            if target == Target::DarwinArm64 {
                return Err("verify --compiler requires a Linux target".into());
            }
            locked = true;
            offline = true;
        } else if action == Action::Verify && replay_only {
            return Err("verify --replay-only requires --compiler and a Linux target".into());
        }
        // The scoped modes apply to self-hosted Mach-O images.
        if target != Target::DarwinArm64
            && action == Action::Verify
            && target != Target::DarwinAmd64
            && (host
                || heap
                || mutex
                || function.is_some()
                || probe_package.is_some()
                || probe_image.is_some())
        {
            return Err(match target {
                Target::LinuxArm64 => "Linux verification requires the complete import-free image",
                _ => "amd64 verification requires the complete ELF image",
            }.into());
        }
        if action == Action::Symbolize && image.is_none() {
            return Err("symbolize requires --image".into());
        }
        if replay_only && proof_work_stats {
            return Err("--proof-work-stats applies to ordinary checks and builds".into());
        }
        if [host, heap, mutex, function.is_some()]
            .into_iter()
            .filter(|&scope| scope)
            .count()
            > 1
        {
            return Err(
                "choose one verification scope, --host, --heap, --mutex, or --function".into(),
            );
        }
        let probe =
            match (probe_package, probe_image) {
                (None, None) => None,
                (Some(package), Some(image)) if function.is_some() => {
                    Some(linked_probe::Probe { package, image })
                }
                _ => return Err(
                    "probe verification requires --function, --probe-package, and --probe-image"
                        .into(),
                ),
            };
        Ok(Self {
            action,
            target,
            input: input.unwrap_or_else(|| PathBuf::from(".")),
            output,
            image,
            text_offset,
            function,
            probe,
            host,
            heap,
            mutex,
            replay_only,
            proof_work_stats,
            diagnostic_json,
            debug_traps,
            native_build: None,
            linux_compiler,
            offline,
            locked,
            overrides,
            program_args,
        })
    }
}
