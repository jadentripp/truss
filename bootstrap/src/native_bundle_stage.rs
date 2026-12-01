// Copyright Bret Taylor

//! Publish a qualified offline TLS bundle for a locked consumer.

#[cfg(target_os = "macos")]
mod darwin {
    use std::{
        ffi::{CString, OsStr, OsString, c_char, c_int, c_uint},
        fs, io,
        os::{fd::AsRawFd, unix::fs::DirBuilderExt},
        path::{self, Path},
        process::ExitCode,
    };

    use crate::{
        native::Stage,
        native_dependencies::{
            Directory, ENGINE_FILE, MAX_ARTIFACT, MAX_NATIVE_LOCK, approve_build,
            approved_rustls_engine, direct_name, native_lock_name,
        },
        package::Inputs,
        target::Target,
    };

    const RENAME_EXCL: c_uint = 0x4;

    unsafe extern "C" {
        fn renameatx_np(
            source_directory: c_int,
            source: *const c_char,
            destination_directory: c_int,
            destination: *const c_char,
            options: c_uint,
        ) -> c_int;
    }

    pub(crate) fn execute(args: &[OsString]) -> Result<ExitCode, String> {
        let (target, args) = match args {
            [flag, name, tail @ ..] if flag == "--target" => (
                Target::parse(name)
                    .filter(|target| matches!(target, Target::DarwinArm64 | Target::DarwinAmd64))
                    .ok_or("stage-native requires a macOS target")?,
                tail,
            ),
            _ => (Target::DarwinArm64, args),
        };
        let (package, backend, destination) = match args {
            [flag, package, backend, destination] if flag == "--rustls" => {
                (package, backend, destination)
            }
            [package, backend, destination] => (package, backend, destination),
            _ => return Err(
                "usage: truss stage-native [--target TARGET] [--rustls] PACKAGE PREBUILT_DIRECTORY BUNDLE_DIRECTORY"
                    .into(),
            ),
        };
        if [package, backend, destination]
            .iter()
            .any(|value| value.is_empty())
        {
            return Err(
                "package, prebuilt backend, and output directory paths must be nonempty".into(),
            );
        }
        let inputs = Inputs::resolve_with_overrides(Path::new(package), &[], target)?;
        inputs.check_saved_workspace_lock()?;
        let loaded = inputs.load_checked_lock()?;
        if !loaded.bindings.iter().any(|binding| {
            approved_rustls_engine(
                &binding.contract_scope,
                &binding.provider_scope,
                binding.provider_definition_id,
            )
        }) {
            return Err("package must bind the approved Rustls TLS provider".into());
        }
        let destination = path::absolute(destination).map_err(|error| error.to_string())?;
        let name = destination
            .file_name()
            .ok_or("invalid native bundle directory name")?;
        let leaf = direct_name(name).ok_or("invalid native bundle directory name")?;
        let parent_path = destination
            .parent()
            .ok_or("expected a native bundle parent directory")?;
        let parent_path =
            fs::canonicalize(parent_path).map_err(|error| path_error(parent_path, error))?;
        let destination = parent_path.join(name);
        let parent =
            Directory::open(&parent_path).ok_or("native bundle parent directory unreadable")?;
        let source = Directory::open(Path::new(backend))
            .ok_or("prebuilt native backend directory unreadable")?;
        let stage = Stage::near(&destination)?;
        let candidate = stage.path().join("bundle");
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&candidate)
            .map_err(|error| path_error(&candidate, error))?;
        stage_rustls(&source, &candidate, inputs.lock.as_bytes(), target)?;
        let approval = approve_build(&candidate, loaded.lock_id, target)?;
        let staging_root =
            Directory::open(stage.path()).ok_or("native staging directory unreadable")?;
        match publish(&staging_root, &parent, &leaf) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                let existing = approve_build(&destination, loaded.lock_id, target)
                    .map_err(|error| format!("existing native bundle differs: {error}"))?;
                if existing != approval {
                    return Err("existing native bundle differs from the staged profile".into());
                }
            }
            Err(error) => return Err(path_error(&destination, error)),
        }
        println!("staged approved Rustls native dependency closure");
        approval.report_locks();
        Ok(ExitCode::SUCCESS)
    }

    fn stage_rustls(
        source: &Directory,
        destination: &Path,
        package_lock: &[u8],
        target: Target,
    ) -> Result<(), String> {
        for (leaf, limit) in [
            (native_lock_name(target), MAX_NATIVE_LOCK),
            (ENGINE_FILE, MAX_ARTIFACT),
        ] {
            let name = direct_name(OsStr::new(leaf)).expect("fixed native backend leaf");
            let bytes = source
                .read(&name, limit)
                .ok_or_else(|| format!("approved prebuilt {leaf} missing or unreadable"))?;
            write(&destination.join(leaf), &bytes)?;
        }
        write(&destination.join(target.lock_name(false)), package_lock)
    }

    fn write(path: &Path, bytes: &[u8]) -> Result<(), String> {
        fs::write(path, bytes).map_err(|error| path_error(path, error))
    }

    fn path_error(path: &Path, error: io::Error) -> String {
        format!("{}: {error}", path.display())
    }

    fn publish(source: &Directory, destination: &Directory, name: &CString) -> io::Result<()> {
        // Both directory descriptors are live. The source is a private
        // directory entry, and RENAME_EXCL preserves any existing destination.
        let result = unsafe {
            renameatx_np(
                source.as_raw_fd(),
                c"bundle".as_ptr(),
                destination.as_raw_fd(),
                name.as_ptr(),
                RENAME_EXCL,
            )
        };
        if result == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }
}

#[cfg(target_os = "macos")]
pub(crate) use darwin::execute;

#[cfg(not(target_os = "macos"))]
pub(crate) fn execute(_: &[std::ffi::OsString]) -> Result<std::process::ExitCode, String> {
    Err("native dependency staging requires macOS".into())
}
