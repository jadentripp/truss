// Copyright Bret Taylor

use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fmt::Write as _,
    fs,
    path::{Path, PathBuf},
    process::ExitCode,
};

use truss::digest::{Digest, sha256};

use crate::{
    Action, CompileError, Inputs, Options, PackageWork, Target, artifact, compile_loaded_package,
    compile_package, native, package::CheckedSources, proof_cache::ProofSession,
};

mod image_identity;

const MANIFEST_ERROR: &str =
    "package.tests needs one test package name per line with an optional case expectation";
const BASELINE_HEADER: &str = "truss-test-baseline-v1";

enum Expectation<'a> {
    Run,
    TrackedRun(Vec<&'a str>),
    Check,
    Replay,
    Reject(&'a str),
}

impl Expectation<'_> {
    fn name(&self) -> &'static str {
        match self {
            Self::Run | Self::TrackedRun(_) => "run",
            Self::Check => "check",
            Self::Replay => "replay",
            Self::Reject(_) => "reject",
        }
    }
}

struct Case<'a> {
    name: &'a str,
    line: &'a str,
    location: Option<&'a str>,
    overlay: Option<&'a str>,
    expectation: Expectation<'a>,
}

pub(crate) fn execute(args: impl Iterator<Item = OsString>) -> Result<ExitCode, String> {
    test_command(args, false)
}

pub(crate) fn prepare(args: impl Iterator<Item = OsString>) -> Result<ExitCode, String> {
    test_command(args, true)
}

fn test_command(
    mut args: impl Iterator<Item = OsString>,
    prepare_only: bool,
) -> Result<ExitCode, String> {
    let mut root = None;
    let mut list = false;
    let mut paths = false;
    let mut affected = false;
    let mut target = None;
    let mut requested = Vec::new();
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--list") => {
                if list {
                    return Err("specify --list once".into());
                }
                list = true;
            }
            Some("--paths") if !paths => paths = true,
            Some("--affected") => {
                if affected {
                    return Err("specify --affected once".into());
                }
                affected = true;
            }
            Some("--target") => {
                if target.is_some() {
                    return Err("specify the target once".into());
                }
                let name = args.next().ok_or("--target requires a value")?;
                target = Some(Target::parse(&name).ok_or(
                    "test target must be aarch64-apple-darwin, aarch64-unknown-linux-gnu, x86_64-unknown-linux-gnu, or x86_64-apple-darwin",
                )?);
            }
            Some("--case") => {
                let name = args
                    .next()
                    .and_then(|arg| arg.into_string().ok())
                    .filter(|name| valid_name(name))
                    .ok_or("--case requires a test package name")?;
                requested.push(name);
            }
            Some(flag) if flag.starts_with('-') => return Err(format!("unknown option {flag}")),
            _ => {
                if root.replace(PathBuf::from(arg)).is_some() {
                    return Err("specify one input path".into());
                }
            }
        }
    }
    if affected && !requested.is_empty() {
        return Err("--affected cannot be combined with --case".into());
    }
    if paths && (!list || affected) {
        return Err("--paths requires --list without --affected".into());
    }
    let target = target.unwrap_or(Target::DarwinArm64);
    let root = root.unwrap_or_else(|| PathBuf::from("."));
    let path = root.join("package.tests");
    let metadata =
        fs::symlink_metadata(&path).map_err(|error| format!("{}: {error}", path.display()))?;
    if !metadata.is_file() {
        return Err(format!("{} is not a regular file", path.display()));
    }
    let file = fs::File::open(&path).map_err(|error| format!("{}: {error}", path.display()))?;
    let bytes = artifact::read_file(&path, file)?;
    let manifest = std::str::from_utf8(&bytes).map_err(|_| MANIFEST_ERROR)?;
    let cases = parse_manifest(manifest)?;
    for name in &requested {
        if !cases.iter().any(|case| case.name == name) {
            return Err(format!("unknown test case: {name}"));
        }
    }
    let requested: BTreeSet<_> = requested.iter().map(String::as_str).collect();
    let selected = cases
        .iter()
        .filter(|case| requested.is_empty() || requested.contains(case.name));
    if prepare_only {
        if !list || affected {
            let mut packages = BTreeSet::new();
            for case in selected {
                let path = test_directory(&root, &case_location(case))?;
                if packages.insert(path.clone()) {
                    crate::package_commands::prepare_package(&path, target, false)?;
                }
            }
        }
        return Ok(ExitCode::SUCCESS);
    }
    if list && !affected {
        for case in selected {
            if paths {
                let relative = case_location(case);
                test_directory(&root, &relative)?;
                if let Some(overlay) = case.overlay {
                    test_directory(&root, Path::new(overlay))?;
                }
                println!("{}", relative.display());
            } else {
                println!("{}\t{}", case.name, case.expectation.name());
            }
        }
        return Ok(ExitCode::SUCCESS);
    }

    let names: BTreeSet<_> = cases.iter().map(|case| case.name).collect();
    if affected && names.len() != cases.len() {
        return Err("--affected requires distinct test case names".into());
    }
    let baseline_path = root
        .join("build")
        .join(target.name())
        .join(".test-baseline");
    let image = requested
        .is_empty()
        .then(image_identity::running_image_identity)
        .flatten();
    let record = !affected && requested.is_empty() && names.len() == cases.len() && image.is_some();
    let baseline = if affected {
        previous_baseline(&baseline_path, image)
    } else {
        BTreeMap::new()
    };
    let mut current = String::new();
    let mut selection_count = 0;
    let mut unchanged_count = 0;
    let mut failed = false;
    let mut package_work = PackageWork::default();
    let mut proof_session = ProofSession::default();
    for case in selected {
        let capture = record
            || affected
            || case.overlay.is_some()
            || matches!(case.expectation, Expectation::TrackedRun(_));
        let (input, prepared) = match prepare_case(&root, case, capture, target) {
            Ok(prepared) => prepared,
            Err(error) => {
                selection_count += 1;
                failed = true;
                eprintln!("test {} failed: {error}", case.name);
                continue;
            }
        };
        let key = prepared.as_ref().and_then(|inputs| inputs.key);
        let decision = if affected {
            let decision = Decision::choose(key, baseline.get(case.name).map(|(_, key)| key));
            if list {
                println!(
                    "{}\t{}\t{}",
                    case.name,
                    case.expectation.name(),
                    decision.name()
                );
            } else {
                decision.report(case.name);
            }
            decision
        } else {
            eprintln!("test {}", case.name);
            Decision::New
        };
        if decision == Decision::Unchanged {
            unchanged_count += 1;
            continue;
        }
        selection_count += 1;
        if list {
            continue;
        }
        if let Err(error) = run_case(
            input,
            case,
            target,
            &mut package_work,
            &mut proof_session,
            prepared,
        ) {
            failed = true;
            eprintln!("test {} failed: {error}", case.name);
        } else if record {
            match key {
                Some(key) => writeln!(current, "{} {key}", case.name).unwrap(),
                None => writeln!(current, "{} -", case.name).unwrap(),
            }
        }
    }
    if affected {
        let mut removed: Vec<_> = baseline
            .iter()
            .filter(|(name, _)| !names.contains(name.as_str()))
            .collect();
        removed.sort_unstable_by_key(|(_, (position, _))| *position);
        for (name, _) in &removed {
            if list {
                println!("{name}\t-\tremoved");
            } else {
                eprintln!("test {name} removed");
            }
        }
        eprintln!(
            "affected: {selection_count} selected, {unchanged_count} unchanged, {} removed",
            removed.len()
        );
    }
    if !failed
        && record
        && let Some(image) = image
    {
        let wire = format!("{BASELINE_HEADER} {}\n{current}", hex(&image));
        if let Err(error) = native::atomic_write(&baseline_path, wire.as_bytes()) {
            eprintln!("truss: warning: could not save test baseline: {error}");
        }
    }
    Ok(if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    })
}

fn parse_manifest(manifest: &str) -> Result<Vec<Case<'_>>, String> {
    let mut cases = Vec::new();
    let mut extended = false;
    for line in manifest.lines().filter(|line| !line.is_empty()) {
        let mut fields = line.split(' ').peekable();
        let name = fields
            .next()
            .filter(|name| valid_name(name))
            .ok_or(MANIFEST_ERROR)?;
        let location = optional_directory(&mut fields, "at")?;
        let overlay = optional_directory(&mut fields, "with")?;
        extended |= location.is_some() || overlay.is_some();
        let expectation = match fields.next() {
            None => Expectation::Run,
            Some(kind) => {
                extended = true;
                match kind {
                    "run" => match fields.next() {
                        None => Expectation::Run,
                        Some("tracked") => {
                            let paths: Vec<_> = fields.by_ref().collect();
                            if !paths.iter().all(|path| valid_fixture_path(path)) {
                                return Err(MANIFEST_ERROR.into());
                            }
                            Expectation::TrackedRun(paths)
                        }
                        _ => return Err(MANIFEST_ERROR.into()),
                    },
                    "check" => Expectation::Check,
                    "replay" => Expectation::Replay,
                    "reject" => Expectation::Reject(
                        fields
                            .next()
                            .filter(|code| valid_rejection_code(code))
                            .ok_or(MANIFEST_ERROR)?,
                    ),
                    _ => return Err(MANIFEST_ERROR.into()),
                }
            }
        };
        if fields.next().is_some() {
            return Err(MANIFEST_ERROR.into());
        }
        cases.push(Case {
            name,
            line,
            location,
            overlay,
            expectation,
        });
    }
    if cases.is_empty() {
        return Err(MANIFEST_ERROR.into());
    }
    if extended {
        let mut names = BTreeSet::new();
        for case in &cases {
            if !names.insert(case.name) {
                return Err(format!("duplicate test case: {}", case.name));
            }
        }
    }
    Ok(cases)
}

fn optional_directory<'a>(
    fields: &mut std::iter::Peekable<impl Iterator<Item = &'a str>>,
    keyword: &str,
) -> Result<Option<&'a str>, String> {
    if fields.peek().copied() != Some(keyword) {
        return Ok(None);
    }
    fields.next();
    fields
        .next()
        .filter(|path| *path == "." || valid_fixture_path(path))
        .map(Some)
        .ok_or_else(|| MANIFEST_ERROR.into())
}

fn valid_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_'))
}

fn valid_fixture_path(path: &str) -> bool {
    path.split('/').all(|part| {
        !matches!(part, "" | "." | "..")
            && part
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_' | b'.'))
    })
}

fn valid_rejection_code(code: &str) -> bool {
    code.strip_prefix("source.")
        .or_else(|| code.strip_prefix("proof."))
        .is_some_and(|suffix| {
            !suffix.is_empty()
                && suffix
                    .bytes()
                    .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'-')
        })
}

fn require_directory(path: &Path) -> Result<(), String> {
    let metadata =
        fs::symlink_metadata(path).map_err(|error| format!("{}: {error}", path.display()))?;
    if metadata.is_dir() {
        Ok(())
    } else {
        Err(format!("{} is not a test directory", path.display()))
    }
}

fn test_directory(root: &Path, relative: &Path) -> Result<PathBuf, String> {
    let mut path = root.to_owned();
    for component in relative.components() {
        if let std::path::Component::Normal(name) = component {
            path.push(name);
            require_directory(&path)?;
        }
    }
    Ok(path)
}

fn prepare_case(
    root: &Path,
    case: &Case<'_>,
    capture: bool,
    target: Target,
) -> Result<(PathBuf, Option<CheckedCase>), String> {
    let path = test_directory(root, &case_location(case))?;
    crate::package_commands::prepare_package(&path, target, false)?;
    let overlay = case
        .overlay
        .map(|source| test_directory(root, Path::new(source)))
        .transpose()?;
    let prepared = capture
        .then(|| CheckedCase::read(&path, case, overlay.as_deref(), target))
        .transpose()?;
    Ok((path, prepared))
}

fn case_location(case: &Case<'_>) -> PathBuf {
    case.location
        .map_or_else(|| Path::new("tests").join(case.name), PathBuf::from)
}

fn regular_bytes(path: &Path) -> Result<Vec<u8>, String> {
    let metadata =
        fs::symlink_metadata(path).map_err(|error| format!("{}: {error}", path.display()))?;
    if !metadata.is_file() {
        return Err(format!("{} is not a regular file", path.display()));
    }
    artifact::read_bytes(path)
}

fn fixture_digest(root: &Path, paths: &[&str]) -> Result<Digest, String> {
    let mut digests = Vec::new();
    for path in paths {
        let mut resolved = root.to_owned();
        let mut parts = path.split('/').peekable();
        while let Some(part) = parts.next() {
            resolved.push(part);
            if parts.peek().is_some() {
                require_directory(&resolved)?;
            }
        }
        digests.extend_from_slice(sha256(&regular_bytes(&resolved)?).as_bytes());
    }
    Ok(sha256(&digests))
}

struct CheckedCase {
    inputs: Inputs,
    sources: CheckedSources,
    receipt: Option<Vec<u8>>,
    fixtures: Option<Digest>,
    key: Option<Digest>,
}

impl CheckedCase {
    fn read(
        path: &Path,
        case: &Case<'_>,
        overlay: Option<&Path>,
        target: Target,
    ) -> Result<Self, String> {
        let inputs = Inputs::resolve_with_overrides(path, &[], target)?;
        let sources = inputs.checked_test_sources(overlay)?;
        let fixtures = match &case.expectation {
            Expectation::TrackedRun(paths) => Some(fixture_digest(&inputs.root, paths)?),
            _ => None,
        };
        let receipt = if matches!(case.expectation, Expectation::Replay) {
            let path = crate::package_build_directory(&inputs).join(".proof-cache");
            Some(regular_bytes(&path)?)
        } else {
            None
        };
        let key = if matches!(case.expectation, Expectation::Run) {
            None
        } else {
            let extras = fixtures
                .or_else(|| receipt.as_deref().map(sha256))
                .unwrap_or(Digest::from_bytes([0; 32]));
            let fingerprints = [
                sha256(case.line.as_bytes()),
                sources.lock_id,
                sources.source_id,
                extras,
            ];
            let mut bytes = [0; 128];
            for (target, fingerprint) in bytes.as_chunks_mut::<32>().0.iter_mut().zip(fingerprints)
            {
                target.copy_from_slice(fingerprint.as_bytes());
            }
            Some(sha256(&bytes))
        };
        Ok(Self {
            inputs,
            sources,
            receipt,
            fixtures,
            key,
        })
    }
}

type Baseline = BTreeMap<String, (usize, Option<Digest>)>;

fn previous_baseline(path: &Path, image: Option<[u8; 16]>) -> Baseline {
    let Some(image) = image else {
        eprintln!(
            "truss: running compiler identity unavailable; selecting the complete test suite"
        );
        return Baseline::new();
    };
    let Ok(bytes) = regular_bytes(path) else {
        eprintln!("truss: test baseline unavailable; selecting the complete test suite");
        return Baseline::new();
    };
    match parse_baseline(&bytes, image) {
        Ok(baseline) => baseline,
        Err(reason) => {
            eprintln!("truss: {reason}; selecting the complete test suite");
            Baseline::new()
        }
    }
}

fn parse_baseline(bytes: &[u8], image: [u8; 16]) -> Result<Baseline, &'static str> {
    let invalid = "invalid test baseline";
    let baseline = std::str::from_utf8(bytes).map_err(|_| invalid)?;
    if !baseline.ends_with('\n') {
        return Err(invalid);
    }
    let mut lines = baseline.split_terminator('\n');
    let (version, uuid) = lines
        .next()
        .and_then(|line| line.split_once(' '))
        .ok_or(invalid)?;
    if version != BASELINE_HEADER {
        return Err("incompatible test baseline");
    }
    if uuid != hex(&image) {
        return Err("test baseline compiler changed");
    }
    let mut result = Baseline::new();
    for (position, line) in lines.enumerate() {
        let (name, key) = line.split_once(' ').ok_or(invalid)?;
        if !valid_name(name) {
            return Err(invalid);
        }
        let key = if key == "-" {
            None
        } else {
            Some(parse_digest(key).ok_or(invalid)?)
        };
        if result.insert(name.to_owned(), (position, key)).is_some() {
            return Err(invalid);
        }
    }
    if result.is_empty() {
        Err(invalid)
    } else {
        Ok(result)
    }
}

fn parse_digest(input: &str) -> Option<Digest> {
    fn hex_value(byte: u8) -> Option<u8> {
        match byte {
            b'0'..=b'9' => Some(byte - b'0'),
            b'a'..=b'f' => Some(byte - b'a' + 10),
            _ => None,
        }
    }
    if input.len() != 64 {
        return None;
    }
    let mut bytes = [0; 32];
    for (byte, pair) in bytes.iter_mut().zip(input.as_bytes().as_chunks::<2>().0) {
        *byte = 16 * hex_value(pair[0])? + hex_value(pair[1])?;
    }
    Some(Digest::from_bytes(bytes))
}

fn hex(bytes: &[u8]) -> String {
    let mut output = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(output, "{byte:02x}").unwrap();
    }
    output
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Decision {
    New,
    Changed,
    Dynamic,
    Unchanged,
}

impl Decision {
    fn choose(current: Option<Digest>, prior: Option<&Option<Digest>>) -> Self {
        match (current, prior) {
            (None, _) => Self::Dynamic,
            (Some(_), None) => Self::New,
            (Some(current), Some(Some(prior))) if current == *prior => Self::Unchanged,
            (Some(_), Some(_)) => Self::Changed,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::New => "new",
            Self::Changed => "changed",
            Self::Dynamic => "dynamic",
            Self::Unchanged => "unchanged",
        }
    }

    fn report(self, name: &str) {
        match self {
            Self::Unchanged => eprintln!("test {name} unchanged"),
            Self::Dynamic => eprintln!("test {name} (dynamic inputs)"),
            _ => eprintln!("test {name} ({})", self.name()),
        }
    }
}

fn run_case(
    input: PathBuf,
    case: &Case<'_>,
    target: Target,
    package_work: &mut PackageWork,
    proof_session: &mut ProofSession,
    prepared: Option<CheckedCase>,
) -> Result<(), String> {
    let action = if matches!(
        case.expectation,
        Expectation::Run | Expectation::TrackedRun(_)
    ) {
        Action::TestRun
    } else {
        Action::Check
    };
    let mut options = Options::parse(
        action,
        [
            input.into_os_string(),
            "--target".into(),
            target.name().into(),
        ]
        .into_iter(),
    )?;
    options.replay_only = matches!(case.expectation, Expectation::Replay);
    let session = (!options.replay_only && !matches!(case.expectation, Expectation::Reject(_)))
        .then_some(proof_session);
    let result = if let Some(CheckedCase {
        inputs,
        sources,
        receipt,
        fixtures,
        ..
    }) = prepared
    {
        let loaded = inputs.load_sources(sources, Some(package_work))?;
        let result =
            compile_loaded_package(options, &inputs, &loaded, receipt.as_deref(), None, session);
        if let (Some(before), Expectation::TrackedRun(paths)) = (fixtures, &case.expectation)
            && matches!(result, Ok(status) if status == ExitCode::SUCCESS)
            && fixture_digest(&inputs.root, paths)? != before
        {
            return Err("tracked fixture inputs changed during the test".into());
        }
        result
    } else {
        compile_package(options, Some(package_work), None, session)
    };
    match (&case.expectation, result) {
        (Expectation::Reject(expected), Err(CompileError::Source(diagnostic))) => {
            let actual = diagnostic.code_name();
            if diagnostic.is_source_rejection() && actual == *expected {
                Ok(())
            } else {
                Err(format!(
                    "expected rejection {expected}, got {actual}: {diagnostic}"
                ))
            }
        }
        (Expectation::Reject(expected), Ok(_)) => Err(format!(
            "expected rejection {expected}, but source was accepted"
        )),
        (_, Ok(status)) if status == ExitCode::SUCCESS => Ok(()),
        (_, Ok(_)) => Err("program exited unsuccessfully".into()),
        (_, Err(error)) => Err(error.into()),
    }
}
