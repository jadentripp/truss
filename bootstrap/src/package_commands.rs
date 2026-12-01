// Copyright Bret Taylor

use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs, io,
    path::{Path, PathBuf},
};

use crate::{
    native::{Stage, atomic_write},
    package::{self, Coordinate, Inputs},
    package_acquisition::{ACQUISITION_LOCK, Acquisition, ReleasePin, ResolvedAcquisition},
    parser::{SourceTokenKind, parse_package, source_tokens},
    syntax::Package,
    target::Target,
};

mod transaction;

const MANIFEST: &str = "package.truss";
const LOCK: &str = "package.lock";
type Versions = BTreeMap<Coordinate, String>;

pub(crate) fn coordinate(value: &str) -> Result<Coordinate, String> {
    let (id, version) = value
        .rsplit_once('@')
        .ok_or_else(|| format!("expected a package coordinate id@version, got {value:?}"))?;
    if !id
        .split('/')
        .all(|part| package::valid_component(part, false))
        || !package::valid_component(version, true)
    {
        return Err(format!("invalid package coordinate {value:?}"));
    }
    Ok((id.into(), version.into()))
}

pub(crate) fn fetch(args: &[OsString]) -> Result<(), String> {
    const USAGE: &str =
        "expected truss fetch [--locked] [--offline] [--target <target>] [package ...]";
    let mut locked = false;
    let mut offline = false;
    let mut target = None;
    let mut roots = Vec::new();
    let mut arguments = args.iter();
    while let Some(argument) = arguments.next() {
        match argument.to_str() {
            Some("--locked") if !locked => locked = true,
            Some("--offline") if !offline => offline = true,
            Some("--target") if target.is_none() => {
                target = Some(
                    arguments
                        .next()
                        .and_then(|name| Target::parse(name))
                        .ok_or(USAGE)?,
                );
            }
            Some("--") => {
                roots.extend(arguments.map(Path::new));
                break;
            }
            _ if argument.as_encoded_bytes().starts_with(b"-") => return Err(USAGE.into()),
            _ => roots.push(Path::new(argument)),
        }
    }
    if roots.is_empty() {
        roots.push(Path::new("."));
    }
    for root in roots {
        transaction::require_complete(root)?;
        let mut acquisition = Acquisition::open(root)?;
        if locked {
            acquisition.fetch_locked_target(target.unwrap_or_else(Target::installed), offline)?;
        } else {
            acquisition.stage_bundled(target.unwrap_or_else(Target::installed))?;
        }
    }
    Ok(())
}

pub(crate) fn prepare_package(root: &Path, target: Target, allow_git: bool) -> Result<(), String> {
    transaction::require_complete(root)?;
    if root.join(target.lock_name(false)).is_file() && !package::in_workspace(root) {
        let mut acquisition = Acquisition::open(root)?;
        if allow_git && has_any_source_lock(root)? {
            return acquisition.fetch_locked_target(target, false);
        }
        acquisition.stage_bundled_locked(target)?;
    }
    Ok(())
}

fn has_source_lock(root: &Path, target: Target) -> Result<bool, String> {
    let path = root.join(target.sources_lock_name());
    match path.symlink_metadata() {
        Ok(metadata) if metadata.is_file() => Ok(true),
        Ok(_) => Err(format!("{}: expected a regular file", path.display())),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(format!("{}: {error}", path.display())),
    }
}

fn has_any_source_lock(root: &Path) -> Result<bool, String> {
    for target in Target::ALL {
        if has_source_lock(root, target)? {
            return Ok(true);
        }
    }
    Ok(false)
}

pub(crate) fn lock(
    root: &Path,
    offline: bool,
    overrides: &[(Coordinate, PathBuf)],
    target: Target,
) -> Result<(), String> {
    let _guard = guard(root)?;
    transaction::recover(root)?;
    let standalone = overrides.is_empty() && !package::in_workspace(root);
    let has_exact_lock = has_source_lock(root, target)?;
    if standalone && !offline {
        let manifest = package::read_selected_manifest(root, target)?.package;
        let needs_first_party_fetch = direct_coordinates(&manifest).iter().any(|(id, version)| {
            id.starts_with("truss/") && !root.join("packages").join(id).join(version).is_dir()
        });
        if !manifest.sources.is_empty() || has_exact_lock || needs_first_party_fetch {
            let mut acquisition = Acquisition::open(root)?;
            let retained = acquisition.retained_pins_for(target)?;
            let result = acquisition.resolve(&retained, target)?;
            if has_exact_lock || !result.pins.is_empty() {
                return publish(root, target, None, &result);
            }
            return atomic_write(&root.join(target.lock_name(false)), result.lock.as_bytes());
        }
    }
    if standalone {
        Acquisition::open(root)?.stage_bundled(target)?;
    }
    let inputs = Inputs::resolve_with_overrides(root, overrides, target)?;
    if !inputs.is_development() {
        if has_exact_lock {
            let result = Acquisition::open(root)?.rebind_offline(inputs.lock, target)?;
            return publish(root, target, None, &result);
        }
        if has_any_source_lock(root)? {
            Acquisition::open(root)?.check_target_git_pins(target, &inputs.lock)?;
        }
    }
    atomic_write(&inputs.workspace_lock_path(), inputs.lock.as_bytes())
}

pub(crate) fn outdated(args: &[OsString]) -> Result<(), String> {
    let root = match args {
        [] => Path::new("."),
        [flag, path] if flag == "--package" => Path::new(path),
        _ => return Err("expected truss outdated [--package <path>]".into()),
    };
    transaction::require_complete(root)?;
    let mut acquisition = Acquisition::open(root)?;
    let pins = acquisition.locked_pins()?;
    let graph = read_text(&root.join(LOCK))?;
    println!("PACKAGE CURRENT PATCH MINOR MAJOR REQUIRED BY");
    for ((id, version), pin) in pins {
        let Some(current) = Version::parse(&version) else {
            continue;
        };
        let candidates = releases(&mut acquisition, &id, &pin.repository)?;
        let mut patch = "-";
        let mut minor = "-";
        let mut major = "-";
        for (release, number) in &candidates {
            if *number <= current {
                continue;
            }
            if number.major != current.major {
                major = release;
            } else if number.minor != current.minor {
                minor = release;
            } else {
                patch = release;
            }
        }
        let owners = required_by(&graph, &id, &version).join(", ");
        println!("{id} {version} {patch} {minor} {major} {owners}");
    }
    Ok(())
}

fn required_by(lock: &str, id: &str, version: &str) -> Vec<String> {
    let mut owners = BTreeSet::new();
    for line in lock.lines() {
        let fields: Vec<_> = line.split_whitespace().collect();
        match fields.as_slice() {
            [
                "contract" | "provider" | "implemented-contract",
                _,
                package,
                release,
                ..,
            ] if *package == id && *release == version => {
                owners.insert("root".to_owned());
            }
            [
                "dependency",
                owner,
                owner_version,
                _,
                _,
                package,
                release,
                ..,
            ] if *package == id && *release == version => {
                owners.insert(format!("{owner}@{owner_version}"));
            }
            _ => {}
        }
    }
    owners.into_iter().collect()
}

struct UpdateOptions {
    root: PathBuf,
    selected: BTreeMap<String, Option<String>>,
    patch: bool,
    dry_run: bool,
}

impl UpdateOptions {
    fn parse(args: &[OsString]) -> Result<Self, String> {
        let mut root = None;
        let mut selected = BTreeMap::new();
        let mut patch = false;
        let mut dry_run = false;
        let mut args = args.iter();
        while let Some(argument) = args.next() {
            let value = argument
                .to_str()
                .ok_or("expected a UTF-8 update argument")?;
            match value {
                "--package" if root.is_none() => {
                    root = Some(PathBuf::from(
                        args.next().ok_or("--package requires a path")?,
                    ));
                }
                "--patch" if !patch => patch = true,
                "--dry-run" if !dry_run => dry_run = true,
                flag if flag.starts_with('-') => {
                    return Err(format!("invalid update option {flag}"));
                }
                selector => {
                    let (id, version) = if selector.contains('@') {
                        let (id, version) = coordinate(selector)?;
                        (id, Some(version))
                    } else {
                        (selector.to_owned(), None)
                    };
                    if selected.insert(id.clone(), version).is_some() {
                        return Err(format!("select {id} only once"));
                    }
                }
            }
        }
        if patch && selected.values().any(Option::is_some) {
            return Err("use either --patch or an exact update version".into());
        }
        Ok(Self {
            root: root.unwrap_or_else(|| PathBuf::from(".")),
            selected,
            patch,
            dry_run,
        })
    }
}

pub(crate) fn update(
    args: &[OsString],
    verify: impl Fn(&Path) -> Result<(), String>,
) -> Result<(), String> {
    let options = UpdateOptions::parse(args)?;
    let root = &options.root;
    let _guard = guard(root)?;
    transaction::recover(root)?;
    let (manifest, original) = read_manifest(root)?;
    let direct = direct_coordinates(&manifest);
    let mut acquisition = Acquisition::open(root)?;
    let retained = acquisition.locked_pins()?;
    let requested = updates(&options, &direct, &retained, &mut acquisition)?;
    if requested.is_empty() {
        println!("Dependencies are current.");
        return Ok(());
    }

    let scratch = Stage::near(&std::env::temp_dir().join("truss-package-update"))?;
    for (path, source) in package::source_snapshot(root)?.sources {
        atomic_write(&scratch.path().join(path), source.as_bytes())?;
    }
    let mut candidate_acquisition = Acquisition::open(scratch.path())?.with_source_root(root)?;
    let mut try_candidate = |changes: &Versions| -> Result<(String, ResolvedAcquisition), String> {
        let manifest = replace_versions(&original, changes)?;
        atomic_write(&scratch.path().join(MANIFEST), manifest.as_bytes())?;
        let resolved = candidate_acquisition.resolve(&retained, Target::installed())?;
        publish(scratch.path(), Target::installed(), None, &resolved)?;
        verify(scratch.path())?;
        Ok((manifest, resolved))
    };

    let (changes, (manifest, resolved)) = match try_candidate(&requested) {
        Ok(candidate) => (requested, candidate),
        Err(error) if options.selected.is_empty() => {
            eprintln!("Together these upgrades were blocked: {error}");
            let mut accepted = Versions::new();
            let mut candidate = None;
            for group in update_groups(&manifest, &requested) {
                let mut proposed = accepted.clone();
                proposed.extend(group.clone());
                match try_candidate(&proposed) {
                    Ok(valid) => {
                        accepted = proposed;
                        candidate = Some(valid);
                    }
                    Err(error) => {
                        for ((id, old), new) in group {
                            eprintln!("Held {id}@{old} (available {new}): {error}");
                        }
                    }
                }
            }
            let Some(candidate) = candidate else {
                return Ok(());
            };
            (accepted, candidate)
        }
        Err(error) => return Err(format!("dependency update rejected: {error}")),
    };

    for ((id, old), new) in &changes {
        println!("{id} {old} -> {new}");
    }
    for (id, version) in resolved.pins.keys() {
        if !retained.contains_key(&(id.clone(), version.clone()))
            && !changes
                .iter()
                .any(|((changed, _), release)| changed == id && release == version)
        {
            println!("dependency {id}@{version}");
        }
    }
    if options.dry_run {
        return Ok(());
    }
    if read_text(&root.join(MANIFEST))? != original {
        return Err("package.truss changed during the update; retry with the new manifest".into());
    }
    acquisition.fetch_pair(&resolved.lock, &resolved.acquisition_lock)?;
    publish(root, Target::installed(), Some(&manifest), &resolved)
}

fn updates(
    options: &UpdateOptions,
    direct: &BTreeSet<Coordinate>,
    pins: &BTreeMap<Coordinate, ReleasePin>,
    acquisition: &mut Acquisition,
) -> Result<Versions, String> {
    for (id, exact) in &options.selected {
        let matches = direct.iter().filter(|(package, _)| package == id).count();
        if matches == 0 {
            return Err(format!("{id} is not a direct release dependency"));
        }
        if matches > 1 && exact.is_some() {
            return Err(format!(
                "{id} has several direct versions; select the edge in {MANIFEST}"
            ));
        }
    }
    let mut changes = Versions::new();
    for dependency @ (id, old) in direct {
        let exact = options.selected.get(id);
        if !options.selected.is_empty() && exact.is_none() {
            continue;
        }
        let Some(pin) = pins.get(dependency) else {
            if exact.is_some() {
                return Err(format!("missing acquisition pin for {id}@{old}"));
            }
            continue;
        };
        let release = match exact.and_then(Option::as_ref) {
            Some(release) => Some(release.clone()),
            None => latest_update(acquisition, id, old, &pin.repository, options.patch)?,
        };
        let Some(release) = release else {
            continue;
        };
        if &release != old {
            changes.insert(dependency.clone(), release);
        }
    }
    Ok(changes)
}

fn latest_update(
    acquisition: &mut Acquisition,
    id: &str,
    old: &str,
    repository: &str,
    patch: bool,
) -> Result<Option<String>, String> {
    let Some(current) = Version::parse(old) else {
        return Ok(None);
    };
    Ok(releases(acquisition, id, repository)?
        .into_iter()
        .rev()
        .find(|(_, number)| {
            *number > current
                && number.major == current.major
                && (!(patch || current.major == 0) || number.minor == current.minor)
        })
        .map(|(release, _)| release))
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Version {
    major: u64,
    minor: u64,
    patch: u64,
    stable: bool,
}

impl Version {
    fn parse(value: &str) -> Option<Self> {
        fn number(value: &str) -> Option<u64> {
            if (value.len() > 1 && value.starts_with('0'))
                || !value.bytes().all(|c| c.is_ascii_digit())
            {
                return None;
            }
            value.parse().ok()
        }
        fn identifiers(value: &str, prerelease: bool) -> bool {
            value.split('.').all(|identifier| {
                !identifier.is_empty()
                    && identifier
                        .bytes()
                        .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-')
                    && !(prerelease
                        && identifier.len() > 1
                        && identifier.starts_with('0')
                        && identifier.bytes().all(|byte| byte.is_ascii_digit()))
            })
        }
        let mut version = value;
        if let Some((prefix, build)) = value.split_once('+') {
            if !identifiers(build, false) {
                return None;
            }
            version = prefix;
        }
        let (core, stable) = if let Some((core, prerelease)) = version.split_once('-') {
            if !identifiers(prerelease, true) {
                return None;
            }
            (core, false)
        } else {
            (version, true)
        };
        let mut fields = core.split('.');
        let major = number(fields.next()?)?;
        let minor = number(fields.next()?)?;
        let patch = number(fields.next()?)?;
        fields.next().is_none().then_some(Self {
            major,
            minor,
            patch,
            stable,
        })
    }
}

fn releases(
    acquisition: &mut Acquisition,
    id: &str,
    repository: &str,
) -> Result<Vec<(String, Version)>, String> {
    let mut releases: Vec<_> = acquisition
        .available_versions(id, repository)?
        .into_iter()
        .filter_map(|release| {
            Version::parse(&release)
                .filter(|number| number.stable)
                .map(|number| (release, number))
        })
        .collect();
    releases.sort_by(|(first, a), (second, b)| a.cmp(b).then_with(|| first.cmp(second)));
    Ok(releases)
}

fn update_groups(manifest: &Package, updates: &Versions) -> Vec<Versions> {
    let mut grouped = BTreeMap::<&str, Versions>::new();
    for dependency in manifest.requirements.iter().chain(&manifest.bindings) {
        let key = (dependency.package.clone(), dependency.version.clone());
        if let Some(release) = updates.get(&key) {
            grouped
                .entry(&dependency.contract)
                .or_default()
                .insert(key, release.clone());
        }
    }
    let mut groups = Vec::<Versions>::new();
    for mut group in grouped.into_values() {
        let mut index = 0;
        while index < groups.len() {
            if groups[index]
                .keys()
                .any(|package| group.contains_key(package))
            {
                group.extend(groups.remove(index));
            } else {
                index += 1;
            }
        }
        groups.push(group);
    }
    groups
}

fn replace_versions(manifest: &str, updates: &Versions) -> Result<String, String> {
    let tokens: Vec<_> = source_tokens(manifest)?
        .into_iter()
        .filter(|token| {
            !matches!(
                token.kind,
                SourceTokenKind::LineComment | SourceTokenKind::BlockComment
            )
        })
        .collect();
    let mut result = manifest.to_owned();
    for parts in tokens.windows(3).rev() {
        if &manifest[parts[1].bytes.clone()] != "version" {
            continue;
        }
        let id = manifest[parts[0].bytes.clone()].trim_matches('"');
        let version = manifest[parts[2].bytes.clone()].trim_matches('"');
        if let Some(release) = updates.get(&(id.to_owned(), version.to_owned())) {
            result.replace_range(parts[2].bytes.clone(), &format!("\"{release}\""));
        }
    }
    Ok(result)
}

fn direct_coordinates(manifest: &Package) -> BTreeSet<Coordinate> {
    manifest
        .requirements
        .iter()
        .chain(&manifest.bindings)
        .filter(|dependency| dependency.path.is_none())
        .map(|dependency| (dependency.package.clone(), dependency.version.clone()))
        .collect()
}

fn read_manifest(root: &Path) -> Result<(Package, String), String> {
    let path = root.join(MANIFEST);
    let original = read_text(&path)?;
    let manifest =
        parse_package(&original).map_err(|error| format!("{}: {error}", path.display()))?;
    Ok((manifest, original))
}

fn read_text(path: &Path) -> Result<String, String> {
    fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))
}

pub(crate) fn guard(root: &Path) -> Result<fs::File, String> {
    let file = fs::File::open(root).map_err(|error| format!("{}: {error}", root.display()))?;
    file.lock()
        .map_err(|error| format!("could not lock {}: {error}", root.display()))?;
    Ok(file)
}

fn publish(
    root: &Path,
    target: Target,
    manifest: Option<&str>,
    result: &ResolvedAcquisition,
) -> Result<(), String> {
    transaction::publish(
        root,
        target,
        [Some(&result.acquisition_lock), Some(&result.lock), manifest],
    )
}
