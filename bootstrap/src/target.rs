// Copyright Bret Taylor

use std::ffi::OsStr;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Target {
    DarwinArm64,
    LinuxArm64,
    LinuxAmd64,
    DarwinAmd64,
}

impl Target {
    pub(crate) const ALL: [Self; 4] =
        [Self::DarwinArm64, Self::LinuxArm64, Self::LinuxAmd64, Self::DarwinAmd64];

    /// The target of a command that names none. An installation for x86-64
    /// macOS records its target beside its payload and selects it, as an
    /// ARM64 macOS installation selects its own. Every other build of the
    /// bootstrap selects ARM64 macOS.
    pub(crate) fn installed() -> Self {
        static INSTALLED: std::sync::OnceLock<Target> = std::sync::OnceLock::new();
        *INSTALLED.get_or_init(|| {
            let recorded = std::env::current_exe().ok().and_then(|executable| {
                let payload = executable.parent()?.parent()?.join("share/truss/TARGET");
                std::fs::read_to_string(payload).ok()
            });
            match recorded.as_deref().map(str::trim_end) {
                Some(name) if name == Self::DarwinAmd64.name() => Self::DarwinAmd64,
                _ => Self::DarwinArm64,
            }
        })
    }

    pub(crate) fn parse(name: &OsStr) -> Option<Self> {
        Self::ALL.into_iter().find(|target| name == target.name())
    }

    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::DarwinArm64 => "aarch64-apple-darwin",
            Self::LinuxArm64 => "aarch64-unknown-linux-gnu",
            Self::LinuxAmd64 => "x86_64-unknown-linux-gnu",
            Self::DarwinAmd64 => "x86_64-apple-darwin",
        }
    }

    pub(crate) const fn lock_name(self, development: bool) -> &'static str {
        match (self, development) {
            (Self::DarwinArm64, false) => "package.lock",
            (Self::DarwinArm64, true) => "package.dev.lock",
            (Self::LinuxArm64, false) => "package.aarch64-unknown-linux-gnu.lock",
            (Self::LinuxArm64, true) => "package.aarch64-unknown-linux-gnu.dev.lock",
            (Self::LinuxAmd64, false) => "package.x86_64-unknown-linux-gnu.lock",
            (Self::LinuxAmd64, true) => "package.x86_64-unknown-linux-gnu.dev.lock",
            (Self::DarwinAmd64, false) => "package.x86_64-apple-darwin.lock",
            (Self::DarwinAmd64, true) => "package.x86_64-apple-darwin.dev.lock",
        }
    }

    pub(crate) const fn sources_lock_name(self) -> &'static str {
        match self {
            Self::DarwinArm64 => "package.sources.lock",
            Self::LinuxArm64 => "package.aarch64-unknown-linux-gnu.sources.lock",
            Self::LinuxAmd64 => "package.x86_64-unknown-linux-gnu.sources.lock",
            Self::DarwinAmd64 => "package.x86_64-apple-darwin.sources.lock",
        }
    }
}
