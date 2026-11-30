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
    /// Darwin targets bind host operations through the dynamic loader.
    pub(crate) const fn is_darwin(self) -> bool {
        matches!(self, Self::DarwinArm64 | Self::DarwinAmd64)
    }

    pub(crate) const ALL: [Self; 4] =
        [Self::DarwinArm64, Self::LinuxArm64, Self::LinuxAmd64, Self::DarwinAmd64];

    /// The target whose provider variant also serves this target when a
    /// release does not list it. Both Apple architectures share the Darwin
    /// host interface, structure layouts, and constants that a variant uses.
    pub(crate) const fn variant_fallback(self) -> Option<Self> {
        match self {
            Self::DarwinAmd64 => Some(Self::DarwinArm64),
            _ => None,
        }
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
