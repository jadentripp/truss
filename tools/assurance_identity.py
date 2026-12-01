"""Identity of the checkout and deterministic Truss installation."""

import hashlib
import os
from pathlib import Path
import stat
import subprocess


DARWIN_TARGET = "aarch64-apple-darwin"
TOOLS = ("truss-bootstrap", "truss")


def installed_target(root):
    marker = root / "share/truss/TARGET"
    if not marker.exists():
        return DARWIN_TARGET
    target = marker.read_text().strip()
    if target not in (
        DARWIN_TARGET, "aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu", "x86_64-apple-darwin",
    ):
        raise ValueError(f"{marker}: unsupported installed target {target!r}")
    return target


def sha256_file(path):
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def git_command(*args):
    result = subprocess.run(("git", *args), capture_output=True, timeout=120, check=False)
    if result.returncode != 0:
        raise ValueError(f"git exited {result.returncode}: {result.stderr.decode(errors='replace').strip()}")
    return result.stdout.decode()


def checkout(repo):
    top = Path(git_command("-C", repo, "rev-parse", "--show-toplevel").strip()).resolve()
    if repo != top:
        raise ValueError(f"{repo} is not the checkout root")
    revision = git_command("-C", repo, "rev-parse", "--verify", "HEAD").strip()
    changes = git_command("--no-optional-locks", "-C", repo, "status", "--porcelain=v1", "--untracked-files=normal")
    return {"revision": revision, "state": "dirty" if changes else "clean"}


def payload_digest(root):
    """Hash the installed payload tree, including file types and modes."""
    mode = root.lstat().st_mode
    if not stat.S_ISDIR(mode):
        raise ValueError(f"invalid installed payload directory {root}")
    digest = hashlib.sha256(mode.to_bytes(4, "little"))

    def raise_walk_error(error):
        raise error

    for parent, directories, files in os.walk(root, onerror=raise_walk_error):
        directories.sort()
        for name in sorted(directories + files):
            path = Path(parent) / name
            relative = path.relative_to(root)
            mode = path.lstat().st_mode
            name_bytes = os.fsencode(relative)
            digest.update(len(name_bytes).to_bytes(8, "little"))
            digest.update(name_bytes)
            digest.update(mode.to_bytes(4, "little"))
            if stat.S_ISREG(mode):
                digest.update(bytes.fromhex(sha256_file(path)))
            elif not stat.S_ISDIR(mode):
                raise ValueError(f"invalid installed payload entry {relative}")
    return digest.hexdigest()


def installation(root):
    tools = {}
    for tool in TOOLS:
        path = root / "bin" / tool
        if not path.is_file() or not os.access(path, os.X_OK):
            raise ValueError(f"missing installed executable {path}")
        tools[tool] = sha256_file(path)
    return {"tools_sha256": tools, "payload_sha256": payload_digest(root / "share/truss")}
