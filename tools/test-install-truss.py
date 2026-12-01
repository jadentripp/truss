"""Exercise offline install file selection with a miniature source checkout."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from assurance_identity import DARWIN_TARGET, installation, installed_target
import source_distribution


ROOT = Path(__file__).resolve().parents[1]
# The suffix checks that the installer preserves the compiler's reported version.
FIXTURE_VERSION = "1.0.0-fixture"
LINUX_ARM64 = "aarch64-unknown-linux-gnu"
LINUX_AMD64 = "x86_64-unknown-linux-gnu"
DARWIN_AMD64 = "x86_64-apple-darwin"
# Every target but the default names its lock and passes --target.
NAMED_TARGETS = (LINUX_ARM64, LINUX_AMD64, DARWIN_AMD64)
AUTHOR_SKILL = "skills/truss-package-author/SKILL.md"
PUBLISHED_PROOF = Path("library/memory/bytes/package.proof")
FIXTURE_PROOF = b"fixture\x00evidence\xff"
CARGO = """#!/bin/sh
set -eu
while [ "$#" -gt 0 ]; do
    case "$1" in
        --manifest-path)
            workspace=$(/usr/bin/dirname "$2")
            if [ -e "$workspace/bootstrap/src/local-extra.rs" ]; then
                printf 'local Rust sources entered the compiler build\\n' >&2
                exit 1
            fi
            grep -Fxq 'members = ["bootstrap"]' "$workspace/Cargo.toml"
            test -f "$workspace/Cargo.lock"
            test -f "$workspace/bootstrap/src/main.rs"
            test -f "$workspace/verification/fixture.model"
            ;;
        --target-dir)
            target=$2
            ;;
    esac
    shift
done
mkdir -p "$target/release"
cp "$TRUSS_TEST_COMPILER" "$target/release/truss"
"""
COMPILER_PRELUDE = f"""#!/bin/sh
set -eu

copy_release() {{
    package=$1
    id=$2
    root=${{TRUSS_LIBRARY_ROOT:-${{0%/*}}/../share/truss}}
    destination="$package/packages/$id/1.0.0"
    /bin/mkdir -p "${{destination%/*}}"
    /bin/cp -R "$root/library/${{id#truss/}}" "$destination"
}}

fetch_packages() (
    offline=no
    locked=no
    target={DARWIN_TARGET}
    while [ "$#" -gt 0 ]; do
        case "$1" in
            --offline) offline=yes; shift ;;
            --locked) locked=yes; shift ;;
            --target) target=$2; shift 2 ;;
            *) break ;;
        esac
    done
    test "$offline" = yes
    test "$locked" = yes
    test "$#" -gt 0
    case "$target" in
        {DARWIN_TARGET}) lock=package.lock ;;
        {LINUX_ARM64}|{LINUX_AMD64}|{DARWIN_AMD64}) lock=package.$target.lock ;;
        *) exit 2 ;;
    esac
    for package do
        test -f "$package/$lock"
        copy_release "$package" truss/memory/bytes
    done
)
"""
COMPILER = COMPILER_PRELUDE + f"""
case "$1" in
    --version) printf 'truss {FIXTURE_VERSION}\\n' ;;
    fetch) shift; fetch_packages "$@" ;;
    build)
        test -f "$2/packages/truss/memory/bytes/1.0.0/package.proof"
        if [ -e "$2/local-extra.truss" ] ||
           [ -e "$2/packages/truss/memory/bytes/1.0.0/local-extra.truss" ]; then
            printf 'local sources entered the compiler build\\n' >&2
            exit 1
        fi
        if [ "$#" -eq 4 ] && [ "$3" = -o ]; then
            /bin/cp "$0" "$4"
        else
            [ "$#" -eq 2 ]
            /bin/mkdir -p "$2/build/{DARWIN_TARGET}"
            /bin/cp "$0" "$2/build/{DARWIN_TARGET}/truss-compiler"
            printf 'fixture proof receipt\\n' > "$2/build/{DARWIN_TARGET}/.proof-cache"
        fi
        ;;
    check)
        [ "$#" -eq 3 ] && [ "$3" = --replay-only ] &&
            [ -f "$2/build/{DARWIN_TARGET}/.proof-cache" ]
        ;;
    proof)
        [ "$#" -eq 5 ] && [ "$2" = check ] && [ "$4" = --target ] &&
            [ "$5" = {DARWIN_TARGET} ] && [ -f "$3/package.proof" ]
        ;;
    *) exit 2 ;;
esac
"""


UNAME = """#!/bin/sh
host=${TRUSS_TEST_HOST:-Darwin:arm64}
case "$1" in
    -s) printf '%s\\n' "${host%:*}" ;;
    -m) printf '%s\\n' "${host#*:}" ;;
    *) exit 2 ;;
esac
"""

LINUX_COMPILER = COMPILER_PRELUDE + """
tool=${0##*/}
action=$1
case "$action" in
    --version) printf 'truss @VERSION@\\n'; exit 0 ;;
    fetch)
        shift
        fetch_packages "$@"
        if [ -n "${TRUSS_LIBRARY_ROOT:-}" ]; then
            test "$3" = --target
            test "$4" = "$TRUSS_TEST_TARGET"
            for provider in io/files/local memory/regions/system system/process/system; do
                copy_release "$5" "truss/$provider"
            done
            printf '%s %s\\n' "$tool" "$action" >> "$TRUSS_TEST_TRACE"
        fi
        exit 0
        ;;
esac
package=$2
shift 2
case "$action" in
    check) test "$1" = --replay-only; shift ;;
    build) ;;
    *) exit 2 ;;
esac
test "$1" = --target
test "$2" = "$TRUSS_TEST_TARGET"
shift 2
printf '%s %s\\n' "$tool" "$action" >> "$TRUSS_TEST_TRACE"
lock="$package/package.$TRUSS_TEST_TARGET.lock"
output="$package/build/$TRUSS_TEST_TARGET"
case "$TRUSS_TEST_TARGET" in
    *-apple-darwin) variant=macos ;;
    *) variant=linux ;;
esac
for provider in io/files/local memory/regions/system system/process/system; do
    /usr/bin/grep -Fq "\\\"truss/$provider\\\" version \\\"1.0.0\\\"" "$package/package.truss"
    test -f "$package/packages/truss/$provider/1.0.0/$variant/package.truss"
done
test ! -e "$package/package.lock"
case "$tool:$action" in
    truss:build)
        test -f "$lock"
        test "$#" -eq 2
        test "$1" = -o
        /bin/cp "$0" "$2"
        ;;
    truss-c1:build)
        test -f "$lock"
        test "$#" -eq 0
        if [ "${TRUSS_TEST_FAIL:-}" = self-build ]; then
            printf 'fixture self-build rejected the target\\n' >&2
            exit 1
        fi
        /bin/mkdir -p "$output"
        /bin/cp "$0" "$output/truss-compiler"
        printf 'fixture proof receipt\\n' > "$output/.proof-cache"
        ;;
    truss-compiler:check)
        test "$#" -eq 0
        test -f "$output/.proof-cache"
        if [ "${TRUSS_TEST_FAIL:-}" = replay ]; then
            printf 'fixture replay rejected the cache\\n' >&2
            exit 1
        fi
        ;;
    truss-compiler:build)
        test "$#" -eq 2
        test "$1" = -o
        /bin/cp "$0" "$2"
        if [ "${TRUSS_TEST_FAIL:-}" = comparison ]; then
            printf '\\n' >> "$2"
        fi
        ;;
    *) exit 2 ;;
esac
""".replace("@VERSION@", FIXTURE_VERSION)



class InstallTrussTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="truss-test-install-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.tools = self.root / "bin"
        self.tools.mkdir()
        self.compiler = self.root / "fake-truss"
        for path, content in (
            (self.tools / "cargo", CARGO), (self.tools / "uname", UNAME), (self.compiler, COMPILER),
        ):
            path.write_text(content)
            path.chmod(0o755)

    def git(self, source, *args):
        return subprocess.run(
            ["git", "-C", source, *args], check=True, capture_output=True, text=True, timeout=20
        )

    def test_installed_dispatch_defaults_to_the_recorded_linux_target(self):
        install = self.root / "dispatch"
        bin_path = install / "bin"
        payload = install / "share/truss"
        bin_path.mkdir(parents=True)
        payload.mkdir(parents=True)
        wrapper = bin_path / "truss"
        shutil.copyfile(ROOT / "tools/truss-cli.sh", wrapper)
        for executable in (bin_path / "truss-bootstrap", payload / "truss-compiler"):
            executable.write_text('#!/bin/sh\nprintf "%s\\n" "${0##*/}" "$@"\n')
            executable.chmod(0o755)

        def dispatch(*args):
            return subprocess.run(
                ["sh", wrapper, *args], check=True, capture_output=True, text=True, timeout=10
            ).stdout.splitlines()

        marker = payload / "TARGET"
        def prepared(*args):
            return ["truss-bootstrap", "prepare-build", *args, "truss-compiler", *args]

        self.assertEqual(dispatch("check", "pkg"), prepared("check", "pkg"))
        explicit = ("check", "pkg", "--target", "aarch64-apple-darwin")
        for linux in NAMED_TARGETS:
            with self.subTest(target=linux):
                marker.write_text(linux + "\n")
                self.assertEqual(
                    dispatch("lock", "pkg"), ["truss-bootstrap", "lock", "--target", linux, "pkg"],
                )
                self.assertEqual(
                    dispatch("fetch", "--offline", "--locked", "pkg"),
                    ["truss-bootstrap", "fetch", "--offline", "--locked", "pkg"],
                )
                self.assertEqual(dispatch("test", "--affected", "--list"),
                                 prepared("test", "--target", linux, "--affected", "--list"))
                # Only an x86-64 macOS installation selects its target for a proof.
                proof = ("proof", "check", "--target", linux, "pkg") if linux == DARWIN_AMD64 else (
                    "proof", "check", "pkg")
                self.assertEqual(dispatch("proof", "check", "pkg"), prepared(*proof))
                self.assertEqual(dispatch("proof", "--help"), ["truss-compiler", "proof", "--help"])
                self.assertEqual(dispatch("batch", "check", "first", "second"),
                                 prepared("batch", "check", "--target", linux, "first", "second"))
                explicit_batch = ("batch", "build", "first", "--target", DARWIN_TARGET, "second")
                self.assertEqual(dispatch(*explicit_batch), prepared(*explicit_batch))
                self.assertEqual(dispatch("batch", "--help"), ["truss-compiler", "batch", "--help"])
                self.assertEqual(dispatch("check", "--help"), ["truss-compiler", "check", "--help"])
                self.assertEqual(dispatch(*explicit), prepared(*explicit))
                forwarded = ["run", "--target", linux, "pkg", "--", "--target"]
                self.assertEqual(
                    dispatch("run", "pkg", "--", "--target"), prepared(*forwarded),
                )

    def fixture(self, name, *, linux=False):
        source = self.root / name
        files = {
            "LICENSE.md": "Fixture distribution terms.\n",
            AUTHOR_SKILL: (ROOT / AUTHOR_SKILL).read_text(),
            ".gitignore": "**/build/\n**/packages/truss/\nlocal-extra.*\n/bootstrap/target/\n",
            "compiler/package.truss": 'package "truss-compiler" {}\n',
            "compiler/package.lock": "truss-bootstrap-lock-v1\ncontract Bytes truss/memory/bytes 1.0.0\n",
            "compiler/main.truss": "function main() -> UInt8 { 0 }\n",
            "truss.workspace": "package truss/memory/bytes 1.0.0\n",
            "bootstrap/Cargo.toml": '[package]\nname = "truss"\n',
            "bootstrap/Cargo.lock": "version = 4\n",
            "bootstrap/build.rs": "fn main() {}\n",
            "bootstrap/src/main.rs": "fn main() {}\n",
            "verification/fixture.model": "// fixture verification model\n",
            "library/memory/bytes/package.truss": 'package "truss/memory/bytes" {}\n',
            "library/memory/bytes/package.lock": "truss-bootstrap-lock-v1\n",
            "library/memory/bytes/bytes.truss": "// fixture implementation\n",
            "library/memory/bytes/package.tests": "bytes\n",
            "library/memory/bytes/tests/bytes/package.truss": 'package "bytes-fixture" {}\n',
            "library/memory/bytes/tests/bytes/main.truss": "// fixture test\n",
            "library/memory/bytes/tests/check.py": "# Checkout-only reference harness\n",
            "library/network/tls-stream/tests/openssl/check-server.sh": "# Checkout-only TLS peer harness\n",
            "library/memory/bytes/tests/bytes/packages/test/helper/1.0.0/package.truss":
                'package "test/helper" {}\n',
            "library/README.md": "# Standard library fixture\n",
        }
        if linux:
            for target in NAMED_TARGETS:
                files[f"compiler/package.{target}.lock"] = f"truss-bootstrap-lock-v2\ntarget {target}\n"
            bindings = (("Files", "io/files/local"), ("Memory", "memory/regions/system"), ("Process", "system/process/system"))
            manifest = ['package "truss-compiler" {']
            for name, path in bindings:
                manifest.append(f'    bind {name} to provider "truss/{path}" version "1.0.0"')
                files["truss.workspace"] += f"package truss/{path} 1.0.0\n"
                files[f"library/{path}/package.truss"] = (
                    f'package "truss/{path}" {{\n'
                    f'    variant "{LINUX_ARM64}" path "linux"\n'
                    f'    variant "{LINUX_AMD64}" path "linux"\n'
                    f'    variant "{DARWIN_AMD64}" path "macos"\n'
                    '}\n'
                )
                files[f"library/{path}/linux/package.truss"] = f'package "truss/{path}" {{}}\n'
                files[f"library/{path}/macos/package.truss"] = f'package "truss/{path}" {{}}\n'
            files["compiler/package.truss"] = "\n".join([*manifest, "}", ""])
        for relative, contents in files.items():
            path = source / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(contents)
        (source / PUBLISHED_PROOF).write_bytes(FIXTURE_PROOF)
        for relative in ("tools/install-truss.sh", "tools/truss-cli.sh"):
            path = source / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / relative, path)
        self.git(source, "init", "-q", "--template=")
        self.git(source, "add", ".")
        self.git(
            source, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
            "-c", "commit.gpgsign=false", "commit", "-qm", "Installer fixture",
        )
        return source

    def install_environment(self):
        return {
            **os.environ,
            "PATH": os.pathsep.join([str(self.tools), os.environ["PATH"]]),
            "TRUSS_TEST_COMPILER": str(self.compiler),
        }

    def run_install(self, source, destination, arguments, *, umask=0o022, environment=None):
        return subprocess.run(
            ["/bin/sh", source / "tools/install-truss.sh", destination, *arguments],
            cwd=self.root,
            env={**self.install_environment(), **(environment or {})},
            capture_output=True,
            text=True,
            timeout=20,
            umask=umask,
        )

    def install(self, source, name, *, arguments=(FIXTURE_VERSION,), umask=0o022):
        destination = self.root / name
        result = self.run_install(source, destination, arguments, umask=umask)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return destination

    def test_unsupported_hosts_are_rejected_before_staging(self):
        source = self.fixture("Unsupported host checkout")
        for host in ("Darwin:i386", "Linux:riscv64", "FreeBSD:aarch64"):
            with self.subTest(host=host):
                destination = self.root / host.replace(":", "-")
                result = self.run_install(source, destination, (FIXTURE_VERSION,), environment={"TRUSS_TEST_HOST": host})
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertIn(f"unsupported installation host: {host}", result.stderr)
                self.assertFalse(destination.exists())
                self.assertEqual(list(self.root.glob(".truss-install.*")), [])

    def test_linux_install_uses_selected_target_through_self_build_and_fetch(self):
        source = self.fixture("Linux checkout", linux=True)
        self.compiler.write_text(LINUX_COMPILER)
        trace = self.root / "compiler stages"
        for host, target in (
            ("Linux:aarch64", LINUX_ARM64), ("Linux:x86_64", LINUX_AMD64), ("Darwin:x86_64", DARWIN_AMD64),
        ):
            with self.subTest(host=host):
                trace.write_text("")
                destination = self.root / target
                result = self.run_install(
                    source, destination, (FIXTURE_VERSION,), environment={
                        "TRUSS_TEST_HOST": host, "TRUSS_TEST_TARGET": target, "TRUSS_TEST_TRACE": str(trace),
                    },
                )
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertEqual(trace.read_text().splitlines(), [
                    "truss fetch", "truss build", "truss-c1 build", "truss-compiler check", "truss-compiler build",
                ])
                payload = destination / "share/truss"
                self.assertEqual((payload / "TARGET").read_text(), target + "\n")
                compiler = payload / "compiler"
                self.assertEqual(
                    (compiler / f"package.{target}.lock").read_text(),
                    f"truss-bootstrap-lock-v2\ntarget {target}\n",
                )
                self.assertFalse((compiler / "package.lock").exists())
                self.assertTrue((compiler / "build" / target / ".proof-cache").is_file())

                other = LINUX_ARM64 if target == LINUX_AMD64 else LINUX_AMD64
                truss = destination / "bin/truss"
                for name, selected, flags in (
                    ("ordinary", DARWIN_TARGET, ()),
                    ("host", target, ("--target", target)),
                    ("other", other, ("--target", other)),
                ):
                    consumer = self.root / f"{target}-{name}"
                    consumer.mkdir()
                    (consumer / "package.truss").write_text('package "consumer" {}\n')
                    lock = "package.lock" if selected == DARWIN_TARGET else f"package.{selected}.lock"
                    (consumer / lock).write_text(
                        "truss-bootstrap-lock-v2\ncontract Bytes truss/memory/bytes 1.0.0\n",
                    )
                    subprocess.run([truss, "fetch", "--offline", "--locked", *flags, consumer],
                                   check=True, timeout=20)
                    self.assertEqual(
                        (consumer / "packages/truss/memory/bytes/1.0.0/package.proof").read_bytes(),
                        FIXTURE_PROOF,
                    )

    def test_amd64_install_does_not_publish_when_self_host_checks_fail(self):
        source = self.fixture("Incomplete Linux self-hosting", linux=True)
        self.compiler.write_text(LINUX_COMPILER)
        trace = self.root / "failed stage trace"
        stages = ["truss fetch", "truss build", "truss-c1 build", "truss-compiler check", "truss-compiler build"]
        for failure, reached, diagnostic in (
            ("self-build", 3, "fixture self-build rejected"),
            ("replay", 4, "fixture replay rejected"),
            ("comparison", 5, "cmp:"),
        ):
            with self.subTest(failure=failure):
                trace.write_text("")
                destination = self.root / failure
                result = self.run_install(
                    source, destination, (FIXTURE_VERSION,), environment={
                        "TRUSS_TEST_HOST": "Linux:x86_64", "TRUSS_TEST_TARGET": LINUX_AMD64,
                        "TRUSS_TEST_TRACE": str(trace), "TRUSS_TEST_FAIL": failure,
                    },
                )
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(diagnostic, result.stdout + result.stderr)
                self.assertEqual(trace.read_text().splitlines(), stages[:reached])
                self.assertFalse(destination.exists())
                self.assertEqual(list(self.root.glob(".truss-install.*")), [])

    def test_local_artifacts_do_not_change_installed_payload(self):
        clean = self.fixture("pristine checkout")
        used = self.fixture("previously built checkout")
        for relative in (
            "compiler/local-extra.truss",
            f"compiler/build/{DARWIN_TARGET}/truss-compiler",
            "bootstrap/src/local-extra.rs",
            "library/local-extra.truss",
            "library/memory/bytes/local-extra.truss",
            "library/memory/bytes/tests/bytes/build/.proof-cache",
            "library/memory/bytes/tests/bytes/packages/truss/sentinel",
        ):
            path = used / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("local artifact\n")
        (used / "library/README.md").chmod(0o600)

        expected = self.install(clean, "pristine install")
        actual = self.install(used, "previously built install", umask=0o077)
        self.assertEqual(installation(actual), installation(expected))

        payload = actual / "share/truss"
        self.assertEqual({entry.name for entry in (actual / "bin").iterdir()}, {"truss", "truss-bootstrap"})
        self.assertEqual((payload / "LICENSE").read_bytes(), (used / "LICENSE.md").read_bytes())
        self.assertEqual((payload / AUTHOR_SKILL).read_bytes(), (used / AUTHOR_SKILL).read_bytes())
        self.assertEqual((payload / "VERSION").read_text(), f"{FIXTURE_VERSION}\n")
        self.assertEqual((payload / "library/README.md").read_text(), "# Standard library fixture\n")
        self.assertEqual((payload / PUBLISHED_PROOF).read_bytes(), FIXTURE_PROOF)
        self.assertEqual(
            (payload / "library/memory/bytes/tests/bytes/main.truss").read_text(),
            "// fixture test\n",
        )
        self.assertEqual((payload / "library/memory/bytes/package.tests").read_text(), "bytes\n")
        self.assertFalse((payload / "library/memory/bytes/tests/check.py").exists())
        self.assertFalse((payload / "library/network/tls-stream/tests/openssl").exists())
        self.assertTrue(
            (payload / "library/memory/bytes/tests/bytes/packages/test/helper/1.0.0/package.truss").is_file()
        )
        self.assertEqual(
            (payload / f"compiler/build/{DARWIN_TARGET}/.proof-cache").read_text(),
            "fixture proof receipt\n",
        )

        consumer = self.root / "consumer"
        consumer.mkdir()
        (consumer / "package.truss").write_text('package "consumer" {}\n')
        (consumer / "package.lock").write_text("truss-bootstrap-lock-v1\ncontract Bytes truss/memory/bytes 1.0.0\n")
        subprocess.run([actual / "bin/truss", "fetch", "--offline", "--locked", consumer], check=True, timeout=20)
        self.assertEqual(
            (consumer / "packages/truss/memory/bytes/1.0.0/bytes.truss").read_text(),
            "// fixture implementation\n",
        )
        self.assertEqual(
            (consumer / "packages/truss/memory/bytes/1.0.0/package.proof").read_bytes(),
            FIXTURE_PROOF,
        )

    def test_exported_sources_install_without_git_metadata(self):
        checkout = self.fixture("reference checkout")
        archive = self.root / "source.tar"
        self.git(checkout, "archive", "-o", archive, "HEAD")
        exported = self.root / "exported source"
        exported.mkdir()
        subprocess.run(["tar", "-xf", archive, "-C", exported], check=True, timeout=20)
        leftover = exported / "library/memory/bytes/tests/bytes/build/.proof-cache"
        leftover.parent.mkdir()
        leftover.write_text("local test results\n")
        engine_artifact = exported / (
            "library/network/tls-stream/engine/backend/rustls/native/target/release/local-engine"
        )
        engine_artifact.parent.mkdir(parents=True)
        engine_artifact.write_text("local Cargo output\n")
        expected = self.install(checkout, "reference install")
        actual = self.install(exported, "exported install")
        self.assertEqual(installation(actual), installation(expected))
        self.assertEqual(
            (actual / "share/truss" / AUTHOR_SKILL).read_bytes(),
            (exported / AUTHOR_SKILL).read_bytes(),
        )

    def test_source_distribution_rebuilds_with_package_evidence(self):
        for host, target in (
            ("Darwin:arm64", DARWIN_TARGET),
            ("Linux:aarch64", LINUX_ARM64),
            ("Linux:x86_64", LINUX_AMD64),
            ("Darwin:x86_64", DARWIN_AMD64),
        ):
            linux = target != DARWIN_TARGET
            source = self.fixture(f"checkout-{target}", linux=linux)
            self.compiler.write_text(LINUX_COMPILER if linux else COMPILER)
            environment = {
                **self.install_environment(),
                "TRUSS_TEST_HOST": host,
                "TRUSS_TEST_TARGET": target,
                "TRUSS_TEST_TRACE": str(self.root / f"trace-{target}"),
            }
            with patch.dict(os.environ, environment):
                candidate = self.install(source, f"candidate-{target}")
                self.assertEqual(installed_target(candidate), target)
                original = installation(candidate)
                proof = candidate / "share/truss" / PUBLISHED_PROOF
                proof.write_bytes(FIXTURE_PROOF + b"changed")
                self.assertNotEqual(installation(candidate), original)
                proof.write_bytes(FIXTURE_PROOF)
                for archive in (False, True):
                    with self.subTest(target=target, archive=archive):
                        work = self.root / f"distribution-{target}-{archive}"
                        work.mkdir()
                        source_distribution.check_distribution(
                            source.resolve(), candidate.resolve(), work.resolve(), include_archive=archive,
                        )
                        files = {"source-distribution.json"}
                        if archive:
                            files.add("truss-source.tar")
                        self.assertEqual({path.name for path in work.iterdir()}, files)
                        report = json.loads((work / "source-distribution.json").read_text())
                        self.assertEqual(report["installation"], original)
                        self.assertEqual("archive_sha256" in report, archive)

    def test_library_replay_requires_each_package_evidence_file(self):
        source = self.fixture("replay checkout")
        install = self.install(source, "replay install")
        (install / "share/truss/TARGET").write_text("aarch64-unknown-linux-gnu\n")
        work = self.root / "library replay"
        work.mkdir()
        source_distribution.replay_library(install, work, jobs=2)
        replay = work / "library-proofs.txt"
        self.assertEqual(replay.read_text().splitlines(), [
            f"replayed bootstrap {DARWIN_TARGET} truss/memory/bytes@1.0.0",
            f"replayed self-hosted {DARWIN_TARGET} truss/memory/bytes@1.0.0",
        ])
        replay.unlink()
        (install / "share/truss" / PUBLISHED_PROOF).unlink()
        with self.assertRaisesRegex(ValueError, "missing published package evidence"):
            source_distribution.replay_library(install, work, jobs=2)
        self.assertFalse(replay.exists())


if __name__ == "__main__":
    unittest.main()
