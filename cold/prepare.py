#!/usr/bin/env python3
"""Provision upstream sources alone or prepare the optional Scala/JVM reference."""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
import time
import zipfile
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TOOLS = ROOT / ".tools"
GEN = TOOLS / "cold"
ARCHIVES = TOOLS / "source"
MAVEN = TOOLS / "scala/cache/https/repo.maven.apache.org/maven2"
SOURCE_DIR = GEN / "sources" / sha256((HERE / "sources.lock").read_bytes()).hexdigest()[:16]


def input_digest():
    files = [HERE / name for name in ("prepare.py", "maven.lock", "sources.lock")]
    files.extend(sorted((HERE / "src").rglob("*.scala")))
    digest = sha256()
    for path in files:
        digest.update(str(path.relative_to(HERE)).encode() + b"\0")
        digest.update(sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def install_directory(new, dst):
    # Retire old generated files with the temporary directory on the same filesystem.
    if dst.exists():
        dst.rename(new.parent / "previous")
    new.rename(dst)


def fetch(path, url, digest):
    if path.exists():
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Bad checksum for {path}")
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        data = subprocess.check_output(["curl", "-fsSL", "--proto", "=https", "--retry", "3", url])
        if sha256(data).hexdigest() != digest:
            raise SystemExit(f"Bad checksum for {url}")
        path.write_bytes(data)
    return path


def artifact(line):
    digest, item = line.split()
    return fetch(MAVEN / item, f"https://repo.maven.apache.org/maven2/{item}", digest)


def inputs(fetch_only):
    with ThreadPoolExecutor(max_workers=6) as pool:
        jars = list(pool.map(artifact, (HERE / "maven.lock").read_text().splitlines()))
    sources(SOURCE_DIR, fetch_only)
    return jars


def chisel_sources(destination, fetch_only):
    # Only source text enters the native compiler. The archive is a ZIP,
    # readable without a Java installation or the jar command.
    archive = artifact((HERE / "chisel-sources.lock").read_text())
    if fetch_only:
        return
    target = destination / "chisel"
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as tmp, zipfile.ZipFile(archive) as z:
        root = Path(tmp) / "unpacked"
        for path in (
            "chisel3/util/Arbiter.scala",
            "chisel3/util/Counter.scala",
            "chisel3/util/Valid.scala",
            "chisel3/util/Decoupled.scala",
            "chisel3/util/random/LFSR.scala",
            "chisel3/util/random/PRNG.scala",
            "chisel3/util/random/FibonacciLFSR.scala",
        ):
            z.extract(path, root / "src")
        install_directory(root, target)


def sources(destination, fetch_only=False, native=False):
    def extract(line):
        name, repo, rev, digest = line.split()
        if native and name not in ("boom", "rocket-chip", "hardfloat"):
            return
        archive = fetch(
            ARCHIVES / f"{name}-{rev}.tgz", f"https://codeload.github.com/{repo}/tar.gz/{rev}", digest
        )
        target = destination / name
        if not fetch_only:
            target.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
                unpacked = Path(tmp) / "unpacked"
                unpacked.mkdir()
                subprocess.run(["tar", "-xzf", archive, "-C", unpacked, "--strip-components=1"], check=True)
                install_directory(unpacked, target)

    # Each archive has its own destination. Extract concurrently on both
    # paths and wait for every tree before publishing the inputs marker.
    with ThreadPoolExecutor(max_workers=6) as workers:
        library = workers.submit(chisel_sources, destination, fetch_only) if native else None
        list(workers.map(extract, (HERE / "sources.lock").read_text().splitlines()))
        if library:
            library.result()


def classpath(paths):
    return os.pathsep.join(map(str, paths))


def reference_java():
    # On macOS /usr/bin/java may be a launcher. Record the selected JDK's
    # actual binary so the baseline and compiler use the same installation.
    home = os.environ.get("JAVA_HOME")
    requested = Path(home) / "bin/java" if home else shutil.which("java")
    if not requested:
        raise SystemExit("Set JAVA_HOME to an OpenJDK installation for the Scala reference")
    try:
        settings = subprocess.check_output(
            [requested, "-XshowSettings:properties", "-version"], text=True, stderr=subprocess.STDOUT
        )
    except (OSError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"Cannot run {requested}. Set JAVA_HOME to an OpenJDK installation.") from exc
    for line in settings.splitlines():
        key, _, value = line.partition("=")
        if key.strip() == "java.home":
            directory = Path(value.strip()) / "bin"
            if (directory / "java").is_file() and (directory / "javac").is_file():
                return directory / "java"
    raise SystemExit("Set JAVA_HOME to a full JDK installation for the Scala reference")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--force", action="store_true", help="recompile the reference into fresh directories")
    parser.add_argument("--fetch-only", action="store_true", help="provision and verify downloads")
    parser.add_argument(
        "--native-sources",
        action="store_true",
        help="extract pinned BOOM, Rocket and HardFloat sources without Maven or Java",
    )
    args = parser.parse_args()
    GEN.mkdir(parents=True, exist_ok=True)
    if args.native_sources:
        # Separate from the reference, whose --force compilation replaces its inputs.
        target = TOOLS / "upstream"
        sources(target, native=True)
        (target / ".inputs").write_bytes(
            (HERE / "sources.lock").read_bytes() + (HERE / "chisel-sources.lock").read_bytes()
        )
        return
    if args.fetch_only:
        inputs(True)
        chisel_sources(None, True)
        return
    java = reference_java()
    fingerprint = input_digest()
    report = GEN / "setup-jvm.json"
    marker = GEN / "jvm.inputs"
    if (
        not args.force
        and report.is_file()
        and marker.is_file()
        and marker.read_text() == fingerprint
        and (GEN / "java").is_file()
        and (GEN / "java").read_text() == str(java)
        and (GEN / "classpath").is_file()
        and all(Path(p).exists() for p in (GEN / "classpath").read_text().split(os.pathsep))
        and (GEN / "driver/cold/Elaborate.class").is_file()
    ):
        print("Scala reference is current")
        return
    marker.write_text("")
    jars = inputs(False)
    plugin = next(j for j in jars if j.name.startswith("chisel-plugin_"))
    runtime = [j for j in jars if not j.name.startswith(("scala-compiler-", "chisel-plugin_"))]
    src = SOURCE_DIR
    macros, libs, driver = [GEN / name for name in ("macros", "classes", "driver")]
    resources = [src / name / "src/main/resources" for name in ("rocket-chip", "boom")]
    cp = classpath(runtime + [macros, libs, driver] + resources)
    timings = {}

    def run(label, cmd, cwd=ROOT):
        print(f"Building {label}", flush=True)
        start = time.perf_counter()
        subprocess.run(cmd, check=True, cwd=cwd)
        timings[label] = time.perf_counter() - start
        print(f"{label} finished in {timings[label]:.3f} s", flush=True)

    def compile_scala(dst, dirs):
        # Compile into a fresh directory so removed source files cannot leave classes behind.
        sources = sorted(str(p.relative_to(ROOT)) for d in dirs for p in d.rglob("*.scala"))
        if not sources:
            raise SystemExit(f"No Scala sources under {dirs}")
        options = [] if dst == macros else [f"-Xplugin:{plugin}", "-Ymacro-annotations"]
        deps = runtime + ([] if dst == macros else [macros]) + ([libs] if dst == driver else [])
        with tempfile.TemporaryDirectory(dir=GEN) as tmp:
            classes = Path(tmp) / "new"
            classes.mkdir()
            run(
                dst.name,
                [
                    java,
                    "-Xmx10g",
                    "-cp",
                    classpath(jars),
                    "scala.tools.nsc.Main",
                    "-classpath",
                    classpath(deps),
                    *options,
                    "-Ybackend-parallelism",
                    "8",
                    "-language:reflectiveCalls",
                    "-language:experimental.macros",
                    "-language:implicitConversions",
                    "-d",
                    classes,
                    *sources,
                ],
            )
            install_directory(classes, dst)

    compile_scala(macros, [src / "rocket-chip/macros/src/main/scala"])
    compile_scala(
        libs,
        [
            src / p
            for p in (
                "cde/cde/src",
                "hardfloat/hardfloat/src/main/scala",
                "diplomacy/diplomacy/src",
                "rocket-chip/src/main/scala",
                "boom/src/main/scala/v4",
            )
        ],
    )
    compile_scala(driver, [HERE / "src/main/scala"])
    (GEN / "java").write_text(str(java))
    (GEN / "classpath").write_text(cp)
    report.write_text(json.dumps(timings, indent=2) + "\n")
    marker.write_text(fingerprint)


if __name__ == "__main__":
    main()
