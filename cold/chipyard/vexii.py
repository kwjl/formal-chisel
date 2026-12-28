"""Opt-in JVM reference for the VexiiRiscv TileLink black-box generator.

The Chipyard wrapper invokes sbt Test/runMain from its VexiiRiscv submodule.
Build that one entry point with a private Scala 2.12 compiler, IDSL plugin
and pinned SpinalHDL sources. No sbt installation or persistent classes.
"""

import fcntl
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from zipfile import ZipFile

from sources import ROOT, source
from vexii_sources import VEXII, WRAPPER

sys.path.insert(0, str(ROOT / "cold"))
import prepare

SPINAL = (
    "SpinalHDL", "SpinalHDL/SpinalHDL", "fc89224e30e9122905da5b706fd5d1ee02332489",
    "d6fad7a407cde13e35a6093b0bbe8d62fa737989ae0c395caeaded5308030faf",
)
RVLS = (
    "rvls", "SpinalHDL/rvls", "2c8665ea418a6829686417615efeeb79023a5cf5",
    "6489e2bf3c11715cb7222e062f09cb6999392a8053b8e9c5689510a761082bbd",
)
MAIN = "vexiiriscv.GenerateTilelink"
TOP = "VexiiRiscvTilelink"


def command() -> list[str]:
    """Read the fixed options from the same wrapper the Chipyard build uses."""
    src = source(*WRAPPER) / "src/main/scala/vexiiriscv/VexiiRiscvBlackbox.scala"
    body = src.read_text().split("val args = (Seq(", 1)[1].split(") ++ regions.map", 1)[0]
    cmd = " ".join(re.findall(r'"([^"]+)"', body)).split()
    if cmd[:2] != ["Test/runMain", MAIN]:
        raise ValueError("Unexpected VexiiRiscv entry point")
    return cmd


def launcher(bin_dir: Path) -> None:
    """Expose the upstream command only on the isolated SoC build's PATH."""
    bin_dir.mkdir(parents=True, exist_ok=True)
    exe = bin_dir / "sbt"
    with exe.open("x") as f:
        entry = shlex.join([sys.executable, str(Path(__file__).resolve()), str(bin_dir.resolve())])
        f.write(f'#!/bin/sh\nexec {entry} "$@"\n')
    exe.chmod(0o755)


def generate(out: Path, args: list[str], *, migration=None) -> None:
    fixed = command()
    regions = args[len(fixed):]
    if args[:len(fixed)] != fixed or len(regions) % 2 or any(
        opt != "--region" or not re.fullmatch(r"base=[\da-fA-F]+,size=[\da-fA-F]+,main=[01],exe=[01]", region)
        for opt, region in zip(regions[::2], regions[1::2])
    ):
        raise ValueError("Expected the Chipyard GenerateTilelink command with negotiated PMA regions")
    java = prepare.reference_java()
    spinal = source(*SPINAL)
    rvls = source(*RVLS) / "bindings"
    vex = source(*VEXII)
    with ThreadPoolExecutor(max_workers=5) as pool:
        deps = Path(__file__).with_name("vexii-maven.lock").read_text().splitlines()
        jars = list(pool.map(prepare.artifact, deps))
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out, prefix=".spinal-") as tmp:
        work = Path(tmp).resolve()
        classes = {name: work / name for name in ("plugin", "sim", "core", "lib", "vex")}
        for dest in classes.values():
            dest.mkdir()
        cp = os.pathsep.join(map(str, [*jars, *classes.values()]))
        jvm = [java, "-Xmx4g", "-Xss4m", "-XX:ActiveProcessorCount=6", "-cp", cp]

        def run(*cmd):
            # Avoid embedding the enclosing application's git revision in the
            # generated component. Spinal's own revision is set below.
            subprocess.run(cmd, cwd=work, check=True, env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(work.parent)))

        def sources(ext, *roots):
            return sorted(f for path in roots for f in path.rglob("*." + ext))

        plugin = work / "idsl.jar"

        def compile_scala(name, *files):
            flags = [] if name in ("plugin", "sim") else [f"-Xplugin:{plugin}", "-Xplugin-require:idsl-plugin"]
            run(*jvm, "scala.tools.nsc.Main", "-language:reflectiveCalls", "-classpath", cp,
                "-d", classes[name], *flags, *files)

        def project(name):
            return spinal / name / "src/main"

        run(java.with_name("javac"), "--release", "8", "-classpath", cp, "-d", classes["sim"],
            *sources("java", project("core"), project("sim"), rvls / "jni"))
        compile_scala("plugin", *sources("scala", project("idslplugin"), project("idslpayload")))
        with ZipFile(plugin, "w") as z:
            z.write(project("idslplugin") / "resources/scalac-plugin.xml", "scalac-plugin.xml")
            for f in classes["plugin"].rglob("*.class"):
                z.write(f, f.relative_to(classes["plugin"]))
        # Equivalent of the build.sbt sourceGenerator for the dev revision.
        info = work / "Info.scala"
        info.write_text(
            'package spinal.core\nobject Info {\n  val version = "dev"\n'
            f'  val name = "SpinalHDL-core"\n  val gitHash = "{SPINAL[2]}"\n}}\n'
        )
        compile_scala("sim", *sources("scala", project("sim")))
        compile_scala("core", info, *sources("scala", project("core")))
        compile_scala("lib", *sources("scala", project("lib")))
        files = sources("scala", vex / "src/main", rvls / "spinal")
        if migration:
            # Optional offline source port. Production and the unmodified
            # Scala reference do not import or run the migration phase.
            files, args = migration(work, vex, files, args)
        compile_scala("vex", *files)
        run(*jvm, *args[1:])
        if migration:
            shutil.copytree(work / "port", out / "port")
            return
        rtl = work / f"{TOP}.v"
        if not rtl.is_file() or not re.search(rf"\bmodule\s+{TOP}\b", rtl.read_text()):
            raise RuntimeError("Missing Vexii TileLink module")
        if list(work.glob("*.bin")):
            raise RuntimeError("Unexpected Vexii memory initialization sidecars")
        rtl.replace(out / rtl.name)


def build(out: Path) -> str:
    """Standalone CPU reference with the generator's default PMA regions."""
    generate(out, command())
    (out / "filelist.f").write_text(f"{TOP}.v\n")
    shutil.copyfile(source(*VEXII) / "LICENSE", out / "LICENSE.vexii")
    shutil.copyfile(source(*SPINAL) / "LICENSE_lib", out / "LICENSE.spinal-lib")
    shutil.copyfile(source(*WRAPPER) / "LICENSE", out / "LICENSE.wrapper")
    return TOP


def run_once(bin_dir: Path, args: list[str]) -> None:
    """Share one identical CPU definition among tiles in a single SoC build."""
    # The parent creates a fresh launcher directory for every build. All
    # instances name the same SV module, so mixed specializations must fail.
    rtl = Path.cwd() / f"{TOP}.v"
    with (bin_dir / "vexii.json").open("a+") as record:
        fcntl.flock(record, fcntl.LOCK_EX)
        record.seek(0)
        previous = record.read()
        if not previous:
            generate(rtl.parent, args)
        with rtl.open("rb") as f:
            info = {"args": args, "sha256": hashlib.file_digest(f, "sha256").hexdigest()}
        if previous:
            if json.loads(previous) != info:
                raise RuntimeError("Inconsistent VexiiRiscv definition or PMA regions within one SoC")
        else:
            json.dump(info, record)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("Expected one sbt Test/runMain command")
    run_once(Path(sys.argv[1]), shlex.split(sys.argv[2]))
