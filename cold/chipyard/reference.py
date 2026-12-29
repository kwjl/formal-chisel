"""Optional Scala ChipyardSystem elaborations. Never imported by the native path."""

import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from sources import EXTERNAL, ROOT, source

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import prepare


def system_sources(cores=()):
    pins = [line.split() for line in (HERE / "system.lock").read_text().splitlines()]
    wanted = {EXTERNAL[c] for c in cores if c in EXTERNAL}
    pins = [row for row in pins if row[0] not in EXTERNAL.values() or row[0] in wanted]
    with ThreadPoolExecutor(max_workers=5) as pool:
        return {row[0]: directory for row, directory in zip(pins, pool.map(lambda row: source(*row), pins))}


def compile_reference(work: Path, trees: dict[str, Path]):
    # The base Rocket, BOOM v4, CDE, HardFloat and Diplomacy classes come
    # from the same reference toolchain as the cold benchmark. Chipyard's
    # BOOM v3 sources are separate, with their own package and revision.
    gen = prepare.GEN
    java = (gen / "java").read_text().strip()
    base = (gen / "classpath").read_text().strip()
    jars = [prepare.MAVEN / line.split()[1] for line in (prepare.HERE / "maven.lock").read_text().splitlines()]
    plugin = next(p for p in jars if p.name.startswith("chisel-plugin_"))
    projects = ("testchipip", "rocket-chip-blocks", "shuttle", "riscv-sodor",
                "ibex-wrapper", "cva6-wrapper", "vexiiriscv")
    projects = tuple(key for key in projects if key in trees)
    dirs = [trees[key] / "src/main/scala" for key in projects]
    dirs.extend([trees["boom"] / "src/main/scala/v3",
                 trees["rocket-chip-inclusive-cache"] / "design/craft/inclusivecache/src"])
    chip = trees["chipyard"] / "generators/chipyard/src/main/scala"
    # Compile only the optional mixins selected for this invocation.
    driver = work / "SystemBuild.scala"
    lines = (HERE / driver.name).read_text().splitlines(keepends=True)
    driver.write_text("".join(line for line in lines if not any(
        dep not in trees and line.strip().startswith(f'case "{core}" =>')
        for core, dep in EXTERNAL.items())))
    files = [chip / "System.scala", chip / "Subsystem.scala", driver]
    for directory in dirs:
        if not directory.is_dir():
            raise ValueError(f"Missing generator sources in {directory}")
        files.extend(sorted(directory.rglob("*.scala")))
    classes = work / "classes"
    classes.mkdir()
    subprocess.run([java, "-Xmx8g", "-cp", prepare.classpath(jars), "scala.tools.nsc.Main",
                    "-cp", base, f"-Xplugin:{plugin}", "-Ymacro-annotations",
                    "-language:reflectiveCalls", "-language:experimental.macros",
                    "-language:implicitConversions", "-Ybackend-parallelism", "8",
                    "-d", classes, *files], cwd=ROOT, check=True)
    resources = [trees[k] / "src/main/resources" for k in projects if (trees[k] / "src/main/resources").is_dir()]
    return [java, "-Xmx10g", "-cp", prepare.classpath([classes, base, *resources]), "cold.chipyard.SystemBuild"]


def device_tree_compiler(work: Path, tree: Path) -> Path:
    # The boot ROM contains the negotiated device tree. Build dtc in an
    # isolated directory without installing any tools on the host.
    dst = work / "dtc"
    shutil.copytree(tree, dst)
    subprocess.run(["make", "-j4", "NO_PYTHON=1", "NO_YAML=1", "NO_VALGRIND=1",
                    "WARNINGS=", "EXTRA_CFLAGS=-Wno-error", "dtc"], cwd=dst, check=True)
    return dst


def prepare_external(core: str, work: Path, bin_dir: Path):
    if core == "vexii":
        import vexii
        (work / "generators/vexiiriscv/VexiiRiscv").mkdir(parents=True)
        vexii.launcher(bin_dir)
    if core in ("ibex", "cva6"):
        if core == "ibex":
            from ibex import raw_rtl
            name = "IbexCoreBlackbox"
            directory = work / "generators/ibex/src/main/resources/vsrc"
        else:
            from cva6 import raw_rtl
            name = "CVA6CoreBlackbox"
            directory = work / "generators/cva6/src/main/resources/cva6/vsrc"
        directory.mkdir(parents=True)
        target = directory / f"{name}.preprocessed.sv"
        raw_rtl(target)
        # The stock Scala black boxes run 'make default' just before
        # addPath. The exact same source assembly feeds the CPU-only build.
        (directory / "Makefile").write_text(f"default: {target.name}\n\ttest -s $<\n")


class SystemBuilder:
    def __init__(self, scratch: Path, cores=()):
        trees = system_sources(cores)
        self.scratch = scratch
        self.dtc = device_tree_compiler(scratch, trees["dtc"])
        self.command = compile_reference(scratch, trees)
        self.firtool = shutil.which(os.environ.get("FIRTOOL", str(ROOT / ".tools/circt/bin/firtool")))
        if not self.firtool:
            raise FileNotFoundError("Set FIRTOOL or run make bootstrap")

    def build(self, core: str, harts: int, out: Path):
        with tempfile.TemporaryDirectory(dir=self.scratch) as tmp:
            work = Path(tmp)
            bin_dir = work / "bin"
            prepare_external(core, work, bin_dir)
            shutil.copytree(prepare.SOURCE_DIR / "rocket-chip/bootrom", work / "bootrom")
            env = dict(os.environ, PATH=prepare.classpath([bin_dir, self.dtc, os.environ["PATH"]]))
            subprocess.run([*self.command, core, str(harts), Path(self.firtool).absolute()],
                           cwd=work, env=env, check=True)
            for filename in ("harts.txt", "system.dts", "ChipyardSystem.sv"):
                (work / filename).replace(out / filename)
            subprocess.run([self.dtc / "dtc", "-O", "dtb", "-o", out / "system.dtb",
                            out / "system.dts"], check=True)
            if core == "vexii":
                # The SpinalHDL black box declares this timescale locally.
                # Give the rest of the compilation unit the same default.
                rtl = out / "ChipyardSystem.sv"
                rtl.write_text("`timescale 1ns/1ps\n" + rtl.read_text())
            (out / "filelist.f").write_text("ChipyardSystem.sv\n")
        return "ChipyardSystem"
