#!/usr/bin/env python3
"""Rebuild the tools and cluster offline without the reference or migration."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    with tempfile.TemporaryDirectory(prefix="fc-isolated-") as temp:
        work = Path(temp)
        for name in (
            "Makefile",
            "LICENSE",
            "NOTICE",
            "examples/RocketBoundary.scala",
            "Cargo.toml",
            "Cargo.lock",
            "cold/sdk.sh",
            "cold/src/main/scala/Elaborate.scala",
        ):
            (work / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, work / name)
        for name in ("src", "formal", "cold/native", "cold/direct", "cold/boom", "cold/meta",
                     "cold/boom-licenses", "third_party/licenses"):
            shutil.copytree(ROOT / name, work / name)
        (work / "cold/chipyard").mkdir()
        for name in ("build.py", "licensing.py", "sources.py", "generator.py", "cpu_adapters.py", "native_tree.py", "native_system.py", "Fabric.scala",
                     "boom_reset.py", "boom_sram.py", "soc_reset.py",
                     "comb_proof.py", "hw_equiv.py", "fabric_proof.py", "atomic_proof.py", "axi_proof.py",
                     "buffers_proof.py", "probe_proof.py", "wiring_proof.py",
                     "load_proof.py", "tag_proof.py",
                     "bridge_proof.py",
                     "ibex.py", "WordIbex.sv", "NativeWordTL.sv", "TLCIbex.sv", "system.lock", "vexii_sources.py",
                     "CoherentCVA6.sv", "NativeMemory.sv", "NativeResponses.sv", "NativeFabric.sv",
                     "cva6.py", "AxiCVA6.sv", "NativeAXI4TL.sv",
                     "NativeAXI.scala", "NativePlatform.scala", "NativeCoherence.sv", "NativeDevices.sv"):
            shutil.copy2(ROOT / "cold/chipyard" / name, work / "cold/chipyard" / name)
        # Only the pinned binary dependencies are provisioned. In particular
        # there is no Scala reference, prepared generator, build/ or cache.
        (work / ".tools").mkdir()
        for package in ("direct", "lean"):
            path = ROOT / ".tools" / package
            if path.is_dir():
                (work / ".tools" / package).symlink_to(path)
        if os.getenv("FC_LEAN_MODULES") == "1":
            # Provision just the selected Lean compiler in the isolated tree.
            lean = Path(".tools/sail/lean")
            (work / lean).parent.mkdir(parents=True)
            (work / lean).symlink_to(ROOT / lean)
        # The proof extractor uses only CIRCT's native SystemVerilog frontend.
        frontend = Path(".tools/circt/bin/circt-verilog")
        if (ROOT / frontend).is_file():
            (work / frontend).parent.mkdir(parents=True)
            (work / frontend).symlink_to(ROOT / frontend)
        # This tree contains only source archives extracted without Maven.
        for name in ("rocket-chip", "boom", "hardfloat", "chisel"):
            src = Path(".tools/upstream") / name / ("hardfloat/src" if name == "hardfloat" else "src")
            shutil.copytree(ROOT / src, work / src)
        # Carry only the native programs and verified original archives.
        # Neither the JVM launcher nor any migration tools are installed.
        sys.path.insert(0, str(ROOT / "cold/chipyard"))
        from cva6 import CVA6, DEPS
        from cva6 import WRAPPER as CVA6_WRAPPER
        from ibex import IBEX
        from ibex import WRAPPER as IBEX_WRAPPER
        from native_system import CACHE_PROOFS, FABRIC_PROOFS, cache_proofs
        import licensing
        from shuttle import PIN
        from sources import CACHE, source
        from vexii_sources import SPINAL, VEXII, WRAPPER
        for name in ("boom3", "shuttle", "vexii_native"):
            src = Path("cold/chipyard") / name
            shutil.copytree(ROOT / src, work / src, ignore=shutil.ignore_patterns("__pycache__"))
        archives = work / ".tools/chipyard/archives"
        archives.mkdir(parents=True)
        external = bool(os.environ.get("FC_EXTERNAL_CORES"))
        if external:
            from sources import external_root
            os.environ["FC_EXTERNAL_CORES"] = str(external_root())
            source(*PIN)
            source(*CVA6_WRAPPER)
        for pin in (WRAPPER, VEXII, SPINAL, IBEX, IBEX_WRAPPER, *((CVA6, *DEPS.values()) if external else ())):
            source(*pin)
            archive = f"{pin[0]}-{pin[2]}.tgz"
            shutil.copyfile(CACHE / "archives" / archive, archives / archive)
        deny = work / "denied"
        deny.mkdir()
        for name in ("java", "javac", "scalac", "scala", "native-image", "sbt", "firtool", "curl"):
            exe = deny / name
            exe.write_text('#!/bin/sh\necho "$0" >> "$FORBIDDEN"\nexit 99\n')
            exe.chmod(0o755)
        log = work / "forbidden.log"
        env = dict(
            os.environ,
            JAVA_HOME=str(work / "absent"),
            CLASSPATH="",
            FORBIDDEN=str(log),
            JDK_JAVA_OPTIONS="--fc-test-forbid-jvm",
            PATH=str(deny) + os.pathsep + os.environ["PATH"],
            FIRTOOL=str(deny / "firtool"),
            CARGO_TARGET_DIR=str(work / "target"),
            CARGO_NET_OFFLINE="true",
        )
        subprocess.run(["make", "-j3", "cold"], cwd=work, env=env, check=True)
        if external:
            subprocess.run(["cold/native/build.sh", "--with-shuttle"], cwd=work, env=env, check=True)
        # Remove the entire legacy port. Neither schema nor annotations
        # nor any previously specialized class can be opened by the compiler.
        shutil.rmtree(work / "cold/boom")
        subprocess.run(
            [work / "target/release/fc", "cold", "--frontend", "hybrid"],
            cwd=work,
            env=env,
            check=True,
        )
        for name in ("BoomCluster.sv", "HartId.lean"):
            if (work / "build/hybrid64" / name).read_bytes() != (work / "build/cold64" / name).read_bytes():
                raise SystemExit(f"Hybrid input changed {name}")
        if not (work / "build/hybrid64/Diplomacy.lean").is_file():
            raise SystemExit("Missing negotiated ID proof")
        reuse = subprocess.run(
            [work / "target/release/fc", "cold", "--out", "build/hybrid64"],
            cwd=work,
            env=env,
            capture_output=True,
            check=False,
        )
        if not reuse.returncode or b"hybrid verification files" not in reuse.stderr:
            raise SystemExit("Allowed a stale proof alongside unrelated RTL")
        # The isolated tree has no reference files or pre-existing SoC outputs.
        circt = ROOT / ".tools/circt/bin/circt-verilog"
        if circt.is_file():
            env["CIRCT_VERILOG"] = str(circt)
        subprocess.run(["python3", "cold/chipyard/build.py", "--native-system",
                        "--cores", "boom", "--harts", "64"], cwd=work, env=env, check=True)
        system = work / "build/chipyard/native-systems/boom-64"
        if not (system / "Platform.lean").is_file() or not (system / "NativeSystem.sv").is_file():
            raise SystemExit("Missing native platform or Lean proof")
        for proof in FABRIC_PROOFS | cache_proofs(["boom"]):
            if not (system / proof).is_file():
                raise SystemExit(f"Missing {proof} for BOOM-64")
        subprocess.run(["python3", "cold/chipyard/build.py", "--native-system",
                        "--cores", "boom3", "vexii", *(["shuttle", "shuttle3"] if external else [])],
                       cwd=work, env=env, check=True)
        driver = work / "target/release/fc"
        package = work / "chipyard.fcgen"
        subprocess.run([driver, "compile-generator", "--top", "ChipyardSystem",
                        "--sources", ".tools/upstream", "--cpu-adapter", "ibex",
                        "--cpu-adapter", "ibex-tlc", *(["--cpu-adapter", "cva6"] if external else []), "--output", package],
                       cwd=work, env=env, check=True)
        # Check that Rocket can stand alone without even BOOM source files
        shutil.rmtree(work / ".tools/upstream/boom")
        rocket = work / "build/rocket64"
        subprocess.run(
            [
                work / "target/release/fc",
                "cold",
                "--frontend",
                "hybrid",
                "--design",
                "examples/RocketBoundary.scala",
                "--out",
                rocket,
            ],
            cwd=work,
            env=env,
            check=True,
        )
        info = json.loads((rocket / "metrics.json").read_text())
        if info["tile"] != "RocketTile" or not info["diplomacy_lean_ms"] or info["heap_args"]:
            raise SystemExit("Missing native RocketTile or Lean verification")
        subprocess.run(
            [
                "python3",
                ROOT / "tests/boom.py",
                "--tile",
                "rocket",
                "--cores",
                "64",
                "--sv",
                rocket / "RocketCluster.sv",
            ],
            cwd=ROOT,
            check=True,
        )
        # Leave the compiler, proofs and runtime in place, but remove the
        # original sources and platform primitives from this isolated copy.
        shutil.rmtree(work / ".tools/upstream")
        shutil.rmtree(work / ".tools/chipyard")
        (work / "cold/chipyard/ibex.py").unlink()
        shutil.rmtree(work / "cold/src")
        shutil.rmtree(work / "cold/meta")
        shutil.rmtree(work / "examples")
        for ext in ("*.scala", "*.sv"):
            for asset in (work / "cold/chipyard").glob(ext):
                asset.unlink()
        for name in ("mixed.yaml", "boom64.yaml", "ibex-rocket.yaml", "ibex-pair.yaml",
                     "ibex-tlc.yaml", *(["cva6-axi.yaml", "cva6-smp.yaml", "tlc-axi.yaml"] if external else [])):
            out_dir = work / "detached" / Path(name).stem
            subprocess.run([driver, "elaborate", package, "--spec", ROOT / "examples/products" / name,
                            "--out", out_dir], cwd=work, env=env, check=True)
            tiles = json.loads((out_dir / "fabric.json").read_text())["tiles"]
            expected = FABRIC_PROOFS | cache_proofs(tiles) | {"Platform.lean"}
            if (out_dir / "NativeAXI4TL.sv").is_file():
                expected.add("Bridge.lean")
            if expected != {p.name for p in out_dir.glob("*.lean")}:
                raise SystemExit(f"Unexpected detached proof set for {name}")
        synthesis = work / "detached/boom64-hw"
        subprocess.run([driver, "elaborate", package, "--backend", "hw-only",
                        "--spec", ROOT / "examples/products/boom64.yaml",
                        "--out", synthesis], cwd=work, env=env, check=True)
        report = json.loads((synthesis / "backend.json").read_bytes())
        stages = report["stages"]
        if (set(stages) != {"NativePlatform", "boom"} or
                any(stage["backend"] != "hw" or "reference" in stage or "fallback" in stage
                    for stage in stages.values()) or
                {p.name for p in synthesis.glob("*.lean")} != FABRIC_PROOFS | cache_proofs(["boom"]) | {"Platform.lean"}):
            raise SystemExit("Unexpected detached native HW backend or proof set")
        print("PASS: detached native BOOM-64, shared and private checks")
        reset = work / "detached/boom64-reset"
        subprocess.run([driver, "elaborate", package, "--backend", "hw-only",
                        "--spec", ROOT / "examples/products/boom64-reset.yaml",
                        "--out", reset], cwd=work, env=env, check=True)
        from native_system import BoomReset
        report["reset"] = BoomReset.expected()
        if (json.loads((reset / "backend.json").read_bytes()) != report or
                {p.name for p in reset.glob("*.lean")} != {p.name for p in synthesis.glob("*.lean")}):
            raise SystemExit("Unexpected detached reset backend or proof set")
        print("PASS: deterministic reset from the same detached BOOM-64 generator")
        detached = work / "detached/boom64"
        # The detached package also carries the notices of its unused
        # adapter presets. Check both bundles against their own inputs.
        standalone = licensing.bundle(["boom"], extra=licensing.supplied())
        with zipfile.ZipFile(package) as archive:
            packaged = archive.read(licensing.BUNDLE)
        if (system / licensing.BUNDLE).read_bytes() != standalone:
            raise SystemExit("Wrong standalone BOOM notices")
        for item in json.loads((system / "manifest.json").read_text())["sha256"]:
            expected_bytes = packaged if item == licensing.BUNDLE else (system / item).read_bytes()
            if expected_bytes != (detached / item).read_bytes():
                raise SystemExit(f"Detached generator changed BOOM-64 {item}")
        if external:
            smp = work / "detached/cva6-smp"
            if ("theorem snoop_mask" not in (smp / "Platform.lean").read_text() or
                    "NativeFabric #(.N(2), .DEPTH(8), .WT(2'h3))" not in (smp / "NativeSystem.sv").read_text()):
                raise SystemExit("Missing coherent CVA6 pair or proof")
        print("PASS: detached generator produced word, TL-C, mixed and matched 64-hart products")
        if log.exists():
            raise SystemExit("Unexpected tool invocation " + log.read_text())
        out = work / "build/cold64"
        data = json.loads((out / "metrics.json").read_text())
        if (
            data["frontend"] != "native"
            or data["ir"] != "direct"
            or data["heap_args"]
            or data["lean_ms"] <= 0
            or not (out / "HartId.lean").is_file()
        ):
            raise SystemExit("Missing native build or proof")
        subprocess.run(
            ["python3", ROOT / "tests/boom.py", "--cores", "64", "--sv", out / "BoomCluster.sv"],
            cwd=ROOT,
            check=True,
        )
    extras = ", Shuttle, Shuttle3 and CVA6" if external else ""
    print(f"PASS: rebuilt native tools and compiled both clusters, BOOM-64, BOOM v3 and Vexii{extras} without a JVM")


if __name__ == "__main__":
    main()
