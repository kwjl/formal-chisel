#!/usr/bin/env python3
"""Build and check the integrated native matrix in isolation from the JVM."""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
from build import public, NATIVE_SYSTEM, SYSTEM
from native_system import BOOM_PROOFS, FABRIC_PROOFS, cache_proofs, certificate
from sources import circt_verilog


def memory_test(out):
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([os.getenv("VERILATOR", "verilator"), "--binary", "-j", "4",
                        "--timing", "-DSYNTHESIS", "--top-module", "test", "-Wno-fatal",
                        "--Mdir", tmp, "NativePlatform.sv", "NativeAXI.sv",
                        Path(__file__).with_name("chipyard_platform.sv").absolute()],
                       cwd=out, check=True)
        subprocess.run([Path(tmp) / "Vtest"], cwd=out, check=True, timeout=10)


def boot(out):
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([os.getenv("VERILATOR", "verilator"), "--binary", "-j", "6",
                        "--timing", "-DSYNTHESIS", "--top-module", "test", "-Wno-fatal",
                        "-Wno-PINMISSING", "-f", "filelist.f", "--Mdir", tmp,
                        Path(__file__).with_name("chipyard_native_boot.sv").absolute()],
                       cwd=out, check=True)
        run = subprocess.check_output([Path(tmp) / "Vtest"], cwd=out, text=True, timeout=60)
        if "PASS native system boot through AXI" not in run:
            raise AssertionError(run)
        print(out.name, run.splitlines()[0], flush=True)


def invalid_route(out):
    rtl = out / "NativeSystem.sv"
    source = rtl.read_text()
    for wrong in (source.replace("10'd63", "10'd0"),
                  source.replace("(auto_buffer_out_a_valid[63])", "(auto_buffer_out_a_valid[0])")):
        rtl.write_text(wrong)
        try:
            certificate(out, ["boom"] * 64)
        except ValueError:
            continue
        finally:
            rtl.write_text(source)
        raise AssertionError("Accepted aliased ID or TileLink port")


def test(tmp, simulate):
    deny = tmp / "bin"
    deny.mkdir()
    for tool in ("java", "javac", "scalac", "scala", "sbt", "native-image", "firtool"):
        exe = deny / tool
        exe.write_text('#!/bin/sh\necho "$0" >> "$FORBIDDEN"\nexit 99\n')
        exe.chmod(0o755)
    log = tmp / "forbidden"
    env = dict(os.environ, JAVA_HOME=str(tmp / "absent"), CLASSPATH="", FORBIDDEN=str(log),
               PATH=str(deny) + os.pathsep + os.environ["PATH"], JDK_JAVA_OPTIONS="--fc-forbid-jvm",
               FIRTOOL=str(deny / "firtool"))
    cmd = [sys.executable, ROOT / "cold/chipyard/build.py", "--out", tmp, "--native-system"]
    if set(SYSTEM) != set(NATIVE_SYSTEM) or len(NATIVE_SYSTEM) != 15:
        raise AssertionError("Expected every Chipyard selection plus the 64-hart build")
    names = [k for k in public(NATIVE_SYSTEM) if not simulate or not k.startswith("sodor")]
    subprocess.run([*cmd, "--cores", *names, *([] if simulate else ["--include-boom64"])],
                   env=env, check=True)
    if log.exists() or (tmp / "systems").exists():
        raise AssertionError("Native build reached a forbidden tool or reference path")
    base = tmp / "native-systems"
    expected = {f"{k}-{2 if k == 'mixed' else 1}" for k in names}
    if not simulate:
        expected.add("boom-64")
    if {p.name for p in base.iterdir() if p.is_dir()} != expected:
        raise AssertionError("Incomplete native system matrix")
    if simulate:
        memory_test(base / "ibex-1")
    for out in sorted(base.iterdir()):
        if not out.is_dir():
            continue
        info = json.loads((out / "manifest.json").read_text())
        if "Platform.lean" not in info["lean"] or info["mode"] != "native-systems":
            raise AssertionError("Unverified manifest")
        shared = FABRIC_PROOFS | cache_proofs(json.loads((out / "fabric.json").read_text())["tiles"])
        expected = set(shared) if "NativeFabric.sv" in info["rtl"] else set()
        if "NativeAXI4TL.sv" in info["rtl"]:
            expected.add("Bridge.lean")
        if (shared | BOOM_PROOFS | {"Bridge.lean"}).intersection(info["lean"]) != expected:
            raise AssertionError(f"Wrong fabric proofs for {out.name}")
        for name, digest in info["sha256"].items():
            with (out / name).open("rb") as f:
                if hashlib.file_digest(f, "sha256").hexdigest() != digest:
                    raise AssertionError(f"Corrupt artifact {name}")
        if out.name == "boom-64":
            invalid_route(out)
        if simulate:
            boot(out)
        else:
            subprocess.run([circt_verilog(), "--ir-hw", "--single-unit", "--top=NativeSystem",
                            "-DSYNTHESIS", "@filelist.f", "-o", os.devnull], cwd=out, check=True)
            print(f"PASS {out.name} integrated HW", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--boot", action="store_true", help="run the external memory systems in Verilator")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        test(Path(work), args.boot)
