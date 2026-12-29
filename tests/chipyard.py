#!/usr/bin/env python3
"""Exercise the CPU matrix with JDK launch blocked and test system checks offline."""

import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import ibex
import sodor
from build import public, NATIVE
from verify_system import routed_ids


def check_ids():
    sv = """module Bridge(
  output [9:0] auto_out_1,
  output [9:0] auto_out_0
);
  wire [9:0] outputs_0 = 10'h0;
  wire [9:0] outputs_1 = 10'h1;
  assign auto_out_1 = outputs_1;
  assign auto_out_0 = outputs_0;
endmodule
module ChipyardSystem();
  Bridge tileHartIdNexusNode (.auto_out_1 (b), .auto_out_0 (a));
  TilePRCIDomain tile_prci_domain (.auto_rockettile_hartid_in (a));
  TilePRCIDomain_1 tile_prci_domain_1 (.auto_boom_tile_hartid_in (b));
endmodule
"""
    if routed_ids(sv, 10, 2) != [0, 1]:
        raise AssertionError("Incorrect domain order")
    for bad in (sv.replace("10'h1", "10'h0"), sv.replace("hartid_in (b)", "hartid_in (a)"),
                sv.replace("10'h1", "9'h1")):
        try:
            routed_ids(bad, 10, 2)
        except ValueError:
            continue
        raise AssertionError("Accepted a malformed ID route")


def reject_bad_address(tmp, base):
    cases = [
        ("ibex", "ChipyardIbex.sv", "boot_addr_i[31:8], 8'h80", "boot_addr_i[31:8], 8'h00", ibex.proof),
        ("sodor1", "SodorCSR.sv", "{io_pc[31:2], 2'h0}", "{io_pc[31:2], 2'h2}", sodor.proof),
    ]
    for name, file, before, after, proof in cases:
        code = (base / name / file).read_text()
        if before not in code:
            raise AssertionError(f"Missing test selector in {file}")
        (tmp / file).write_text(code.replace(before, after))
        bad = tmp / "BadAddress.lean"
        bad.write_text(proof(tmp))
        binary = ROOT / ".tools/lean/bin/lean"
        compiler = os.getenv("LEAN") or (str(binary) if binary.exists() else "lean")
        result = subprocess.run([compiler, bad], capture_output=True, text=True)
        if not result.returncode or "counterexample" not in result.stdout.lower():
            raise AssertionError(f"Expected Lean counterexample for {name}: {result.stdout} {result.stderr}")


def check_native(tmp):
    deny = tmp / "denied"
    deny.mkdir()
    for tool in ("java", "javac", "sbt", "scalac", "scala", "native-image", "firtool"):
        exe = deny / tool
        exe.write_text('#!/bin/sh\necho "$0" >> "$FORBIDDEN"\nexit 99\n')
        exe.chmod(0o755)
    log = tmp / "forbidden.log"
    env = dict(os.environ, JAVA_HOME=str(tmp / "absent"), CLASSPATH="", FORBIDDEN=str(log),
               JDK_JAVA_OPTIONS="--fc-test-forbid-jvm", PATH=str(deny) + os.pathsep + os.environ["PATH"],
               FIRTOOL=str(deny / "firtool"))
    cmd = [sys.executable, "cold/chipyard/build.py", "--out", tmp]
    for args in (["--cores", "mixed"], ["--cores", "ibex", "--harts", "2"],
                 ["--system-reference", "--cores", "sodor1", "--harts", "2"],
                 ["--system-reference", "--cores", "mixed", "--harts", "1"]):
        if subprocess.run([*cmd, *args], cwd=ROOT, env=env, capture_output=True).returncode != 2:
            raise AssertionError(f"Did not reject invalid selection {args}")
    subprocess.run(cmd, cwd=ROOT, env=env, check=True)
    base = tmp / "native"
    if {p.name for p in base.iterdir()} != set(public(NATIVE)) or (tmp / "systems").exists():
        raise AssertionError("Unexpected output matrix")
    for core in public(NATIVE):
        out = base / core
        info = json.loads((out / "manifest.json").read_text())
        files = (out / "filelist.f").read_text().splitlines()
        if info["core"] != core or info["rtl"] != files or info["mode"] != "native" or not info["lean"]:
            raise AssertionError(f"Inconsistent manifest for {core}")
        for name in files + info["lean"]:
            with (out / name).open("rb") as f:
                if hashlib.file_digest(f, "sha256").hexdigest() != info["sha256"][name]:
                    raise AssertionError(f"Incorrect digest for {core}/{name}")
    reject_bad_address(tmp, base)
    # A failed verification must preserve the last successful build.
    ibex_dir = base / "ibex"
    original = (ibex_dir / "manifest.json").stat()
    bad = subprocess.run([*cmd, "--cores", "ibex"], env=dict(env, LEAN="false"),
                         cwd=ROOT, capture_output=True)
    if not bad.returncode or (ibex_dir / "manifest.json").stat() != original:
        raise AssertionError("Published results from a failed proof")
    if log.exists():
        raise AssertionError(log.read_text())
    print(f"PASS {len(public(NATIVE))} standalone builds with JVM launch blocked, ID routing and proof failure checks")


if __name__ == "__main__":
    check_ids()
    with tempfile.TemporaryDirectory() as temp:
        check_native(Path(temp))
