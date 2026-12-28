#!/usr/bin/env python3
"""Elaborate the packaged CVA6 hierarchy from a relocatable, standalone file list."""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import cva6
from sources import circt_verilog, source


def moore_modules(cwd, top, files):
    ir = subprocess.check_output(
        [circt_verilog(), "--ir-moore", "--single-unit", f"--top={top}", *files], cwd=cwd, text=True
    )
    # The wrapper is private only when instantiated below the configured shell.
    return dict(re.findall(r"^  moore.module (?:private )?@(\w+)(\(.*?^  })", ir, re.M | re.S))


def original():
    """Compile the 99 uncombined input files with independent parameter overrides."""
    vsrc = source(*cva6.WRAPPER) / "src/main/resources/cva6/vsrc"
    core = source(*cva6.CVA6)
    deps = {k: source(*pin) for k, pin in cva6.DEPS.items()}
    files = [
        "-DWT_DCACHE", "-DDISABLE_TRACER", "-DSRAM_NO_INIT", "-DVERILATOR",
        "-I", deps["common_cells"] / "include",
    ]
    for setting in (
        "XLEN=64 TRACEPORT_SZ=368 RAS_ENTRIES=4 BTB_ENTRIES=16 BHT_ENTRIES=16 PMP_ENTRIES=4 "
        "AXI_ADDRESS_WIDTH=64 AXI_DATA_WIDTH=64 AXI_USER_WIDTH=1 AXI_ID_WIDTH=4 "
        "EXEC_REG_CNT=5 EXEC_REG_BASE_0=64'h80000000 EXEC_REG_SZ_0=268435456 "
        "EXEC_REG_BASE_1=65536 EXEC_REG_SZ_1=65536 EXEC_REG_SZ_2=4096 "
        "CACHE_REG_CNT=5 CACHE_REG_BASE_0=64'h80001080 CACHE_REG_SZ_0=268431232 "
        "CACHE_REG_BASE_1=64'h80000000 CACHE_REG_SZ_1=4096"
    ).split():
        files.extend(["-G", setting])
    for path in re.findall(r"\$\(cva6_dir\)/(\S+\.sv)\b", (vsrc / "Makefile").read_text()):
        path = path.replace("src/fpu/src/fpu_div_sqrt_mvp/", "src/fpu_div_sqrt_mvp/")
        root, component, *rel = Path(path).parts
        files.append(deps[component].joinpath(*rel) if root == "src" and component in deps else core / path)
    return moore_modules(vsrc, "CVA6CoreBlackbox", files + ["CVA6CoreBlackbox.sv"])


def check(tmp: Path) -> None:
    out = tmp / "out"
    name = cva6.build(out)
    # A staged Chipyard checkout can link the generator directory. Its
    # flattened BlackBox input must omit the standalone CPU instantiation.
    staged = tmp / "staged"
    staged.mkdir()
    (tmp / "cva6").symlink_to(staged, target_is_directory=True)
    resource = tmp / "cva6/src/main/resources/cva6/vsrc/CVA6CoreBlackbox.preprocessed.sv"
    cva6.raw_rtl(resource)
    raw = resource.read_text()
    if "module CVA6CoreBlackbox" not in raw or f"module {name}" in raw or '`include "' in raw:
        raise ValueError("CVA6 black box is not self contained")
    files = (out / "filelist.f").read_text().splitlines()
    if files != [f"{name}.sv"]:
        raise ValueError("Unexpected CVA6 file list")
    rtl = (out / files[0]).read_text()
    if not rtl.startswith(raw):
        raise ValueError("Standalone and embedded CVA6 sources differ")

    local = ROOT / ".tools/lean/bin/lean"
    lean = os.environ.get("LEAN", str(local) if local.is_file() else "lean")
    theorem = tmp / "Map.lean"
    theorem.write_text(cva6.proof(out))
    subprocess.run([lean, "-DwarningAsError=true", theorem], check=True)
    # Enlarge one cacheable interval into the uncached host window. The
    # generated theorem must observe this one-byte change in the SV file.
    invalid = tmp / "invalid"
    invalid.mkdir()
    (invalid / files[0]).write_text(rtl.replace(".CACHE_REG_SZ_1(64'h1000)", ".CACHE_REG_SZ_1(64'h1001)"))
    theorem.write_text(cva6.proof(invalid))
    check_bad = subprocess.run([lean, theorem], capture_output=True, text=True)
    if not check_bad.returncode or "counterexample" not in (check_bad.stdout + check_bad.stderr):
        raise ValueError("Expected Lean to find a cacheability counterexample")

    moved = tmp / "moved"
    moved.mkdir()
    shutil.move(out / files[0], moved / files[0])
    modules = moore_modules(moved, name, files)
    del modules[name]
    if len(modules) != 128 or modules != original():
        raise ValueError("CVA6 module bodies differ from direct source elaboration")

    subprocess.run(
        [circt_verilog(), "--ir-hw", f"--top={name}", *files, "-o", "design.mlir"], cwd=moved, check=True
    )
    ir = (moved / "design.mlir").read_text()
    modules = set(re.findall(r"^  hw\.module (?:private )?@(\w+)\(", ir, re.M))
    required = {
        name, "CVA6CoreBlackbox", "ariane", "axi_riscv_atomics_wrap", "wt_dcache",
        "cva6_icache", "fpnew_top", "mmu", "ptw", "csr_regfile", "pmp",
    }
    if "hw.module.extern" in ir or required - modules:
        raise ValueError(f"Incomplete CVA6 hierarchy, missing {sorted(required - modules)}")
    ports = next(line for line in ir.splitlines() if f"hw.module @{name}(" in line)
    for port in (
        "in %hart_id_i : i64",
        "out axi_req_o_aw_bits_id : i4",
        "out axi_req_o_aw_bits_addr : i64",
        "out axi_req_o_w_bits_data : i64",
        "in %axi_resp_i_r_bits_data : i64",
    ):
        if port not in ports:
            raise ValueError(f"Missing CVA6 port {port}")
    print(f"PASS: CVA6 memory map, 128 matching Moore bodies and {len(modules)} resolved HW modules")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="fc-cva6-") as td:
        check(Path(td))
