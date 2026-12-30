"""Check TileLink-C arbitration, writeback and early/late GrantAck behavior."""

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
from sources import circt_verilog


def check(n: int, tmp: Path):
    rtl = ROOT / "cold/chipyard/NativeCoherence.sv"
    bench = Path(__file__).resolve().with_suffix(".sv")
    subprocess.run([circt_verilog(), "--ir-hw", "--top=NativeCoherence", "-G", f"N={n}",
                    rtl, "-o", os.devnull], check=True, cwd=tmp)
    subprocess.run(["iverilog", "-g2012", "-s", "test", "-P", f"test.N={n}",
                    "-o", "sim", rtl, bench], check=True, cwd=tmp)
    result = subprocess.check_output(["vvp", "sim"], cwd=tmp, timeout=10, text=True)
    if f"PASS TL-C N={n}," not in result:
        raise AssertionError(result)
    print(result.splitlines()[0])


def handoff(out, bus, bounds, bench="chipyard_coherence_boot.sv", *, assets=None, record=False):
    import native_system as system

    bus["transactions"] = 8
    (out / "tiles.svh").write_text(system.coherent(out, bus, bounds, assets or system.HERE))
    monitor = ["-DPAIR_RVFI", "-I", ROOT / "cold/rvfi", ROOT / "formal/RVFIOrder.sv"] if record else []
    if record:
        monitor[:0] = [f"-DHART{i}_ROCKET" for i, tile in enumerate(bus["tiles"]) if tile == "rocket"]
    subprocess.run(["iverilog", "-g2012", "-s", "test", "-DRANDOMIZE_REG_INIT",
                    "-DRANDOMIZE_MEM_INIT", "-DRANDOM=32'h0", "-o", "pair", *monitor,
                    *(system.TILE_NAMES[k] + ".sv" for k in bounds), "NativeFabric.sv",
                    ROOT / "tests" / bench], cwd=out, check=True)
    result = subprocess.run(["vvp", "pair", *(["+record"] if record else [])], cwd=out, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, timeout=120, check=False)
    passed = [line for line in result.stdout.splitlines() if line.startswith("PASS handoff")]
    pair = " + ".join(bus["tiles"])
    if result.returncode or not passed or "ERROR" in result.stdout:
        raise AssertionError(f"{pair} handoff failed\n{result.stdout[-2048:]}")
    print(f"{pair} {passed[0]}", flush=True)


def homogeneous(tmp: Path, kind: str, *, hw=False):
    import native_system as system

    # BOOM and Shuttle variants share module names, so build each pair in
    # its own directory and negotiate the bus for the actual two clients.
    out = tmp / kind
    out.mkdir()
    work = out / "work"
    if kind == "vexii":
        bounds, bus = system.compile_vexii(work, out, [kind] * 2, profile="icarus")
    else:
        if hw:
            bounds = system.elaborate_tile(kind, 2, work, out, system.UPSTREAM, False)
            system.lower_tile(kind, work, out, "hw-icarus")
        else:
            bounds = system.compile_tile(kind, 2, work, out, system.UPSTREAM, False, profile="icarus")
        bus = system.negotiate(out, [kind] * 2, [bounds["endSourceId"]] * 2)
    handoff(out, bus, {kind: bounds})
    if kind == "boom":
        handoff(out, bus, {kind: bounds}, "boom_competing.sv")
    return bounds


def boot(tmp: Path):
    import native_system as system

    # Reuse just this test run's matching tile definitions for the mixed pair.
    pair = ["rocket", "boom"]
    bounds = {k: homogeneous(tmp, k) for k in pair}
    mixed = tmp / "mixed"
    mixed.mkdir()
    for k in pair:
        shutil.copy(tmp / k / (system.TILE_NAMES[k] + ".sv"), mixed)
    system.namespace_rocket(mixed)
    bus = system.negotiate(mixed, pair, [bounds[k]["endSourceId"] for k in pair])
    handoff(mixed, bus, bounds)
    for kind in ("boom3", "vexii", *(("shuttle", "shuttle3") if os.getenv("FC_EXTERNAL_CORES") else ())):
        homogeneous(tmp, kind)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    simulations = parser.add_mutually_exclusive_group()
    simulations.add_argument("--boot", action="store_true", help="also compile and simulate CPU pairs")
    simulations.add_argument("--boom", action="store_true", help="also simulate both Large BOOM v4 handoffs")
    simulations.add_argument("--hw-boom", action="store_true", help="run both BOOM handoffs via HW/Comb/Seq")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for harts in (1, 2, 3, 64):
            check(harts, Path(tmp))
        if args.boot:
            boot(Path(tmp))
        if args.boom or args.hw_boom:
            homogeneous(Path(tmp), "boom", hw=args.hw_boom)
