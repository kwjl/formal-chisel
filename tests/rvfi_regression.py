"""Check individual BOOM and Rocket traces and paired atomic workloads."""

import argparse
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

from rvfi import ROOT, compile_monitor, simulate, system, tile

FC = ROOT / "target/release/fc"
# AUIPC t0,2; LD t2,0(t0) on a cold line. Two nonzero operands followed
# by ADD, SUB, XOR, OR, AND; terminal JAL x0,0.
COLD = """00002297
0002b383
00a00513
00300593
00b50633
40b506b3
00b54733
00b567b3
00b57833
0000006f"""
# AUIPC t0,2; LI t1,40; repeat SW/LW/ADDI/BNE. Force reuse of BOOM
# queue entries and ROB rows with a taken branch and a final fall-through.
WRAP = """00002297
02800313
0062a023
0002a383
fff30313
fe031ae3
0000006f"""


def workloads():
    words = (ROOT / "examples/rvfi/loads.hex").read_text().split()
    yield "Loads", words, len(words)
    # Partially overwrite a negative doubleword with SH, SB, SW, then
    # revisit it after writing a second cache line. Check signed and
    # unsigned loads, including the earlier contents of untouched bytes.
    overlay = (ROOT / "examples/rvfi/overlay.hex").read_text().split()
    yield "Overlay", overlay, len(overlay)
    # Two seven-instruction loops on thirteen lines at 4 KiB spacing.
    # All four beats carry a nonzero doubleword after the first pass.
    pressure = (ROOT / "examples/rvfi/pressure.hex").read_text().split()
    yield "Pressure", pressure, 8 + 2 * 13 * 7
    yield "Cold", COLD.split(), len(COLD.split())
    yield "Wrap", WRAP.split(), 2 + 40 * 4 + 1


def verify(program, trace, count, cert):
    return subprocess.run(
        [
            FC,
            "verify-rvfi",
            "--program",
            program,
            "--trace",
            trace,
            "--count",
            str(count),
            "--out",
            cert,
        ],
        cwd=ROOT,
        check=False,
        capture_output=True,
        text=True,
    )


def altered_rtl(folder, core, output):
    # Corrupt the tile itself before compiling a second simulation. Leave the
    # observer, ELF, Sail, orderer and programs untouched.
    rtl = folder / (system.TILE_NAMES[core] + ".sv")
    source = rtl.read_text()

    def replace(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise AssertionError(f"unrecognized {core} mutation target: {old}")
        source = source.replace(old, new)

    if core == "rocket":
        # Flip bit zero on the actual store path between the core and DCache.
        replace(
            "io_dmem_s1_data_data = mem_ctrl_fp ? io_fpu_store_data : mem_reg_rs2;",
            "io_dmem_s1_data_data = mem_ctrl_fp ? io_fpu_store_data : (mem_reg_rs2 ^ 64'h1);",
        )
        name, expected = "Loads", "retirement 5 at 0x80000008: mem_wdata"
    else:
        # Inject a stuck-low bit on ALU results ending in 0xd. On the cold
        # program this changes ADD's writeback, regardless of ALU scheduling.
        for i in range(3):
            wire = f"_alu_exe_unit_{i}_io_alu_resp_bits_data"
            pin = f".io_write_ports_{i + 2}_bits_data "
            replace(
                f"{pin}({wire})",
                f"{pin}({wire}[3:0] == 4'hd ? ({wire} & ~64'h8) : {wire})",
            )
        name, expected = "Cold", "retirement 7 at 0x80000010: rd_wdata"

    rtl.write_text(source)
    compile_monitor(folder, core)
    program = output / f"{name}.hex"
    words = program.read_text().split()
    events = folder / "corrupt.txt"
    events.write_text(simulate(folder, core, words, len(words)))
    certificate = folder / "Corrupt.lean"
    result = verify(program, events, len(words), certificate)
    if result.returncode == 0 or certificate.exists() or expected not in result.stderr:
        raise AssertionError(
            f"expected {expected} discrepancy, got {result.stdout} {result.stderr}"
        )
    print(f"PASS {core} RTL mutation rejected at {expected}", flush=True)


def check(core, archive, output, shared):
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        boundary, assets = tile(folder, core, archive)
        # Keep the original modules for all four two-hart compositions.
        # The fault-injection tests below overwrite only the private copies.
        shutil.copyfile(folder / (system.TILE_NAMES[core] + ".sv"), shared / (system.TILE_NAMES[core] + ".sv"))
        shutil.copyfile(assets / "NativeFabric.sv", shared / "NativeFabric.sv")
        from fabric_proof import FORMAL, module_proof

        name = core.title() + "ALU"
        binding = json.loads((FORMAL / "modules.json").read_text())[name]
        (output / f"Sim{name}.lean").write_text(
            module_proof(folder, "Sim" + name, binding)
        )
        compile_monitor(folder, core)
        for name, words, count in workloads():
            trace = simulate(folder, core, words, count, pins=output / f"{name}.pins")
            program = output / f"{name}.hex"
            records = output / f"{name}.txt"
            program.write_text("\n".join(words) + "\n")
            records.write_text(trace)
            result = verify(program, records, count, output / f"{name}.lean")
            if result.returncode:
                raise RuntimeError(
                    f"{name} check failed: {result.stdout} {result.stderr}"
                )
            print(result.stdout.strip(), flush=True)
        if core == "boom":
            # Reuse the unmodified emitted tile twice with a fresh negotiation.
            # Isolate the pair from the subsequent single-tile mutation.
            from chipyard_coherence import handoff

            pair = folder / "two"
            pair.mkdir()
            (pair / "BoomTile.sv").symlink_to(folder / "BoomTile.sv")
            bus = system.negotiate(pair, [core] * 2, [boundary["endSourceId"]] * 2)
            handoff(pair, bus, {core: boundary}, "boom_competing.sv", assets=assets, record=True)
            (output / "Competing.pins").write_bytes((pair / "competing.pins").read_bytes())
            for hart in ("hart0.rvfi", "hart1.rvfi"):
                (output / hart).write_bytes((pair / hart).read_bytes())
        altered_rtl(folder, core, output)
        return boundary


def atomic_pair(shared, boundaries, tiles, output):
    from chipyard_coherence import handoff

    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as temp:
        pair = Path(temp)
        bounds = {tile: boundaries[tile] for tile in tiles}
        for kind in bounds:
            shutil.copy(shared / (system.TILE_NAMES[kind] + ".sv"), pair)
        if len(bounds) > 1:
            system.namespace_rocket(pair)
        bus = system.negotiate(pair, tiles, [bounds[t]["endSourceId"] for t in tiles])
        shutil.copy(ROOT / "examples/rvfi/atom.hex", pair)
        handoff(pair, bus, bounds, "atomic_handoff.sv", assets=shared, record=True)
        for hart in (0, 1):
            for ext in ("rvfi", "pins"):
                shutil.copy(pair / f"atom{hart}.{ext}", output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generator", type=Path, help="compiled ChipyardSystem .fcgen")
    parser.add_argument("--out", type=Path, default=ROOT / "build/rvfi/regression")
    args = parser.parse_args()
    output = args.out.resolve()
    with tempfile.TemporaryDirectory() as temp:
        shared = Path(temp)
        boundaries = {core: check(core, args.generator, output / core, shared)
                      for core in ("rocket", "boom")}
        for name, tiles in (("rocket", ["rocket", "rocket"]), ("boom", ["boom", "boom"]),
                            ("mixed", ["boom", "rocket"]), ("reverse", ["rocket", "boom"])):
            atomic_pair(shared, boundaries, tiles, output / name)
    for name, _, _ in workloads():
        traces = {
            (output / core / f"{name}.txt").read_bytes() for core in ("rocket", "boom")
        }
        if len(traces) != 1:
            raise AssertionError(f"inconsistent RTL observations for {name}")
    print("PASS BOOM and Rocket retirement, cold reads, queue reuse and arithmetic")


if __name__ == "__main__":
    main()
