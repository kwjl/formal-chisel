"""Observe a single emitted Large BOOM or Big Rocket tile at retirement."""

import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))

import generator
import native_system as system


def tile(out, core, archive):
    """Use the same native tile elaborator, with Icarus-compatible export."""
    work = out / "work"
    if archive:
        assets = out / "assets"
        assets.mkdir()
        meta = generator.read_generator(archive, assets)
        if meta["top"] != generator.SYSTEM:
            raise ValueError("expected a ChipyardSystem generator")
        family = "LargeBoom" if core == "boom" else "BigRocket"
        product = generator.Product({"cores": [{"generator": family}]}, assets, out)
        boundary = product.tile(core, work, out)
        system.lower_tile(core, work, out, "icarus")
        depth = product.transactions
    else:
        boundary = system.compile_tile(
            core, 1, work, out, system.UPSTREAM, False, profile="icarus"
        )
        assets, depth = system.HERE, 8
    bus = system.negotiate(out, [core], [boundary["endSourceId"]])
    bus["transactions"] = depth
    (out / "tiles.svh").write_text(system.coherent(out, bus, {core: boundary}, assets))
    return boundary, assets


def compile_monitor(out, core):
    subprocess.run(
        [
            "iverilog",
            "-g2012",
            "-s",
            "test",
            "-I",
            ROOT / "cold/rvfi",
            "-DRANDOMIZE_REG_INIT",
            "-DRANDOMIZE_MEM_INIT",
            "-DPRINTF_COND=0",
            "-DRANDOM=32'h0",
            *(["-DBOOM"] if core == "boom" else []),
            "-o",
            "sim",
            system.TILE_NAMES[core] + ".sv",
            "NativeFabric.sv",
            ROOT / "formal/RVFIOrder.sv",
            ROOT / "tests/rvfi.sv",
        ],
        cwd=out,
        check=True,
    )


def simulate(out, core, words, count, *, pins=None):
    (out / "program.hex").write_text("\n".join(words) + "\n")
    result = subprocess.run(
        ["vvp", "sim", f"+words={len(words)}", f"+count={count}", *(["+pins"] if pins else [])],
        cwd=out,
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    lines = result.stdout.splitlines()
    records = [line for line in lines if line.startswith("RVFI ")]
    if (
        result.returncode
        or "ERROR" in result.stdout
        or "ERROR" in result.stderr
        or f"PASS RVFI {count + 3} instructions" not in lines
        or len(records) != count + 3
    ):
        raise RuntimeError(
            f"{core} retirement simulation failed\n{result.stdout[-2000:]}\n{result.stderr[-1000:]}"
        )
    for i, line in enumerate(records):
        if (
            not re.fullmatch(r"RVFI(?: [0-9a-f]+){10}", line)
            or int(line.split()[1], 16) != i
        ):
            raise RuntimeError(f"invalid RVFI record {i}: {line}")
    if pins:
        pins.write_bytes((out / "pins.txt").read_bytes())
    return "\n".join(records) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", required=True, choices=("boom", "rocket"))
    parser.add_argument(
        "--hex", required=True, type=Path, help="one 32-bit hex word per line"
    )
    parser.add_argument(
        "--count", required=True, type=int, help="exclude three trampoline instructions"
    )
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--generator", type=Path, help="compiled ChipyardSystem .fcgen")
    args = parser.parse_args()
    words = [line.strip() for line in args.hex.read_text().splitlines()]
    if not (
        1 <= len(words) <= 16384
        and 1 <= args.count <= 16384
        and all(re.fullmatch(r"[0-9a-fA-F]{8}", w) for w in words)
    ):
        parser.error("expected count in 1..16384 and 1..16384 hexadecimal 32-bit words")
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        tile(out, args.core, args.generator)
        compile_monitor(out, args.core)
        trace = simulate(out, args.core, words, args.count)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(trace)


if __name__ == "__main__":
    main()
