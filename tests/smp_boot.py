"""Boot two cache-enabled CVA6 harts and execute a shared RV64A payload."""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from adapter_boot import simulate


def image():
    """Assemble only the instructions below, with no cross-toolchain dependency."""
    code, labels, branches = [], {}, []
    base, msip, one, value, addr, hart, old, operand, expected, count, status = range(5, 16)

    def label(name):
        labels[name] = len(code)

    def branch(name, a=0, b=0, ne=False):
        branches.append((len(code), name))
        code.append(b << 20 | a << 15 | int(ne) << 12 | 0x63)

    def addi(rd, rs, n):
        code.append((n & 4095) << 20 | rs << 15 | rd << 7 | 0x13)

    def load(rs, offset=0, size=3):
        code.append(offset << 20 | rs << 15 | size << 12 | old << 7 | 3)

    def store(rs, offset, data, size=3):
        code.append((offset >> 5) << 25 | data << 20 | rs << 15 | size << 12 | (offset & 31) << 7 | 0x23)

    def fence():
        code.append(0x0FF0000F)

    def atomic(op, size=3, data=one):
        flags = 2 if op == 2 else 1 if op == 3 else 3  # LR.aq, SC.rl, AMO.aqrl
        code.append(op << 27 | flags << 25 | data << 20 | addr << 15 | size << 12 | old << 7 | 0x2F)

    def check(n):
        addi(expected, 0, n)
        addi(status, 0, 4 * len(code))  # failed check reports its PC offset
        branch("fail", old, expected, ne=True)

    def poll(name, rs, offset, size=3, wait_zero=False):
        label(name)
        load(rs, offset, size)
        branch(name, old, 0, ne=wait_zero)

    def request(name, flag):
        store(msip, flag, one, 2)
        poll(name, msip, flag, 2, wait_zero=True)

    def acknowledge(flag):
        fence()
        store(msip, flag, 0, 2)
        fence()

    code.append(0x2000 | base << 7 | 0x17)  # auipc x5,2 -> cacheable RAM at 0x80002000
    code.append(0x02000000 | msip << 7 | 0x37)
    addi(one, 0, 1)
    addi(value, 0, 42)
    branch("peer", hart, 0, ne=True)

    # Cache the last sector before allowing the peer to change it. No
    # fences or local maintenance between reads can hide a missing snoop.
    load(base, 56)
    check(0)
    store(msip, 0, one, 2)
    poll("coherent", base, 56)
    check(42)
    store(msip, 0, 0, 2)
    fence()

    # An unrelated MMIO handshake brackets the peer's interfering store.
    # A fresh LR immediately followed by SC must then succeed. Test the
    # upper word as well, where SC status requires the saved byte offset.
    for size, where, flag in ((3, 72, 4), (2, 132, 0)):
        addi(addr, base, where)
        atomic(2, size, 0)
        check(0)
        request(f"peer_store_{size}", flag)
        atomic(3, size)
        check(1)
        load(addr, size=size)
        check(42)
        atomic(2, size, 0)
        atomic(3, size)
        check(0)
        load(addr, size=size)
        check(1)

        # Repeat the same handshake with two simultaneous reservations.
        # The peer's LR must leave our reservation intact. Our successful
        # SC then invalidates its reservation.
        atomic(2, size, 0)
        check(1)
        request(f"peer_lr_{size}", flag)
        atomic(3, size, value)
        check(0)
        request(f"peer_sc_{size}", flag)
        load(addr, size=size)
        check(1)

    # Each instruction checks the previous value, including sign extension.
    # Each write must survive the next operation on the same address.
    for size, where in ((2, 196), (3, 264)):
        addi(addr, base, where)
        for opcode, source, previous in (
            (1, -5, 0),  # swap
            (0, 12, -5),  # add
            (12, 3, 7),  # and
            (8, 12, 3),  # or
            (4, 20, 15),  # xor
            (16, -4, 27),  # min
            (20, 9, -4),  # max
            (28, -12, 9),  # maxu
            (24, 13, -12),  # minu
        ):
            addi(operand, 0, source)
            atomic(opcode, size, operand)
            check(previous)
        load(addr, size=size)
        check(13)
    store(msip, 0, one, 2)
    branch("race")

    label("peer")
    poll("first_signal", msip, 0, 2)
    store(base, 56, value)
    fence()
    for size, where, flag in ((3, 72, 4), (2, 132, 0)):
        poll(f"lr_{size}", msip, flag, 2)
        store(base, where, value, size)
        acknowledge(flag)
        poll(f"second_lr_{size}", msip, flag, 2)
        addi(addr, base, where)
        atomic(2, size, 0)
        check(1)
        acknowledge(flag)
        poll(f"sc_{size}", msip, flag, 2)
        atomic(3, size)
        check(1)
        load(addr, size=size)
        check(42)
        atomic(2, size, 0)
        atomic(3, size)
        check(0)
        acknowledge(flag)
    poll("race_signal", msip, 0, 2)

    # Both harts increment one doubleword eight times. The bench checks
    # that every old value from 0 to 15 was observed exactly once.
    label("race")
    addi(addr, base, 320)
    addi(count, 0, 8)
    label("increment")
    atomic(0)
    addi(count, count, -1)
    branch("increment", count, 0, ne=True)
    addi(addr, base, 384)
    atomic(0)
    addi(expected, 0, 2)
    label("barrier")
    load(addr)
    branch("barrier", old, expected, ne=True)
    load(base, 320)
    check(16)
    addi(status, 0, 1)
    label("fail")
    branch("peer_status", hart, 0, ne=True)
    store(base, 448, status)
    branch("stop")
    label("peer_status")
    store(base, 512, status)
    label("stop")
    branch("stop")

    for pc, name in branches:
        off = (labels[name] - pc) * 4
        assert -4096 <= off < 4096
        code[pc] |= (
            (off >> 12 & 1) << 31 | (off >> 5 & 63) << 25 | (off >> 1 & 15) << 8 | (off >> 11 & 1) << 7
        )
    if len(code) % 2:
        code.append(0x13)
    return "\n".join(
        f"    mem[{i // 2}] = 64'h{code[i + 1]:08x}_{code[i]:08x};" for i in range(0, len(code), 2)
    )


def round_trip(product, out):
    """Re-export the actual specialized memory path in a temporary simulation tree."""
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cold/chipyard"))
    from sources import circt_verilog

    circt = circt_verilog()
    firtool = os.environ.get("FIRTOOL") or Path(circt).with_name("firtool")
    out.mkdir()
    for file in ("filelist.f", *(product / "filelist.f").read_text().splitlines()):
        if Path(file).name != file:
            raise ValueError("expected a flat product file list")
        shutil.copyfile(product / file, out / file)
    top = out / "NativeSystem.sv"
    sv = top.read_text()
    for module, count in (
        ("NativeFabric", 1),
        ("NativeResponses", 1),
        ("NativeMemory", 1),
        ("NativeAXI4TL", 2),
    ):
        instance = rf"^  {module}(?: #\(([^\n]+)\))? (\w+) \("
        matches = re.findall(instance, sv, re.MULTILINE)
        if len(matches) != count or len({params for params, _ in matches}) != 1:
            raise ValueError(f"expected a single specialization of {module}")
        params = [f"-G{name}={value}" for name, value in re.findall(r"\.(\w+)\(([^)]+)\)", matches[0][0])]
        subprocess.run(
            [
                circt,
                "--ir-hw",
                "--single-unit",
                "-DSYNTHESIS",
                f"--top={module}",
                *params,
                f"{module}.sv",
                "-o",
                "stage.mlir",
            ],
            cwd=out,
            check=True,
        )
        subprocess.run(
            [
                firtool,
                "--format=mlir",
                "--verilog",
                "--strip-debug-info",
                "--lowering-options=disallowLocalVariables,noAlwaysComb",
                "stage.mlir",
                "-o",
                f"{module}.sv",
            ],
            cwd=out,
            check=True,
        )
        # The exported modules have concrete widths and no parameter declarations.
        sv = re.sub(instance, rf"  {module} \2 (", sv, flags=re.MULTILINE)
    top.write_text(sv)
    return out


def boot(product, seed=0, lowered=False):
    if not 0 <= seed < 2**32:
        raise ValueError("seed must be an unsigned 32-bit integer")
    bus = json.loads((product / "fabric.json").read_text())
    if bus["tiles"] != ["CVA6", "CVA6"] or bus["adapters"]["CVA6"]["top"] != "CoherentCVA6":
        raise ValueError("expected two coherent CVA6 harts")
    template = Path(__file__).resolve().with_suffix(".sv").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        bench = Path(tmp) / "smp_boot.sv"
        payload = f"    seed = 32'd{seed};\n" + image()
        bench.write_text(template.replace("    // PAYLOAD", payload))
        if lowered:
            product = round_trip(product, Path(tmp) / "lowered")
        simulate(product, bench, "PASS CVA6 SMP")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("product", type=Path, help="output of examples/products/cva6-smp.yaml")
    parser.add_argument(
        "--round-trip", action="store_true", help="re-export the fabric and bridges via CIRCT HW"
    )
    parser.add_argument(
        "--seed",
        type=int,
        default=0,
        help="32-bit seed for randomized AXI stalls and latency (default 0 uses fixed timing)",
    )
    args = parser.parse_args()
    boot(args.product, args.seed, args.round_trip)
