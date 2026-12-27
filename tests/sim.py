#!/usr/bin/env python3
"""Run Icarus on Cluster.sv and compare every retirement and memory request to RV64I."""

import argparse
import os
import random
import subprocess
import tempfile
from pathlib import Path

MASK = (1 << 64) - 1
PORTS = """pc insn insn_valid insn_ready mem_addr mem_size mem_write mem_wdata
           mem_valid mem_ready mem_rdata commit_valid commit_pc commit_insn
           commit_rd commit_data issue_valid issue_pc trap""".split()


def signed(x, bits):
    sign = 1 << (bits - 1)
    return ((x & (2 * sign - 1)) ^ sign) - sign


def imm(rd, rs1, value, f3=0, op=0x13):
    return (value & 4095) << 20 | rs1 << 15 | f3 << 12 | rd << 7 | op


def store(rs1, rs2, size, offset):
    return imm(offset & 31, rs1, (offset & ~31) | rs2, size, 0x23)


def branch(rs1, rs2, cond, delta):
    lo = (delta & 30) | ((delta >> 11) & 1)
    hi = (delta & 0x7e0) | ((delta >> 1) & 0x800)
    return imm(lo, rs1, hi | rs2, cond, 0x63)


def jal(rd, delta):
    field = ((delta & 0x100000) << 11 | (delta & 0x7fe) << 20 |
             (delta & 0x800) << 9 | (delta & 0xff000))
    return field | rd << 7 | 0x6f


def programs(hart, seed):
    rng = random.Random(seed + hart)
    p = [
        imm(1, 0, 0, 3, 3),  # LD, blocked by the memory driver
        imm(2, 1, -1),       # dependent on the LD
        imm(3, 0, 42),       # must be able to issue first
        # Seven more consumers to exercise all available issue lanes at wakeup.
        imm(4, 1, 1), imm(0, 1, 111),  # x0 write discarded
        imm(8, 1, 63, 1), imm(9, 1, 0x43f, 5), imm(10, 1, 63, 5),
        imm(5, 1, -3), imm(1, 1, 1),  # same source/destination
        0x80000337, 0xfffff397,       # LUI and AUIPC with negative offsets
    ]
    # Short dependency distances force RAW, WAR and WAW overlaps across ROB wraps.
    for _ in range(8):
        for op in [0x33, 0x3b, 0x13, 0x1b]:
            for f3 in ([0, 1, 5] if op & 8 else range(8)):
                a, b, rd = (rng.randrange(12) for _ in range(3))
                if op & 32:
                    if f3 in (0, 5) and rng.randrange(2):
                        b |= 0x400  # SUB or SRA
                elif f3 in (1, 5):
                    b = rng.randrange(32 if op & 8 else 64)
                    if f3 == 5 and rng.randrange(2):
                        b |= 0x400
                else:
                    b = rng.randrange(4096)
                p.append(imm(rd, a, b, f3, op))

    p += [imm(20, 0, 40), imm(21, 0, -113)]
    for size in range(4):
        offset = (1 << size) - 40
        p += [store(20, 21, size, offset), imm(22, 20, offset, size, 3)]
        if size < 3:
            p.append(imm(23, 20, offset, size + 4, 3))
    p += [imm(24, 0, 0, 3, 3), 0x0ff0000f]  # Reload combined bytes and FENCE.

    # Skipped stores and illegal instructions must have no architectural effects.
    p += [jal(11, 12), store(0, 21, 0, 0), 0,
          0x00000697, imm(12, 13, 17, 0, 0x67), store(0, 21, 3, 8), 0]
    for cond in (0, 1, 4, 5, 6, 7):
        for a, b in [(20, 20), (21, 20), (20, 21)]:
            p += [branch(a, b, cond, 8), imm(22, 22, 1)]
    p += [imm(25, 0, 6), imm(25, 25, -1), branch(25, 0, 1, -4)]
    p += [imm(26, 0, 3), imm(26, 26, -1), branch(26, 0, 0, 8), jal(27, -8)]

    # Each program ends at its final word with a precise, sticky fault.
    faults = [
        imm(2, 0, 1, 3, 3), store(0, 1, 2, 2),      # misaligned LD and SW
        jal(1, 2), branch(0, 0, 0, 2),               # misaligned JAL and BEQ
        imm(2, 0, 32, 1, 0x1b), 0x02000033,          # reserved SLLIW and MUL
    ]
    return [p + [0]] + [[imm(1, 1, 7), fault] for fault in faults]


def reference(program, hart):
    """Sequential model for the generated legal stream, before its terminal fault."""
    regs = [0] * 32
    ram = bytearray(64)
    ram[:8] = (0x80000001000000fe + hart).to_bytes(8, "little")
    pc = 0
    while pc != 4 * (len(program) - 1):
        word = program[pc // 4]
        op, rd, f = word & 127, word >> 7 & 31, word >> 12 & 7
        a, b = regs[word >> 15 & 31], regs[word >> 20 & 31]
        i = signed(word >> 20, 12)
        nxt, result = pc + 4, 0
        if op in (0x33, 0x3b, 0x13, 0x1b):
            bits = 32 if op & 8 else 64
            if not op & 32:
                b = i & MASK
            shift = b % bits
            alt = bool(word & (1 << 30))
            right = signed(a, bits) if alt else a % (1 << bits)
            result = [
                a - b if alt and op & 32 else a + b, a << shift,
                int(signed(a, 64) < signed(b, 64)), int(a < b),
                a ^ b, right >> shift, a | b, a & b,
            ][f]
            result = signed(result, bits)
        elif op in (0x37, 0x17):
            result = signed(word & ~4095, 32) + (pc if op == 0x17 else 0)
        elif op in (3, 0x23):
            write = op == 0x23
            size = f & 3
            n = 1 << size
            addr = (a + ((i & ~31) | rd if write else i)) & MASK
            data = b % (1 << (n * 8)) if write else 0
            yield ("M", int(write), addr, size, data)
            if write:
                rd = 0
                ram[addr:addr + n] = data.to_bytes(n, "little")
            else:
                result = int.from_bytes(ram[addr:addr + n], "little", signed=f < 4)
        elif op == 0x63:
            cond = {0: a == b, 4: signed(a, 64) < signed(b, 64), 6: a < b}
            if cond[f & 6] != bool(f & 1):
                nxt = pc + signed((rd & 30) | (rd & 1) << 11 |
                                  (i & 0x7e0) | (i & 0x800) << 1, 13)
            rd = 0
        elif op == 0x6f:
            result = pc + 4
            delta = ((word >> 31) << 20 | (word & 0xff000) |
                     (word >> 20 & 1) << 11 | (word >> 21 & 1023) << 1)
            nxt = pc + signed(delta, 21)
        elif op == 0x67:
            result = pc + 4
            nxt = (a + i) & ~1
        elif op == 0x0f:
            rd = 0
        else:
            raise ValueError(f"unexpected reference instruction {word:08x}")
        if rd:
            regs[rd] = result & MASK
        yield ("C", pc, word, rd, regs[rd])
        pc = nxt


def simulate(args, tmp):
    expected = {}
    for h in range(args.cores):
        scenarios = programs(h, args.seed)
        with (tmp / f"hart{h}.hex").open("w") as rom:
            for phase, program in enumerate(scenarios):
                expected[h, phase] = list(reference(program, h))
                print(f"@{1024*phase:x}", file=rom)
                for word in program + [0] * (1024 - len(program)):
                    print(f"{word:08x}", file=rom)
    ports = [f".h{h}_{p}({p}[{h}])" for h in range(args.cores) for p in PORTS]
    (tmp / "ports.svh").write_text(",\n".join(ports) + "\n")
    subprocess.run([
        os.getenv("IVERILOG", "iverilog"), "-g2012", "-s", "bench", "-o", "sim",
        f"-DCORES={args.cores}", f"-DISSUE={args.issue}", f"-DPHASES={len(scenarios)}",
        str(args.sv.resolve()), str(Path(__file__).resolve().with_name("bench.sv")),
    ], cwd=tmp, check=True)
    run = subprocess.run([os.getenv("VVP", "vvp"), "sim"], cwd=tmp, text=True,
                         stdout=subprocess.PIPE)
    actual = {k: [] for k in expected}
    issued, dispatched = {}, {}
    for line in run.stdout.splitlines():
        parts = line.split()
        if not parts or parts[0] not in ("D", "I", "M", "C"):
            print(line)
            continue
        kind, h, index, *fields = parts
        try:
            values = tuple(int(x, 16) for x in fields)
        except ValueError:
            raise SystemExit(f"unknown trace value in {line}")
        if kind in ("I", "D"):
            log = issued if kind == "I" else dispatched
            log.setdefault((int(h), values[0]), int(index))
        else:
            a, b, c, d = values
            if kind == "M":
                d %= 1 << (8 << c)  # Only the addressed store bytes matter.
            actual[int(h), int(index)].append((kind, a, b, c, d))
    for key, want in expected.items():
        got = actual[key]
        if got != want:
            index = next((i for i, (a, b) in enumerate(zip(got, want)) if a != b),
                         min(len(got), len(want)))
            raise SystemExit(f"hart {key[0]}, phase {key[1]}, event {index}: "
                             f"expected {want[index:index+1]}, got {got[index:index+1]}")
    run.check_returncode()
    for h in range(args.cores):
        prefix = [(h, pc) for pc in range(0, 40, 4)]
        if any(k not in issued or k not in dispatched for k in prefix):
            raise SystemExit(f"hart {h}: missing dispatch or issue trace")
        if issued[h, 8] >= issued[h, 4]:
            raise SystemExit(f"hart {h}: no out-of-order issue around stalled load")
        wake = issued[h, 4]
        waiting = [k for k in prefix if k[1] not in (0, 8) and dispatched[k] < wake]
        expected_width = min(args.issue, len(waiting))
        if sum(issued[k] == wake for k in waiting) != expected_width:
            raise SystemExit(f"hart {h}: expected {expected_width} simultaneous load consumers")
    commits = sum(event[0] == "C" for events in actual.values() for event in events)
    print(f"PASS: {args.cores} harts, {commits} retirements, {len(expected)} traps, "
          f"out-of-order issue, seed {args.seed}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sv", type=Path, default=Path("build/Cluster.sv"))
    parser.add_argument("--cores", type=int, default=2)
    parser.add_argument("--issue", type=int, default=2)
    parser.add_argument("--seed", type=int, default=7919)
    args = parser.parse_args()
    if min(args.cores, args.issue) < 1:
        parser.error("--cores and --issue must both be positive")
    with tempfile.TemporaryDirectory() as directory:
        simulate(args, Path(directory))
