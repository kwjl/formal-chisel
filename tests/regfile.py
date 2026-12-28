#!/usr/bin/env python3
"""Prove the emitted PartiallyPortedRF grant matrix against request ranks."""

import argparse
import re
import subprocess
from pathlib import Path


def theorem(n, ports, body):
    # Follow the control fan-in of the one-hot selector writes and both
    # handshake interfaces. Addresses and registered response data are outside
    # this combinational property.
    valid = [f"v{i}" for i in range(n)]
    env = {f"io.arb_read_reqs[{i}].valid": v for i, v in enumerate(valid)}
    env.update({"0.U(1.W)": "false", "1.U(1.W)": "true"})
    nodes, grants, outputs, aliases = {}, {}, {}, {}
    lines = [f"theorem readGrants{n} ({' '.join(valid)} : Bool) :"]

    def boolean(name):
        name = aliases.get(name, name)
        if name in env:
            return env[name]
        op, x, y = nodes[name]
        symbol = {"and": "&&", "or": "||", "eq": "=="}[op]
        return f"({boolean(x)} {symbol} {boolean(y)})"

    def count(name):
        # The emitted PopCount tree uses widening adds and explicit low-bit slices.
        if m := re.fullmatch(r"(\d+)\.U\((\d+)\.W\)", name):
            value, width = map(int, m.groups())
            return f"{value}#{width}", width
        if name in env:
            return f"(BitVec.ofBool {env[name]})", 1
        op, *args = nodes[name]
        x, wx = count(args[0])
        if op == "bits" and args[2] == "0" and int(args[1]) < wx:
            w = int(args[1]) + 1
            return f"(BitVec.truncate {w} {x})", w
        if op == "add":
            y, wy = count(args[1])
            w = max(wx, wy) + 1
            return f"(BitVec.zeroExtend {w} {x} + BitVec.zeroExtend {w} {y})", w
        raise ValueError(f"unexpected population count node {name}")

    def ready(name):
        op, x, y = nodes[name]
        if op != "lt":
            raise ValueError(f"unexpected ready comparison {op}")
        left, wx = count(x)
        right, wy = count(y)
        w = max(wx, wy)
        return f"(BitVec.zeroExtend {w} {left}).ult (BitVec.zeroExtend {w} {right})"

    # A wire with a false default and one conditional true assignment
    # carries the guard of that assignment. Keep the decoded guard shared
    # between the selector write and all subsequent uses of the wire.
    start = body.index(f"val data_sels = Wire(Vec({n}, U{ports}))") + 1
    end = body.index(f"val rrd_data_sels = Reg(Vec({n}, U{ports}), clock)")
    for line in body[:start] + body[end:]:
        if re.match(r"^(?:data_sels|(?:rf\.)?io\.arb_read_reqs).* := ", line):
            raise ValueError(f"read grant driven outside arbitration block {line}")
    stack = []
    wires = set()
    for line in body[start:end]:
        if m := re.fullmatch(r"when \((\w+)\) \{", line):
            stack.append(m[1])
        elif line == "}":
            stack.pop()
        elif m := re.fullmatch(r"val (\w+) = (\w+)\((.*)\)", line):
            name, op, args = m.groups()
            if name in nodes:
                raise ValueError(f"duplicate node {name}")
            nodes[name] = (op, *args.split(", "))
        elif m := re.fullmatch(r"(\w+) := ([01])\.U\(1\.W\)", line):
            name, bit = m.groups()
            if nodes[name] != ("Wire", "U1"):
                raise ValueError(f"unexpected wire type {name}")
            if not stack and bit == "0" and name not in wires and name not in aliases:
                wires.add(name)
            elif len(stack) == 1 and bit == "1" and name in wires:
                wires.remove(name)
                aliases[name] = stack[0]
            else:
                raise ValueError(f"unexpected grant wire assignment {line}")
        elif m := re.fullmatch(r"data_sels\[(\d+)\] := (\w+)", line):
            i, src = int(m[1]), m[2]
            if src == "DontCare" and not stack and not grants:
                continue
            op, one, shift = nodes[src]
            literal = re.fullmatch(r"(\d+)\.U\((\d+)\.W\)", shift)
            if len(stack) != 1 or op != "dshl" or one != "1.U(1.W)" or not literal:
                raise ValueError(f"unexpected selector {line}")
            j, width = map(int, literal.groups())
            if j >= 1 << width or (i, j) in grants:
                raise ValueError(f"invalid or duplicate selector {line}")
            guard = stack[0]
            grant = f"grant{i}_{j}"
            lines.append(f"    let {grant} := {boolean(guard)}")
            grants[i, j] = env[guard] = grant
        elif m := re.fullmatch(r"((?:rf\.)?io\.arb_read_reqs\[\d+\]\.\w+) := (\w+)", line):
            dst, src = m.groups()
            if stack or dst in outputs:
                raise ValueError(f"unexpected handshake assignment {line}")
            outputs[dst] = src
        else:
            raise ValueError(f"unexpected arbitration logic {line}")
    if wires or stack or len(grants) != n * ports:
        raise ValueError("incomplete arbitration logic")

    # Reference policy: compact the valid requests in increasing input order.
    # The rank width represents every possible prefix count without overflow.
    width = n.bit_length()
    checks = []
    lines.append(f"    let rank0 := 0#{width}")
    for i in range(n):
        rhs = ready(outputs[f"io.arb_read_reqs[{i}].ready"])
        checks.append(f"({rhs}) = (rank{i}.ult {ports}#{width})")
        for j in range(ports):
            checks.append(f"{grants[i, j]} = (v{i} && (rank{i} == {j}#{width}))")
        lines.append(f"    let rank{i + 1} := rank{i} + (if v{i} then 1 else 0)")
    for j in range(ports):
        occupied = boolean(outputs[f"rf.io.arb_read_reqs[{j}].valid"])
        checks.append(f"{occupied} = (BitVec.ult {j}#{width} rank{n})")
    return "\n".join(lines) + "\n    " + " ∧\n    ".join(checks) + " := by bv_decide\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default=".tools/lean/bin/lean")
    args = parser.parse_args()
    data = subprocess.check_output(["build/meta/test-regfile", ".tools/upstream", "--grants"], text=True)
    shapes = {"PartiallyPortedRF": (3, 3), "PartiallyPortedRF_Variant2": (10, 6)}
    bodies = {}
    key = None
    for line in data.splitlines():
        if key and line.startswith("\t"):
            bodies[key].append(line[1:])
        elif line in shapes and line not in bodies:
            key = line
            bodies[key] = []
        else:
            raise ValueError(f"unexpected register file export {line}")
    proofs = ["import Std.Tactic.BVDecide\n\nset_option autoImplicit false\nset_option maxHeartbeats 2000000\n"]
    proofs.extend(theorem(*shape, bodies[name]) for name, shape in shapes.items())
    path = Path("build/meta/ReadGrants.lean")
    path.write_text("\n".join(proofs))
    subprocess.run([args.lean, "-DwarningAsError=true", path], check=True)
    print("Lean verified register file read priority, readiness and physical grants for 3→3 and 10→6 ports")


if __name__ == "__main__":
    main()
