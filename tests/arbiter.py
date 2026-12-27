#!/usr/bin/env python3
"""Prove priority and handshake behavior of the generated Chisel arbiters."""

import argparse
import re
import subprocess
from pathlib import Path


def theorem(n, body):
    valid = [f"v{i}" for i in range(n)]
    env = {f"io.in[{i}].valid": v for i, v in enumerate(valid)}
    env.update({"io.out.ready": "r", "0.U(1.W)": "false", "1.U(1.W)": "true"})
    outputs = {}
    guard = None
    for line in body:
        if guard is None and (m := re.fullmatch(r"when \((.+)\) \{", line)):
            guard = env[m[1]]
        elif guard is not None and line == "}":
            guard = None
        elif guard is None and (m := re.fullmatch(r"val (\w+) = (and|or|eq)\((.+), (.+)\)", line)):
            name, op, x, y = m.groups()
            if name in env:
                raise ValueError(f"duplicate wire {name}")
            symbol = {"and": "&&", "or": "||", "eq": "=="}[op]
            env[name] = f"({env[x]} {symbol} {env[y]})"
        elif " := " in line:
            dst, src = line.split(" := ")
            if dst == "io.chosen" and (m := re.fullmatch(r"(\d+)\.U\((\d+)\.W\)", src)):
                value = int(m[1])
                if value >= n or value.bit_length() > int(m[2]) or int(m[2]) == 0:
                    raise ValueError(f"invalid chosen literal {src}")
            elif dst == "io.out.bits" and (m := re.fullmatch(r"io\.in\[(\d+)\]\.bits", src)):
                # A whole-payload assignment preserves the source port index.
                value = int(m[1])
                if value >= n:
                    raise ValueError(f"missing payload {src}")
            elif dst == "io.out.valid" or dst in {f"io.in[{i}].ready" for i in range(n)}:
                value = env[src]
            else:
                raise ValueError(f"unsupported assignment {line}")
            # Chisel's last enabled connect wins. Conditional writes need defaults.
            outputs[dst] = str(value) if guard is None else f"(if {guard} then {value} else {outputs[dst]})"
        else:
            raise ValueError(f"unsupported statement {line}")
    if guard is not None:
        raise ValueError("unterminated guard")

    # The independent specification requires exactly the lowest valid input to
    # transfer. When idle, Chisel defaults both selection and data to the last.
    width = (n - 1).bit_length()
    lines = [
        f"theorem arbiter{n} ({' '.join(valid)} r : Bool) :",
        f"    let chosen : BitVec {width} := {outputs['io.chosen']}",
        f"    let dataPort : BitVec {width} := {outputs['io.out.bits']}",
        f"    let outValid := {outputs['io.out.valid']}",
    ]
    checks = [
        "chosen = dataPort",
        f"outValid = ({' || '.join(valid)})",
        f"(outValid = false → chosen = {n - 1})",
    ]
    for i, v in enumerate(valid):
        lower = " || ".join(valid[:i]) or "false"
        ready = outputs[f"io.in[{i}].ready"]
        checks.extend(
            [
                f"(({v} && !({lower})) = true → chosen = {i})",
                f"{ready} = (r && !({lower}))",
                f"({v} && {ready}) = (r && outValid && (chosen == {i}))",
            ]
        )
    return "\n".join(lines) + "\n    " + " ∧\n    ".join(checks) + " := by bv_decide\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default=".tools/lean/bin/lean")
    args = parser.parse_args()
    data = subprocess.check_output(["build/meta/test-library", ".tools/upstream", "--arbiters"], text=True)
    bodies = {}
    key = None
    for line in data.splitlines():
        if key is not None and line.startswith("\t"):
            bodies[key].append(line[1:])
        elif re.fullmatch(r"Arbiter\d+_\w+", line) and line not in bodies:
            key = line
            bodies[key] = []
        else:
            raise ValueError(f"unexpected arbiter dump line {line}")
    sizes = {}
    for key, body in bodies.items():
        n = int(key[7:].split("_")[0])
        if sizes.setdefault(n, body) != body:
            raise ValueError(f"payload-dependent arbitration in {key}")
    if len(bodies) != 25 or set(sizes) != {1, 2, 3, 4, 5, 6, 8, 9}:
        raise ValueError("incomplete coverage of Large BOOM and widened MSHR configurations")
    proofs = ["import Std.Tactic.BVDecide\n\nset_option maxHeartbeats 2000000\n"]
    proofs.extend(theorem(n, body) for n, body in sorted(sizes.items()))
    path = Path("build/meta/Arbiter.lean")
    path.write_text("\n".join(proofs))
    subprocess.run([args.lean, "-DwarningAsError=true", path], check=True)
    print(f"Lean verified {len(bodies)} fixed-priority arbiters at {len(sizes)} input counts")


if __name__ == "__main__":
    main()
