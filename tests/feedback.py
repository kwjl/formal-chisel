#!/usr/bin/env python3
"""Check the emitted PRNG updates against independent feedback and seed specifications."""

import argparse
import re
import subprocess
from pathlib import Path

# Zero-based reference polynomials for the three Large BOOM specializations.
TAPS = {
    "MaxPeriodFibonacciLFSR": (10, 12, 13, 15),
    "MaxPeriodFibonacciLFSR_Variant2": (4, 5),
    "MaxPeriodFibonacciLFSR_Variant3": (5, 6),
}


def theorem(taps, body):
    n = max(taps) + 1
    state = [f"s{i}" for i in range(n)]
    seed = [f"d{i}" for i in range(n)]
    inputs = {f"state[{i}]": state[i] for i in range(n)}
    inputs.update({f"io.seed.bits[{i}]": seed[i] for i in range(n)})
    controls = {"io.seed.valid": "load", "io.increment": "inc"}
    init = [None] * n
    updates = state.copy()
    guard = None
    declared = False
    if body[0] != f"val _state_WIRE = Wire(Vec({n}, U1))" or body[-1] != "io.out := state":
        raise ValueError("unexpected PRNG state or output")
    for line in body[1:-1]:
        if not declared:
            if m := re.fullmatch(r"_state_WIRE\[(\d+)\] := ([01])\.U\(1.W\)", line):
                init[int(m[1])] = "true" if m[2] == "1" else "false"
            elif line == f"val state = RegInit(Vec({n}, U1), clock, reset, _state_WIRE)" and all(init):
                declared = True
            else:
                raise ValueError(f"unexpected initialization: {line}")
        elif guard is None and (m := re.fullmatch(r"when \((.+)\) \{", line)):
            guard = controls[m[1]]
            env = inputs.copy()
        elif guard is not None and line == "}":
            guard = None
        elif guard is not None and (m := re.fullmatch(r"val (\w+) = xor\((.+), (.+)\)", line)):
            env[m[1]] = f"({env[m[2]]} != {env[m[3]]})"
        elif guard is not None and (m := re.fullmatch(r"state\[(\d+)\] := (.+)", line)):
            # All RHS values read the old state. Later writes win on overlapping guards.
            i = int(m[1])
            updates[i] = f"(if {guard} then {env[m[2]]} else {updates[i]})"
        else:
            raise ValueError(f"unexpected PRNG logic: {line}")
    if not declared or guard is not None:
        raise ValueError("incomplete PRNG")
    lines = [f"theorem feedback{n} ({' '.join(state + seed)} rst load inc : Bool) :"]
    checks = []
    for i in range(n):
        lines.append(f"    let next{i} := if rst then {init[i]} else {updates[i]}")
        feedback = " ^^ ".join(state[j] for j in taps) if i == 0 else state[i - 1]
        expected = f"if rst then {str(i == 0).lower()} else if load then {seed[i]} else if inc then ({feedback}) else {state[i]}"
        checks.append(f"next{i} = ({expected})")
    nonzero = " || ".join(state)
    result = " || ".join(f"next{i}" for i in range(n))
    checks.append(f"((!load && ({nonzero})) = true → ({result}) = true)")
    return "\n".join(lines) + "\n    " + " ∧\n    ".join(checks) + " := by bv_decide\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default=".tools/lean/bin/lean")
    args = parser.parse_args()
    data = subprocess.check_output(["build/meta/test-library", ".tools/upstream", "--feedback"], text=True)
    bodies = {}
    key = None
    for line in data.splitlines():
        if key and line.startswith("\t"):
            bodies[key].append(line[1:])
        elif line in TAPS and line not in bodies:
            key = line
            bodies[key] = []
        else:
            raise ValueError(f"unexpected feedback export: {line}")
    proofs = ["import Std.Tactic.BVDecide\n"]
    proofs.extend(theorem(taps, bodies[name]) for name, taps in TAPS.items())
    path = Path("build/meta/Feedback.lean")
    path.write_text("\n".join(proofs))
    subprocess.run([args.lean, "-DwarningAsError=true", path], check=True)
    print(
        "Lean verified feedback, reset and seed priority, hold and nonzero preservation at 6, 7 and 16 bits"
    )


if __name__ == "__main__":
    main()
