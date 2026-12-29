"""Translate a closed, two-state CIRCT HW/comb cone to a Lean BitVec function.

CIRCT elaborates the actual SV operators, widths, casts and priorities. This
small trusted importer accepts one combinational module with integer ports.
Reject unknown operations, implicit state, extra outputs and unbound values.
Names in the generated proof are positional and never taken from user RTL.
"""

import re
import subprocess
from collections import Counter

from sources import circt_verilog

INFIX = {
    "and": "&&&",
    "or": "|||",
    "xor": "^^^",
    "add": "+",
    "sub": "-",
    "mul": "*",
    "shl": "<<<",
    "shru": ">>>",
    "concat": "++",
}

BOOL_INFIX = {"and": "&&", "or": "||", "xor": "^^"}


def _expr(rhs, values, bits):
    """Return an expression and whether it uses Lean Bool internally.

    Keeping one-bit control cones in Bool avoids repeatedly normalizing
    BitVec.ofBool, one-bit arithmetic and propositional mux conditions.
    The public ports and all wider operators still use the HW bit widths.
    """
    rhs = re.sub(r' \{sv\.namehint = "[A-Za-z0-9_.$-]+"\}', "", rhs)
    if m := re.fullmatch(r"hw\.constant (-?\d+) : i(\d+)", rhs):
        v, w = map(int, m.groups())
        return f"BitVec.ofNat {w} {v % (1 << w)}", False
    if rhs in ("hw.constant true", "hw.constant false"):
        return rhs.split()[1], True
    if m := re.fullmatch(r"comb\.extract (\S+) from (\d+) : \(i\d+\) -> i(\d+)", rhs):
        if m[3] == "1":
            return f"BitVec.getLsbD {values[m[1]]} {m[2]}", True
        return f"BitVec.extractLsb' {m[2]} {m[3]} {values[m[1]]}", False
    if m := re.fullmatch(r"comb\.replicate (\S+) : \(i(\d+)\) -> i(\d+)", rhs):
        n, rem = divmod(int(m[3]), int(m[2]))
        if rem:
            raise ValueError("invalid comb.replicate width")
        return f"BitVec.replicate {n} {values[m[1]]}", False
    if m := re.fullmatch(r"comb\.icmp (?:bin )?(\w+) (\S+), (\S+) : i\d+", rhs):
        pred, x, y = m[1], values[m[2]], values[m[3]]
        if pred in ("eq", "ceq", "ne", "cne"):
            op = "==" if pred in ("eq", "ceq") else "!="
            return f"{x} {op} {y}", True
        if re.fullmatch("[su][lg][te]", pred):
            if pred[1] == "g":
                x, y = y, x
            return f"BitVec.{pred.replace('g', 'l')} {x} {y}", True
    if m := re.fullmatch(r"comb\.(\w+) (?:bin )?([%\w, .$-]+) : (i\d+(?:, i\d+)*)", rhs):
        op = m[1]
        wires = m[2].split(", ")
        scalar = m[3] == "i1"
        if scalar and op in BOOL_INFIX:
            return (" " + BOOL_INFIX[op] + " ").join(bits[x] for x in wires), True
        if op == "mux":
            cond, x, y = wires
            branch = bits if scalar else values
            return f"bif {bits[cond]} then {branch[x]} else {branch[y]}", scalar
        args = [values[x] for x in wires]
        if op == "shrs":
            x, y = args
            return f"BitVec.sshiftRight' {x} {y}", False
        if op in INFIX:
            return (" " + INFIX[op] + " ").join(args), False
    raise ValueError(f"unsupported operation in combinational proof: {rhs}")


def extract(sv: str, top: str, inputs: dict[str, int], outputs: dict[str, int], name: str) -> str:
    """Emit a definition with arguments and return tuple in caller-specified order."""
    proc = subprocess.run(
        [circt_verilog(), "--ir-hw", "--format=sv", "--single-unit", "-DSYNTHESIS", f"--top={top}", "-"],
        input=sv,
        text=True,
        capture_output=True,
        check=False,
        timeout=30,
    )
    if proc.returncode:
        raise ValueError(f"CIRCT cannot elaborate {top}: {proc.stderr}")
    lines = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    if len(lines) < 5 or lines[0] != "module {" or lines[-2:] != ["}", "}"]:
        raise ValueError("expected a single combinational module")
    header = re.fullmatch(rf"hw\.module @{re.escape(top)}\((.*)\) \{{", lines[1])
    if not header:
        raise ValueError(f"missing HW module {top}")
    ports = {"in": {}, "out": {}}
    for pin in header[1].split(", "):
        if not (p := re.fullmatch(r"(in|out) %?(\w+) : i(\d+)", pin)) or p[2] in ports[p[1]]:
            raise ValueError(f"unexpected HW port in {top}: {pin}")
        ports[p[1]][p[2]] = int(p[3])
    if ports != {"in": inputs, "out": outputs} or not outputs:
        raise ValueError(f"unexpected proof interface for {top}: {ports}")
    args = " ".join(f"(i{i} : BitVec {w})" for i, w in enumerate(inputs.values()))
    result = " × ".join(f"BitVec {w}" for w in outputs.values())
    body = [f"def {name} {args} : {result} :="]
    values = {f"%{k}": f"i{i}" for i, k in enumerate(inputs)}
    bits = {f"%{k}": f"(BitVec.getLsbD i{i} 0)" for i, (k, w) in enumerate(inputs.items()) if w == 1}
    # Inline single-use nodes. Reducing the number of nested let bindings
    # substantially shortens Lean normalization while preserving shared DAGs.
    uses = Counter(re.findall(r"%[\w.$-]+", "\n".join(lines[2:-2])))
    try:
        for i, line in enumerate(lines[2:-3]):
            lhs, rhs = line.split(" = ", 1)
            if not lhs.startswith("%") or lhs in values:
                raise ValueError(f"invalid combinational binding {lhs}")
            expr, boolean = _expr(rhs, values, bits)
            if uses[lhs] == 2 and len(expr) < 240:
                ref = f"({expr})"
            else:
                body.append(f"  let v{i} := {expr}")
                ref = f"v{i}"
            if boolean:
                bits[lhs] = ref
                values[lhs] = f"(BitVec.ofBool {ref})"
            else:
                values[lhs] = ref
                # Other i1 instructions such as arithmetic wrap modulo 2.
                if rhs.endswith((" : i1", " -> i1")):
                    bits[lhs] = f"(BitVec.getLsbD {ref} 0)"
        output, sig = lines[-3].split(" : ")
        if not output.startswith("hw.output ") or sig != ", ".join(f"i{w}" for w in ports["out"].values()):
            raise ValueError(f"invalid output for {top}")
        ports_out = dict(zip(ports["out"], output.removeprefix("hw.output ").split(", "), strict=True))
        body.append("  (" + ", ".join(values[ports_out[k]] for k in outputs) + ")")
    except KeyError as err:
        raise ValueError(f"unknown HW value in {top}: {err}") from err
    return "\n".join(body) + "\n"
