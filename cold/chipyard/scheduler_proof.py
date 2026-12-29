"""Extract the ingress arbiter, credit and AXI bridge scheduling logic."""

import json
import re

from fabric_proof import FORMAL, bits, cone, equation, next_state, one, wire


def priority(sv):
    reset = one(
        r"^      (favor_a <= [^;]+;\s+a_priority <= [^;]+;\s+c_priority <= [^;]+;)$", sv
    )
    update = one(r"^        (favor_a <= [^;]+;\s+if [^;]+;\s+else [^;]+;)$", sv)
    return reset, update


def ingress(sv, n):
    regs = {"a_priority": n, "c_priority": n, "favor_a": 1}
    inputs = {**regs, "a_eligible": n, "c_eligible": n, "reset": 1}
    outputs = {"n_" + k: w for k, w in regs.items()} | {
        "a": n,
        "c": n,
        **bits("accepted from_c"),
    }
    reset, update = priority(sv)
    body = f"localparam integer N = {n};\n"
    body += "\n".join(
        wire(sv, k)
        for k in ("a_pref", "c_pref", "a_pool", "c_pool", "cw", "aw", "is_c", "take")
    )
    body += "\n" + next_state(
        f"if (reset) begin {reset} end else if (take) begin {update} end", regs
    )
    body += f"""
assign a = {equation(sv, "auto_buffer_out_a_ready")};
assign c = {equation(sv, "auto_buffer_out_c_ready")};
assign accepted = take;
assign from_c = is_c;
"""
    return cone("arbHW", inputs, outputs, body)


def certificate(out):
    bus = json.loads((out / "fabric.json").read_text())
    n = len(bus["tiles"])
    sv = re.sub(r"//[^\n]*", "", (out / "NativeFabric.sv").read_text())
    return (
        (FORMAL / "Ingress.lean.in")
        .read_text()
        .replace("@logic@", ingress(sv, n))
        .replace("@n@", str(n))
        .replace("@width@", str(n + 2))
    )
