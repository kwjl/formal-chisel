"""Cones for the nonblocking manager's direct-mapped probe directory.

Read ports are projected at the *actual* idx net. Write ports are projected
at an arbitrary watched row. The enclosing process and declarations are
checked by fabric_proof. We quantify over every possible pre-grant state, so
reset and all state before that grant can be omitted.
"""

import json
import re


def translate(sv, n):
    from fabric_proof import bits, cone, one, replace, wire

    h = max(1, (n - 1).bit_length())
    sv = re.sub(r"//[^\n]*", "", sv)
    constants = f"localparam integer N = {n}, H = {h};\n"

    # Derive the relation between the winning A mask and encoded source.
    select = one(r"^  (function automatic \[H-1:0\] select_hart\(.*?^  endfunction)", sv)
    winners = "\n".join(wire(sv, k) for k in ("cw", "aw", "src", "is_c", "take"))
    outputs = {"win": n, "release_win": n, "hart": h, **bits("accept_a")}
    arb = cone(
        "winnersHW",
        {"a_pool": n, "c_pool": n, "reset": 1, "favor_a": 1},
        outputs,
        constants
        + select
        + "\n"
        + winners
        + """
assign win = aw;
assign release_win = cw;
assign hart = src;
assign accept_a = take && !is_c;
""",
    )

    # Share the actual array index expression between the row read, the
    # lookup proof and the arbitrary-row next-state function.
    idx = wire(sv, "idx")
    index = cone("indexHW", {"addr": 32}, {"row": 6}, idx + "\nassign row = idx;")
    row = {"known_q": 1, "directory_q": 20, "owner_q": h, "allocated": n}
    lookup_body = "\n".join(wire(sv, k) for k in ("hit", "targets"))
    lookup = cone(
        "lookupHW",
        {"addr": 32, **row},
        {"mask": n},
        constants
        + idx
        + "\n"
        + replace(lookup_body, [(f"{k}[idx]", k + "_q") for k in ("known", "directory", "owner")])
        + "\nassign mask = targets;",
    )

    # One nonblocking writer per register. Every RHS reads the old row.
    block = one(r"^      (if \([^\n]+\) begin\n        known\[.*?^      end)$", sv)
    written = set()

    def project(match):
        reg, slot, rhs = match.groups()
        name = reg + "_q" if slot else reg
        if name in written or name not in row:
            raise ValueError("unsupported directory write")
        written.add(name)
        guard = f"if (row == ({slot})) " if slot else ""
        return f"{guard}n_{name} = {rhs};"

    update = re.sub(r"\b(\w+)(?:\[(\w+)\])?\s*<=\s*([^;]+);", project, block)
    if "<=" in update or written != row.keys():
        raise ValueError("incomplete directory projection")
    defaults = "\n".join(f"n_{k} = {k};" for k in row)
    inputs = {"row": 6, "addr": 32, "aw": n, "src": h, **bits("new_request grant invalid"), **row}
    write = cone(
        "updateHW",
        inputs,
        {"n_" + k: w for k, w in row.items()},
        constants + idx + "\nalways_comb begin\n" + defaults + "\n" + update + "\nend",
    )
    return arb + index + lookup + write


def certificate(out):
    from fabric_proof import FORMAL

    n = len(json.loads((out / "fabric.json").read_text())["tiles"])
    if not n:
        raise ValueError("empty manager")
    sv = (out / "NativeFabric.sv").read_text()
    return (
        (FORMAL / "Directory.lean.in")
        .read_text()
        .replace("@cones@", translate(sv, n))
        .replace("@n@", str(n))
        .replace("@h@", str(max(1, (n - 1).bit_length())))
    )
