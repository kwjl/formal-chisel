"""Lower the emitted BOOM probe and writeback controllers and B/C routing.

Translate every posedge writer to a next-register output. Use the actual
packed state table and data-buffer ordering from the emitted modules.
"""

import re

from fabric_proof import FORMAL, cone, equation, next_state, one


def module(sv, name):
    key = "\nmodule " + name + "("
    if sv.count(key) != 1:
        raise ValueError("missing or duplicate private cache module " + name)
    start = sv.index(key) + len(key)
    header, body = sv[start : sv.index("\nendmodule", start)].split(");", 1)
    io = {"input": {}, "output": {}}
    for pin in header.split(","):
        match = re.fullmatch(r"\s*(input|output)\s*(?:\[(\d+):0\])?\s+(\w+)\s*", pin)
        if not match:
            raise ValueError(f"unexpected {name} port {pin}")
        io[match[1]][match[3]] = 1 + int(match[2] or 0)
    return io["input"], io["output"], re.sub(r"//[^\n]*", "", body)


def mux(body, hi, width, key, index):
    # Expand packed array reads to equivalent scalar muxes for HW/comb.
    table = one(
        r"(\s*(?:automatic logic|wire)\s+\["
        + str(hi)
        + r":0\]\["
        + str(width - 1)
        + r":0\]\s+"
        + key
        + r"\s*=\s*\{[^;]*\};)",
        body,
    )
    pieces = []
    depth = 0
    start = 0
    entries = table.split("=", 1)[1].strip()[1:-2] + ","
    for i, ch in enumerate(entries):
        if ch == "," and depth == 0:
            pieces.append(entries[start:i].strip())
            start = i + 1
        depth += (ch in "({[") - (ch in ")}]")
    if len(pieces) != hi + 1 or any(
        not re.fullmatch(r"\{.*\}", x, re.DOTALL) for x in pieces
    ):
        raise ValueError("unsupported BOOM packed read")
    for j in range(hi.bit_length()):
        pieces = [
            f"((({index}) >> {j}) & 1'b1 ? {a} : {b})"
            for a, b in zip(pieces[::2], pieces[1::2])
        ]
    expr = pieces[0]
    if body.count(key + "[" + index + "]") != 1:
        raise ValueError("changed BOOM packed array selector")
    return body.replace(table, "\n").replace(key + "[" + index + "]", expr)


def struct(name, fields):
    return f"\nstructure {name} where\n" + "".join(
        f"  {k} : BitVec {w}\n" for k, w in fields.items()
    )


def emit(stem, regs, inputs, outputs, body):
    allout = {"n_" + k: w for k, w in regs.items()} | outputs
    # Specialize the extractor's tuple to state and output records. The
    # HW/comb grammar emits comma-free scalar expressions. Stop if that
    # contract changes. Avoid reducing O(n²) nested Prod.snd projections
    # in each proof, and slice away SSA nodes outside each result's cone.
    source = cone(stem.lower() + "HW", regs | inputs, allout, body)
    _, *bindings, result = source.splitlines()
    fields = result.removeprefix("  (").removesuffix(")").split(", ")
    if (
        len(fields) != len(allout)
        or not result.startswith("  (")
        or not result.endswith(")")
    ):
        raise ValueError("unexpected private HW output tuple")
    args = ["s." + k for k in regs] + ["i." + k for k in inputs]
    logic = (
        struct(stem + "State", regs)
        + struct(stem + "Inputs", inputs)
        + struct(stem + "Outputs", outputs)
    )
    for name, values, kind in (
        ("Step", fields[: len(regs)], "State"),
        ("Out", fields[len(regs) :], "Outputs"),
    ):
        used = set(re.findall(r"\bv\d+\b", " ".join(values)))
        live = []
        for b in reversed(bindings):
            m = re.fullmatch(r"  let (v\d+) := (.+)", b)
            if not m:
                raise ValueError("unexpected private HW expression")
            if m[1] in used:
                live.append(b)
                used.update(re.findall(r"\bv\d+\b", m[2]))
        expr = "\n".join(reversed(live)) + "\n  ⟨" + ", ".join(values) + "⟩\n"
        expr = re.sub(r"\bi(\d+)\b", lambda m: args[int(m[1])], expr)
        pin = "i" if "i." in expr else "_i"
        # The large MSHR cones are unfolded in the proof, never evaluated
        # as Lean programs. Keep their definitions transparent to the kernel
        # and avoid compiling a second executable version during each build.
        decl = "noncomputable def" if stem == "M" else "def"
        logic += (
            f"\n{decl} {stem.lower() + name} (s : {stem}State) ({pin} : {stem}Inputs) : {stem}{kind} :=\n"
            + expr
        )
    return logic


def controller(sv, name, stem):
    inputs, outputs, body = module(sv, name)
    del inputs["clock"]
    decl = r"^  var logic\s+(?:\[(\d+):0\]\s+)?(\w+);"
    regs = {k: int(w or 0) + 1 for w, k in re.findall(decl, body, re.MULTILINE)}
    body = re.sub(decl, "", body, flags=re.MULTILINE)
    if stem == "P":
        body = mux(body, 15, 4, "_GEN_2", "state")
    else:
        body = mux(body, 3, 128, "_GEN_0", "data_req_cnt[1:0]")
        fire = one(r"^  (wire +_GEN = [^;]+;)", body)
        body = body.replace(fire, "") + "\n" + fire + "\n"
    block = r"^  always @\(posedge clock\) (begin\n.*?^  end)\s*$"
    clocks = re.findall(block, body, re.DOTALL | re.MULTILINE)
    if len(clocks) != len(regs):
        raise ValueError("unsupported number of BOOM register writers")
    body = re.sub(block, "", body, flags=re.DOTALL | re.MULTILINE)
    if any(k in body for k in ("always", "<=", "initial", "posedge", "negedge")):
        raise ValueError("unsupported BOOM controller writer")
    body += next_state("\n".join(clocks), regs)
    return emit(stem, regs, inputs, outputs, body)


def certificate(out):
    sv = (out / "BoomTile.sv").read_text()
    definitions = controller(sv, "BoomProbeUnit", "P") + controller(
        sv, "BoomWritebackUnit", "W"
    )
    definitions += routing(sv)
    return (FORMAL / "Probe.lean.in").read_text().replace("@logic@", definitions)


def modules(out):
    """Check independent proof branches against one shared RTL module."""
    code, footer = certificate(out).rsplit("end NativeSystem.Probe", 1)
    header, *parts = re.split(r"^-- module (\w+)\n", code, flags=re.MULTILINE)
    if parts[::2] != ["ProbeBase", "Probe", "ProbeUnit", "Writeback"]:
        raise ValueError("unexpected BOOM proof modules")
    end = "end NativeSystem.Probe" + footer
    branch = header.replace("import Std", "import ProbeBase")
    return {
        name + ".lean": (header if name == "ProbeBase" else branch) + body + end
        for name, body in zip(parts[::2], parts[1::2], strict=True)
    }


def instance(body, name):
    pins = one(r"^  " + name + r" \((.*?)^  \);", body)
    result = {}
    for expr in re.split(r",\s*(?=\.)", pins.strip()):
        m = re.fullmatch(r"\.(\w+)\s*\((.*)\)", expr.strip(), re.DOTALL)
        if not m or m[1] in result:
            raise ValueError("unsupported BOOM instance pin")
        result[m[1]] = m[2]
    return result


def routing(sv):
    """Project actual B acceptance, WB arbitration and locking C mux."""
    ins, outs, body = module(sv, "BoomNonBlockingDCache")
    inputs = {
        k: v
        for k, v in ins.items()
        if k.startswith(("auto_out_b_", "auto_out_c_")) or k == "reset"
    }
    inputs["lrsc_count"] = 7
    outputs = {
        k: v for k, v in outs.items() if k.startswith(("auto_out_c_", "auto_out_b_"))
    }
    regs = {"beatsLeft": 8, "state_0": 1, "state_1": 1}
    logic = []
    for k, w in regs.items():
        decl = one(r"^  var logic\s+(?:\[(\d+):0\]\s+)?" + k + r";", body)
        if int(decl or 0) + 1 != w:
            raise ValueError("wrong C register width")
    clocks = re.findall(
        r"^  always @\(posedge clock\) (begin\n.*?^  end)",
        body,
        re.MULTILINE | re.DOTALL,
    )
    chosen = [
        x for x in clocks if any(re.search(r"\b" + k + r"\s*<=", x) for k in regs)
    ]
    if len(chosen) != 3 or any(
        len(re.findall(r"\b" + k + r"\s*<=", body)) != 2 for k in regs
    ):
        raise ValueError("unexpected C register writer")
    for k in (
        "_nodeOut_b_ready_T",
        "idle",
        "winner_1",
        "_nodeOut_c_valid_T",
        "muxState_0",
        "muxState_1",
        "nodeOut_c_valid",
        "_io_lsu_perf_release_T",
        "nodeOut_c_bits_size",
        "nodeOut_c_bits_opcode",
    ):
        if k == "nodeOut_c_valid":
            logic.append("wire " + k + " = " + equation(body, k) + ";")
        else:
            logic.append(
                one(r"^  (wire\s+(?:\[\d+:0\]\s+)?" + k + r"\s*=\s*[^;]+;)", body)
            )
    logic.append(next_state("\n".join(chosen), regs))
    for k in outputs:
        logic.append(f"assign {k} = {equation(body, k)};")

    arb = instance(body, "Arbiter2_WritebackReq wbArb")
    ai, ao, ab = module(sv, "Arbiter2_WritebackReq")
    if set(arb) != ai.keys() | ao.keys() or any(
        not re.fullmatch(r"\w+", x) for x in arb.values()
    ):
        raise ValueError("unexpected WB arbiter pin")
    if len(set(arb.values())) != len(arb):
        raise ValueError("aliased WB arbiter pins")
    for k, w in ai.items():
        if k.startswith("io_in_1_"):
            if arb[k] != "_mshrs_io_wb_req_" + k[8:]:
                raise ValueError("miswired MSHR")
            inputs[arb[k]] = w
    for k, w in ao.items():
        logic.append(f"wire [{w - 1}:0] {arb[k]};")
    logic.append(re.sub(r"\b\w+\b", lambda m: arb.get(m[0], m[0]), ab))
    links = ["pi.reset = i.reset", "wi.reset = i.reset"]
    for mod, inst, prefix, selected, drivers in (
        (
            "BoomProbeUnit",
            "prober",
            "p",
            ("io_req_", "io_rep_", "io_wb_req_", "io_wb_rdy", "io_meta_write_bits_idx"),
            {
                "io_way_en": "s2_tag_match_way_0",
                "io_block_state_state": "prober_io_block_state_state",
                "io_meta_write_ready": "_metaWriteArb_io_in_1_ready",
                "io_meta_read_ready": "_metaReadArb_io_in_1_ready",
                "io_mshr_rdy": "_mshrs_io_probe_rdy",
            },
        ),
        (
            "BoomWritebackUnit",
            "wb",
            "w",
            ("io_req_", "io_release_", "io_idx_"),
            {
                "io_meta_read_ready": "wb_io_data_req_ready",
                "io_data_req_ready": "wb_io_data_req_ready",
                "io_data_resp": "wb_io_data_resp",
            },
        ),
    ):
        pins = instance(body, mod + " " + inst)
        ii, oo, _ = module(sv, mod)
        if set(pins) != ii.keys() | oo.keys():
            raise ValueError("unbound BOOM pin")
        for k, v in (
            drivers
            | {"clock": "clock", "reset": "reset"}
            | {k: "_" + inst + "_" + k for k in oo}
        ).items():
            if pins[k] != v:
                raise ValueError(f"miswired {inst}.{k}")
        for k, w in oo.items():
            if k.startswith(selected):
                inputs[pins[k]] = w
                links.append(f"i.{pins[k]} = {prefix}.{k}")
        for k, w in ii.items():
            if k.startswith(selected):
                name = prefix + "_" + k[3:]
                outputs[name] = w
                links.append(f"{prefix}i.{k} = o.{name}")
                logic.append(f"assign {name} = {pins[k]};")

    # Resolve Moore outputs before feeding handshake pins back. Lean
    # checks the schedule by definitional equality on every connection.
    def patch(name, extra=()):
        updates = []
        for edge in [*links, *extra]:
            pin, value = edge.split(" = ")
            record, field = pin.split(".")
            if record == name:
                updates.append(f"    {field} := {value}")
        return "{ " + name + " with\n" + ",\n".join(updates) + " }"

    close = f"""
structure Drives where
  pi : PInputs
  wi : WInputs
  ci : CInputs

def resolve (ps : PState) (ws : WState) (cs : CState) (d : Drives) : Drives :=
  let pi := d.pi
  let wi := d.wi
  let i := d.ci
  let p := pOut ps pi
  let w := wOut ws wi
  let i := {patch("i")}
  let o := cOut cs i
  let pi := {patch("pi")}
  let wi := {patch("wi", ["wi.io_meta_read_ready = wi.io_data_req_ready"])}
  ⟨pi,wi,i⟩

theorem resolved (ps : PState) (ws : WState) (cs : CState) (d : Drives) :
    let y := resolve ps ws cs d
    connected (pOut ps y.pi) y.pi (wOut ws y.wi) y.wi y.ci (cOut cs y.ci) := by
  exact ⟨{",".join(["rfl"] * len(links))}⟩
"""
    wiring = """
def connected (p : POutputs) (pi : PInputs) (w : WOutputs) (wi : WInputs)
    (i : CInputs) (o : COutputs) :=
  """
    return (
        emit("C", regs, inputs, outputs, "\n".join(logic))
        + wiring
        + " ∧\n  ".join(links)
        + "\n"
        + close
    )
