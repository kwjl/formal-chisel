"""Project BOOM's private coherent channel buffers and client crossbar."""

import re

from fabric_proof import FORMAL, bits, cone, equation, next_state, one
from wiring_proof import require

SUFFIX = "a32d128s{}k4z4c"
XBAR = "TLXbar_MasterXbar_BoomTile_i2_o1_" + SUFFIX.format(4)


def module(sv, name):
    body = sv.split("module " + name + "(")
    require(len(body) == 2, name)
    return body[1].split("endmodule", 1)[0].split(");", 1)


def ports(header, direction):
    return {
        pin: 1 if not msb else int(msb) + 1
        for msb, pin in re.findall(
            r"\b" + direction + r"\s+(?:\[(\d+):0\]\s+)?(\w+)", header
        )
    }


def instance(sv, name, scope, inst):
    header, _ = module(sv, name)
    record = one(r"^  " + name + " " + inst + r" \((.*?)^  \);", scope)
    pins = re.findall(r"\.(\w+)\s*\(\s*([\w']+)\s*\)", record)
    nets = dict(pins)
    require(
        len(nets) == len(pins) == record.count(".")
        and set(nets) == set(ports(header, "input") | ports(header, "output")),
        inst,
    )
    require(nets.pop("clock") == "clock" and nets.pop("reset") == "reset", inst)
    return nets


def control(block):
    regs = bits("enq_ptr_value deq_ptr_value maybe_full")
    gates, seq = block.split("always", 1)
    seq = re.sub(r"always @\(posedge clock\)", "", "always" + seq)
    pin = lambda k: one(r"\." + k + r"\s*\((.*?)\)", block)
    require(
        pin("R0_clk") == pin("W0_clk") == "clock" and pin("R0_en") == "1'h1",
        "ram clock",
    )
    body = gates[gates.index("wire ") :] + next_state(seq.split("ram_2x")[0], regs)
    fields = {
        "enq": equation(block, "io_enq_ready"),
        "deq": equation(block, "io_deq_valid"),
        "ra": pin("R0_addr"),
        "wa": pin("W0_addr"),
        "we": pin("W0_en"),
    }
    body += "\n".join(f"assign {k} = {v};" for k, v in fields.items())
    return (
        " ".join(body.split()),
        regs | bits("reset io_enq_valid io_deq_ready"),
        {"n_" + k: 1 for k in regs} | dict.fromkeys(fields, 1),
    )


def payload(sv, name, label):
    header, body = module(sv, name)
    width = int(one(r"^  ram_2x(\d+) ram_ext", body))
    ram_header, ram = module(sv, "ram_2x" + str(width))
    require(
        ports(ram_header, "input")
        == bits("R0_addr R0_en R0_clk W0_addr W0_en W0_clk") | {"W0_data": width}
        and ports(ram_header, "output") == {"R0_data": width},
        "RAM pins",
    )
    require(
        " ".join(ram.split())
        == f"var logic [{width - 1}:0] Memory[0:1]; always @(posedge W0_clk) begin "
        f"if (W0_en) Memory[W0_addr] <= W0_data; end assign R0_data = R0_en ? Memory[R0_addr] : {width}'bx;",
        "RAM transition",
    )
    write = one(r"\.W0_data\s*\(([^)]+)\)", body)
    read = one(r"\.R0_data\s*\((\w+)\)", body)
    enq = {
        k: v for k, v in ports(header, "input").items() if k.startswith("io_enq_bits_")
    }
    deq = {
        k: v for k, v in ports(header, "output").items() if k.startswith("io_deq_bits_")
    }
    require(
        sum(deq.values()) == width
        and len(re.findall(r"\bassign\b", body)) == 2 + len(deq) - int(read in deq),
        "payload drivers",
    )
    logic = f"wire [{width - 1}:0] {read} = {write};\n"
    actual = [k if k == read else equation(body, k) for k in deq]
    wanted = [k.replace("_deq_", "_enq_") for k in deq]
    require(set(wanted) - set(enq) <= {"io_enq_bits_corrupt"}, "queue field")
    logic += "assign result = {" + ", ".join(actual) + "};"
    code = "set_option linter.unusedVariables false in\n" + cone(
        label, enq, {"result": width}, logic
    )
    args = [f"i{i}" for i in range(len(enq))]
    expr = " ++ ".join(args[list(enq).index(k)] if k in enq else "0#1" for k in wanted)
    params = " ".join(f"({a} : BitVec {w})" for a, w in zip(args, enq.values()))
    code += f"theorem {label}_roundtrip {params} : {label} {' '.join(args)} = {expr} := by\n  unfold {label}\n  bv_decide\n"
    return code, control(body[body.index("var logic") :])


def buffers(sv):
    _, top = module(sv, "BoomTile")
    xb = instance(sv, XBAR, top, "tlMasterXbar")
    dc = instance(sv, "BoomNonBlockingDCache", top, "dcache")
    logic, drivers = [], []
    actual, expected = [], []
    nets = {}

    def join(a, b):
        actual.append(nets.setdefault(a, len(nets)))
        expected.append(nets.setdefault(b, len(nets)))

    for w, inst in [(4, "buffer"), (3, "buffer_1")]:
        name = "TLBuffer_" + SUFFIX.format(w)
        _, body = module(sv, name)
        pins = instance(sv, name, top, inst)
        require("assign " not in body and body.count("Queue2_") == 5, "TLBuffer")
        for p, value in pins.items():
            _, side, key = p.split("_", 2)
            if w == 4:
                other = (
                    "auto_buffer_out_" + key
                    if side == "out"
                    else xb["auto_anon_out_" + key]
                )
            else:
                other = (
                    xb["auto_anon_in_0_" + key]
                    if side == "out"
                    else dc["auto_out_" + key]
                )
            join(value, other)
            drivers.append(value)
        wrapped = []
        for ch in "abcde":
            q = (
                "Queue2_TLBundle"
                + ch.upper()
                + "_"
                + SUFFIX.format(4 if ch == "e" else w)
            )
            outward = ch in "ace"
            node = ("nodeOut_" if outward else "nodeIn_") + ch + "_q"
            for p, net in instance(sv, q, body, node).items():
                _, flow, key = p.split("_", 2)
                side = "in" if (flow == "enq") == outward else "out"
                want = f"auto_{side}_{ch}_{key}"
                wrapped.append(want)
                join(net, want)
            if w == 3 and ch == "e":
                continue
            text, projection = payload(sv, q, "queue" + str(w) + ch.upper())
            if not logic:
                ctrl = projection
                body0, ins, outs = ctrl
                logic.append(cone("fifoHW", ins, outs, body0))
            require(projection == ctrl, "queue controls differ")
            logic.append(text)
        require(sorted(wrapped) == sorted(pins), "TLBuffer coverage")
    require(len(set(drivers)) == len(drivers), "aliased channel nets")
    logic.append(
        f"def links : List Nat := {actual}\ntheorem buffer_routes : links = {expected} := rfl\n"
    )
    return "\n".join(logic)


def certificate(out):
    # The coherent modules precede the DCache, while the structural links
    # are in the final BoomTile module. Avoid scanning CPU arithmetic cones.
    raw = (out / "BoomTile.sv").read_text()
    sv = (
        raw[: raw.index("module BoomWritebackUnit(")]
        + raw[raw.index("module BoomNonBlockingDCache(") :]
    )
    sv = re.sub(r"//[^\n]*", "", sv)
    return (FORMAL / "Buffers.lean.in").read_text().replace("@logic@", buffers(sv))


def crossbar(out):
    raw = (out / "BoomTile.sv").read_text()
    header, body = module(
        re.sub(r"//[^\n]*", "", raw[: raw.index("module IntXbar")]), XBAR
    )
    ins, outs = ports(header, "input"), ports(header, "output")
    ins.pop("clock")
    regs = {"beatsLeft": 8, "readys_mask": 2, "state_0": 1, "state_1": 1}
    # There are two diagnostic-only processes followed by all four writers.
    gates = re.sub(r"`ifndef SYNTHESIS.*?`endif", "", body, flags=re.DOTALL)
    blocks = re.findall(
        r"^  always @\(posedge clock\) (begin\n.*?^  end)",
        gates,
        re.DOTALL | re.MULTILINE,
    )
    require(
        len(blocks) == 5 and "<=" not in blocks[0] and "assert(" in blocks[0],
        "A arbiter",
    )
    for block in blocks:
        gates = gates.replace("always @(posedge clock) " + block, "")
    gates = re.sub(
        r"^  var logic\s+(?:\[\d+:0\]\s+)?\w+;", "", gates, flags=re.MULTILINE
    )
    require(
        "always" not in gates and gates.count("assign ") == len(outs),
        "crossbar drivers",
    )
    logic = gates + next_state("\n".join(blocks[1:]), regs)
    args = regs | ins
    outputs = {"n_" + k: v for k, v in regs.items()} | outs
    code = cone("xbarHW", args, outputs, logic)
    # The expected equations are expressed independently in Lean. All
    # actual output fields come from one import, including A burst state.
    keys = {k: f"i{i}" for i, k in enumerate(args)} | {
        k: f"y{i}" for i, k in enumerate(outputs)
    }
    bus, dc, ic = "auto_anon_out_", "auto_anon_in_0_", "auto_anon_in_1_"

    def sig(key):
        return keys[key]

    def pin(prefix):
        return lambda k: sig(prefix + k)

    b, d, f = pin(bus), pin(dc), pin(ic)
    params = " ".join(f"({sig(k)} : BitVec {w})" for k, w in args.items())
    bindings = ", ".join(map(sig, outputs))
    actuals = " ".join(map(sig, args))
    code += f"""
def locked (left : BitVec 8) (d i : BitVec 1) := left ≠ 0 → d ≠ i

theorem route {params} (lock : locked i0 i2 i3) :
    let ({bindings}) := xbarHW {actuals}
    locked y0 y2 y3 ∧
    ({sig("reset")} = 1 → y0 = 0 ∧ y1 = 3) ∧
    ({b("a_valid")} = 1 ∧ {b("a_ready")} = 1 ↔
      ({d("a_valid")} = 1 ∧ {d("a_ready")} = 1) ∨ ({f("a_valid")} = 1 ∧ {f("a_ready")} = 1)) ∧
    ({d("a_valid")} = 1 ∧ {d("a_ready")} = 1 → ¬ ({f("a_valid")} = 1 ∧ {f("a_ready")} = 1)) ∧
"""
    rules = []
    for k in outs:
        ch = k.split("_")[-1]
        if k.startswith(bus + "a_bits_"):
            key = k[len(bus) :]
            for client in (d, f):
                expected = client(key)
                if key.endswith("_source"):
                    expected = ("0#1" if client is d else "4#3") + " ++ " + expected
                rules.append(
                    f"({client('a_valid')} = 1 ∧ {client('a_ready')} = 1 → {sig(k)} = {expected})"
                )
        elif k in [bus + "a_valid", dc + "a_ready", ic + "a_ready"]:
            continue
        elif k in [bus + "b_ready", bus + "d_ready"]:
            channel = k[len(bus)]
            source = b(channel + "_bits_source")
            instr = (
                f" else if {source} = 8 then {f('d_ready')}" if channel == "d" else ""
            )
            rules.append(
                f"{sig(k)} = (if {source} < 8 then {d(channel + '_ready')}{instr} else 0)"
            )
        elif k.startswith((dc, ic)):
            key = k[len(dc) :]
            expected = b(key)
            if key.endswith("_source"):
                expected += ".extractLsb' 0 3"
            if ch == "valid":
                cond = "<" if k.startswith(dc) else "="
                expected = (
                    f"(if {b(key[0] + '_bits_source')} {cond} 8 then {expected} else 0)"
                )
            rules.append(f"{sig(k)} = {expected}")
        else:
            key = k[len(bus) :]
            expected = d(key)
            if key.endswith("_source"):
                expected = "0#1 ++ " + expected
            rules.append(f"{sig(k)} = {expected}")
    code += (
        "    "
        + " ∧\n    ".join(rules)
        + " := by\n  unfold locked at lock\n  unfold locked xbarHW\n  bv_decide\n"
    )
    return (
        "import Std\nnamespace NativeSystem.Xbar\nset_option maxRecDepth 4096\n"
        "set_option maxHeartbeats 2000000\nset_option linter.unusedVariables false in\n"
        + code
        + "end NativeSystem.Xbar\n"
    )


def grants(out):
    # Project one arbitrary client of the replicated manager constants.
    sv = (out / "NativeFabric.sv").read_text()
    inputs = {
        "grant": equation(sv, "auto_buffer_out_d_bits_param[h]"),
        "probe": one(
            r"\{N\{([^{}]+)\}\}", equation(sv, "auto_buffer_out_b_bits_param")
        ),
        "size": one(r"\{N\{([^{}]+)\}\}", equation(sv, "auto_buffer_out_b_bits_size")),
    }
    logic = cone(
        "capHW",
        {},
        {"grant": 2, "probe": 2, "size": 4},
        "\n".join(f"assign {pin} = {rhs};" for pin, rhs in inputs.items()),
    )
    return (FORMAL / "Grants.lean.in").read_text().replace("@logic@", logic)
