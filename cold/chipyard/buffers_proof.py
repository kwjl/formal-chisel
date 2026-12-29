"""Translate the BOOM tile wiring and buffer and crossbar transitions via CIRCT."""

import json

from comb_proof import extract
from fabric_proof import FORMAL, module_proof

SUFFIX = "a32d128s{}k4z4c"


def xbar_contract():
    return json.loads((FORMAL / "modules.json").read_text())["Xbar"]


# Architectural interfaces, independent of module port order. The narrower
# DCache side omits unused fields and the instruction side has no B/C/E.
def fields(ch, w):
    if ch == "e":
        return {"sink": 4}
    result = {"opcode": 3, "param": 3 if ch in "ac" else 2, "size": 4, "source": w}
    if ch == "d":
        result |= {"sink": 4, "denied": 1}
    else:
        result["address"] = 32
        if ch in "ab":
            result["mask"] = 16
    return result | {"data": 128, "corrupt": 1}


def queue_fields(ch, w):
    enq, deq = fields(ch, w), fields(ch, w)
    if w == 3:
        if ch in "ac":
            del enq["corrupt"]
        if ch == "d":
            del deq["denied"], deq["corrupt"]
        if ch == "b":
            del deq["opcode"], deq["mask"], deq["data"], deq["corrupt"]
    return enq, deq


def interface(prefix, bits, incoming, ins, outs):
    receive, send = (ins, outs) if incoming else (outs, ins)
    receive[prefix + "valid"] = 1
    send[prefix + "ready"] = 1
    for k, width in bits.items():
        receive[prefix + "bits_" + k] = width


def contracts(w):
    ins, outs, state = {"reset": 1}, {}, {}
    for ch in "abcde":
        enq, deq = queue_fields(ch, w)
        side = "in" if ch in "ace" else "out"
        other = "out" if side == "in" else "in"
        interface(f"auto_{side}_{ch}_", enq, True, ins, outs)
        interface(f"auto_{other}_{ch}_", deq, False, ins, outs)
        node = ("nodeOut_" if ch in "ace" else "nodeIn_") + ch + "_q."
        state |= {
            node + reg: 1 for reg in ("enq_ptr_value", "deq_ptr_value", "maybe_full")
        }
        state[node + "ram_ext.mem"] = 2 * sum(deq.values())
    return ins, outs, state


def refinement(sv, w):
    # One call covers the wrapper, all five FIFOs, and all RAMs. A module
    # that changes its ports, state topology or widths fails the contract.
    ins, outs, state = contracts(w)
    label = f"buffer{w}"
    text = extract(sv, "TLBuffer_" + SUFFIX.format(w), ins, outs, label, state=state)
    args = ins | state
    results = outs | state
    argv = {k: f"i{i}" for i, k in enumerate(args)}
    # Traverse the same right-nested product with shared projections.
    # A tuple pattern makes Lean compile a separate 60-argument matcher.
    res = {
        k: f"ys{i}.1" if i + 1 < len(results) else f"ys{i}"
        for i, k in enumerate(results)
    }
    params = " ".join(f"({argv[k]} : BitVec {v})" for k, v in args.items())
    call = label + " " + " ".join(argv.values())
    rules = []
    for ch in "abcde":
        enq, deq = queue_fields(ch, w)
        side = "in" if ch in "ace" else "out"
        other = "out" if side == "in" else "in"
        src, dst = f"auto_{side}_{ch}_", f"auto_{other}_{ch}_"
        node = ("nodeOut_" if ch in "ace" else "nodeIn_") + ch + "_q."
        before = [argv[k] for k in state if k.startswith(node)]
        after = [res[k] for k in state if k.startswith(node)]
        # Compare all observed bits against their semantic fields, allowing
        # only the tied-low corrupt bits and the explicitly unused fields.
        payload = " ++ ".join(
            argv[src + "bits_" + k] if k in enq else "0#1" for k in deq
        )
        out = " ++ ".join(res[dst + "bits_" + k] for k in deq)
        q = " ".join(before)
        x = " ".join([argv["reset"], argv[src + "valid"], argv[dst + "ready"]])
        y = ", ".join([*after, res[src + "ready"], res[dst + "valid"], out])
        rules.append(f"({y}) = packed {sum(deq.values())} {q} {x} ({payload})")
    binds = "\n    ".join(f"let ys{i + 1} := ys{i}.2" for i in range(len(results) - 1))
    goals = " ∧\n    ".join(rules)
    return f"""noncomputable {text}
theorem {label}_step {params} :
    let ys0 := {call}
    {binds}
    {goals} := by
  simp only [{label}, packed, ctrl, writeWord, Bool.cond_true,
    show BitVec.ofBool false = 0#1 from rfl, Prod.mk.injEq, eq_self, true_and, and_true]
  -- Match append widths up to definitional equality (e.g. 3 + 4 and 7).
  simp (config := {{index := false}}) (disch := decide) only [readWord,
    bitSlice, joinSlices, Nat.reduceAdd, BitVec.extractLsb'_eq_self, eq_self, true_and, and_true]
  -- Retain concrete counterexamples for a mismatched circuit.
  all_goals bv_decide (config := {{timeout := 60}}) -structures -fixedInt -enums -embeddedConstraintSubst -andFlattening
"""


def boundary(tile, units):
    # The linked tile is the top. Keep its complete body and declare all
    # children as black boxes using their original ANSI port declarations.
    # No instance, net name or expression is parsed to build a proof.
    def start(name):
        key = "\nmodule " + name + "("
        if tile.count(key) != 1:
            raise ValueError(f"expected one {name} in BoomTile.sv")
        return tile.index(key)

    parts = [tile[start("BoomTile") :]]
    for name in units.values():
        begin = start(name)
        parts.append(tile[begin : tile.index(");", begin) + 2] + "\nendmodule\n")
    return "".join(parts)


def routes():
    # Each consumed channel field must equal its producer in the linked
    # tile. A path to any other pin must be rejected by CIRCT or Lean.
    for width, node in ((4, "buffer"), (3, "buffer_1")):
        ins, outs, _ = contracts(width)
        for side in ("in", "out"):
            if width == 4:
                peer = (
                    "tlMasterXbar.auto_anon_out_"
                    if side == "in"
                    else "auto_buffer_out_"
                )
            else:
                peer = (
                    "dcache.auto_out_"
                    if side == "in"
                    else "tlMasterXbar.auto_anon_in_0_"
                )
            prefix = f"auto_{side}_"
            wires = []
            for pin, size in sorted((ins | outs).items()):
                if pin.startswith(prefix):
                    buf = node + "." + pin
                    other = peer + pin[len(prefix) :]
                    src, dst = (other, buf) if pin in ins else (buf, other)
                    wires.append((src, dst, size))
            yield f"buffer{width}_{side}", wires

    # The frontend uses a reduced, read-only A/D port. Verify the exact
    # edges before and after its separate buffer as well.
    fetch, ibuf, xbar = (
        "frontend.auto_icache_master_out_",
        "buffer_2.auto_",
        "tlMasterXbar.auto_anon_in_1_",
    )
    yield (
        "fetch_in",
        [
            (ibuf + "in_a_ready", fetch + "a_ready", 1),
            (fetch + "a_valid", ibuf + "in_a_valid", 1),
            (fetch + "a_bits_address", ibuf + "in_a_bits_address", 32),
            (ibuf + "in_d_valid", fetch + "d_valid", 1),
            (ibuf + "in_d_bits_opcode", fetch + "d_bits_opcode", 3),
            (ibuf + "in_d_bits_size", fetch + "d_bits_size", 4),
            (ibuf + "in_d_bits_data", fetch + "d_bits_data", 128),
        ],
    )
    fetch_side = ibuf + "out_"
    back = fields("d", 1)
    del back["source"]
    request_fields = {
        "a_valid": 1,
        **{"a_bits_" + k: w for k, w in fields("a", 1).items()},
        "d_ready": 1,
    }
    response_fields = {
        "a_ready": 1,
        "d_valid": 1,
        **{"d_bits_" + k: w for k, w in back.items()},
    }
    yield (
        "fetch_out",
        [(fetch_side + k, xbar + k, w) for k, w in request_fields.items()]
        + [(xbar + k, fetch_side + k, w) for k, w in response_fields.items()],
    )

    request = {
        "s1_kill_0": 1,
        "req_valid": 1,
        "req_bits_0_valid": 1,
        "req_bits_0_bits_addr": 40,
        "req_bits_0_bits_uop_mem_size": 2,
        "req_bits_0_bits_uop_mem_signed": 1,
        "req_bits_0_bits_uop_mem_cmd": 5,
        "req_bits_0_bits_uop_ldq_idx": 6,
        "ll_resp_ready": 1,
    }
    reply = {
        "valid": 1,
        "bits_uop_ldq_idx": 6,
        "bits_data": 64,
        "bits_uop_uses_stq": 1,
        "bits_uop_uses_ldq": 1,
    }
    response = {"req_ready": 1}
    for port in ("ll_resp_", "resp_0_"):
        response.update({port + k: size for k, size in reply.items()})
    lsu, cache = "lsu.io_dmem_", "dcache.io_lsu_"
    yield "request", [(lsu + k, cache + k, w) for k, w in request.items()]
    yield "response", [(cache + k, lsu + k, w) for k, w in response.items()]
    yield (
        "result",
        [
            ("lsu.io_core_" + key + field, "core.io_lsu_" + key + field, w)
            for key in ("iresp_0_", "fresp_0_")
            for field, w in (("valid", 1), ("bits_data", 64))
        ],
    )
    yield (
        "timing",
        [
            (pin, node + "." + pin, 1)
            for node in (
                "core",
                "lsu",
                "dcache",
                "tlMasterXbar",
                "buffer",
                "buffer_1",
                "frontend",
                "buffer_2",
            )
            for pin in ("clock", "reset")
        ],
    )


def links(tile):
    # Bind each instance to its expected child type, including children
    # outside the ten data and timing views. Check both sides of the
    # interrupt crossbar and the PTW timing through the same HW graph.
    units = {
        "tlMasterXbar": xbar_contract()["top"],
        "intXbar": "IntXbar_i4_o1",
        "buffer": "TLBuffer_" + SUFFIX.format(4),
        "buffer_1": "TLBuffer_" + SUFFIX.format(3),
        "buffer_2": "TLBuffer_a32d128s1k4z4u",
        "dcache": "BoomNonBlockingDCache",
        "frontend": "BoomFrontend",
        "core": "BoomCore",
        "lsu": "LSU",
        "ptw": "PTW",
        "hellaCacheArb": "HellaCacheArbiter",
    }
    pins = [(f"ptw.{pin}", pin, 1) for pin in ("clock", "reset")]
    for key in ("0_0", "1_0", "1_1", "2_0", "3_0"):
        pins.append(("intXbar.auto_anon_in_" + key, "auto_int_local_in_" + key, 1))
    for i, name in enumerate(("debug", "msip", "mtip", "meip", "seip")):
        pins.append(("core.io_interrupts_" + name, f"intXbar.auto_anon_out_{i}", 1))

    views = []
    for name, wires in routes():
        # Clock and reset are independent inputs, each with multiple consumers.
        inputs = {src: w for src, _, w in wires}
        outputs = {dst: w for _, dst, w in wires}
        views.append((name + "HW", inputs, outputs))
    (first, args, results), *rest = views
    return extract(
        boundary(tile, units),
        "BoomTile",
        args,
        results,
        first,
        slice=True,
        views=rest,
        links=("interruptsAndPTW", units, pins),
    )


def certificate(out):
    tile = (out / "BoomTile.sv").read_text()
    return (FORMAL / "Buffers.lean.in").read_text().replace("@logic@", links(tile))


def graph(out):
    # Feed both complete wrappers and their transitive dependencies
    # unchanged to CIRCT, with the emitted memory modules included.
    sv = (out / "BoomTile.sv").read_text().split("module BoomWritebackUnit(", 1)[0]
    logic = "\n".join(refinement(sv, w) for w in (4, 3))
    return (FORMAL / "BufferGraph.lean.in").read_text().replace("@logic@", logic)


def crossbar(out):
    return module_proof(out, "Xbar", xbar_contract())


def grants(out):
    from native_system import manager_parameters

    bus = json.loads((out / "fabric.json").read_text())
    n = len(bus["tiles"])
    overrides = manager_parameters(bus)
    params = dict(n=n, params=2 * n, sizes=4 * n, **overrides)
    binding = json.loads((FORMAL / "modules.json").read_text())["Grants"]
    binding["parameters"] = {k: k for k in overrides}
    return module_proof(out, "Grants", binding, params=params)
