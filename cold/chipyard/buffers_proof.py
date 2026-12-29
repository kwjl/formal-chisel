"""Bind complete CIRCT transitions for both TLBuffers and the BOOM crossbar."""

import json
import re

from comb_proof import extract
from fabric_proof import FORMAL, module_proof, one
from wiring_proof import require

SUFFIX = "a32d128s{}k4z4c"


def xbar_contract():
    return json.loads((FORMAL / "modules.json").read_text())["Xbar"]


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
    binds = "\n    ".join(
        f"let ys{i + 1} := ys{i}.2" for i in range(len(results) - 1)
    )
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


def links(sv):
    # The outer tile also contains the processor and caches. Check its
    # structural pin identities separately, outside the translated graphs.
    _, top = module(sv, "BoomTile")
    xb = instance(sv, xbar_contract()["top"], top, "tlMasterXbar")
    dc = instance(sv, "BoomNonBlockingDCache", top, "dcache")
    drivers = []
    actual, expected = [], []
    nets = {}

    def join(a, b):
        actual.append(nets.setdefault(a, len(nets)))
        expected.append(nets.setdefault(b, len(nets)))

    for w, inst in [(4, "buffer"), (3, "buffer_1")]:
        name = "TLBuffer_" + SUFFIX.format(w)
        pins = instance(sv, name, top, inst)
        ins, outs, _ = contracts(w)
        require(set(pins) == (set(ins) | set(outs)) - {"reset"}, name)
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

    require(len(set(drivers)) == len(drivers), "aliased channel nets")
    return f"def links : List Nat := {actual}\ntheorem buffer_routes : links = {expected} := rfl\n"


def certificate(out):
    raw = (out / "BoomTile.sv").read_text()
    sv = raw[: raw.index("module BoomWritebackUnit(")]
    tile = re.sub(
        r"//[^\n]*", "", sv + raw[raw.index("module BoomNonBlockingDCache(") :]
    )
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
