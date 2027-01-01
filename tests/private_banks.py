"""Check exact packed symbolic banks against the original private next-state yields."""

import json
import os
import re
from concurrent.futures import ThreadPoolExecutor

from private_certificate import parse
from private_ports import gates


def cone(rows, base, outputs):
    needed = set(outputs)
    for i in range(max(outputs), base - 1, -1):
        if i not in needed:
            continue
        k, _, a, b, c = rows[i - base]
        if k:
            needed.add(a)
            if k not in (12, 13, 20, 23):
                needed.add(b)
            if k in (11, 22):
                needed.add(c)
    return needed


GROUPS = {"Buffers": (0,), "CSR": (1,), "Registers": (2, 3, 4, 5, 6, 7)}


def repeat_proofs():
    return "".join(
        f"""
theorem repeat{w} {{ws v : Array Nat}} {{a : Nat}} (x : Bool) (h : v[a]! = (BitVec.ofBool x).toNat) :
    CIRCTSSA.denote ws v ⟨.replicate,{w},a,1,0⟩ =
    (BitVec.replicate {w} (BitVec.ofBool x)).toNat := by
  simp only [CIRCTSSA.denote, h]
  cases x <;> rfl
"""
        for w in (24, 25)
    )


def queue(rows, base, slot, result):
    """Find the two-deep queue controls used by the array update."""

    def op(wire, expected):
        if wire < base or rows[wire - base][0] != expected:
            raise ValueError("unexpected queue write operator")
        return rows[wire - base][2:]

    test, active, old = op(result, 11)
    reset, enable, _ = op(test, 2)
    guard, write, zero = op(active, 11)
    en, inv, _ = op(guard, 1)
    rst, one, _ = op(inv, 3)
    src, offset, data = op(write, 22)
    top, addr, _ = op(offset, 5)
    if (
        reset != rst
        or en != enable
        or src != old
        or old != slot
        or op(one, 0)[0] != 1
        or op(top, 0)[0] != 1
        or op(zero, 0)[0] != 0
    ):
        raise ValueError("queue guard, address or target mismatch")
    return reset, enable, addr, data


def section_proof(tile, side, bank, sig, rows, ids):
    section = (tile / "BoomOutputs.lean").read_text().split(f"namespace Bank{bank}\n")[1]
    args = json.loads(section.split("-- Joint inputs and current state ")[1].splitlines()[0])
    fields = json.loads(section.split("-- Ordered results ")[1].splitlines()[0])
    base = len(sig["inputs"]) + len(sig["state"])
    indices = {n: (j, w) for j, (n, w) in enumerate(sig["state"])}
    slots = [indices[n] for n in fields]
    wires = [ids[len(sig["outputs"]) + j] for j, _ in slots]
    queues = {
        j: queue(rows, base, len(sig["inputs"]) + j, i)
        for n, (j, _), i in zip(fields, slots, wires, strict=True)
        if n.endswith(".Memory")
    }
    if len(queues) != (3 if bank == 0 else 0):
        raise ValueError("unexpected queue count")
    needed = cone(rows, base, [v for (j, _), i in zip(slots, wires, strict=True) for v in queues.get(j, [i])])
    params = [(sig[t].index([n, w]) + (len(sig["inputs"]) if t == "state" else 0), w) for t, n, w in args]
    if not {x for x in needed if x < base} <= dict(params).keys():
        raise ValueError("symbolic bank missing an operand")

    def expression(j, w):
        if j in queues:
            r, e, a, x = queues[j]
            return f"(Queue.read tile f {w // 2} {r} {e} {a} {x})"
        return f"(BitVec.ofNat {w} (next[{j}]!))"

    function = "(f : Nat → Nat) " if queues else ""
    args0 = "f " if queues else ""
    actual = " ++ ".join(expression(j, w) for j, w in slots)
    args = " ".join(f"(BitVec.ofNat {w} (f {i}))" for i, w in params)
    code = [
        f"""
{"noncomputable " if queues else ""}def read{bank} {function}(next : Array Nat) := {actual}

theorem bank{bank} (f : Nat → Nat) :
    read{bank} {args0}(Next.edge tile rows (regs tile f) (pins tile f)).2 =
      BoomOutputs.Bank{bank}.{side} {args} := by
  rw [nextState _ _ (by unfold regs; simp [start, Design.base]) (by unfold pins; simp [start, Design.base])]
  unfold read{bank}"""
    ]
    for (j, _), i in zip(slots, wires, strict=True):
        if j in queues:
            hs = " ".join(f"(h{k} f)" for k in queues[j])
            code.append(f"  have e{j} := Queue.capture {hs}" + " (by decide +kernel)" * 4)
            continue
        code.append(f"  have e{j} := saved (h{i} f) (by decide +kernel) {j} (by decide +kernel) rfl")
    code.append("  simp only [" + ", ".join(f"e{j}" for j, _ in slots) + "]")
    code.append("  rfl")
    return needed, code


def proof(tile, name, side, sig, rows, ids, group="Registers"):
    banks = GROUPS[group]
    scope = "RegisterProof" if group == "Registers" else group + "Proof"
    proofs = []
    needed = set()
    for bank in banks:
        inputs, result = section_proof(tile, side, bank, sig, rows, ids)
        needed.update(inputs)
        proofs.extend(result)
    deps = "CIRCTQueue" if group == "Buffers" else "CIRCTBank"
    code = [
        f"""import {name}Next
import {deps}
namespace {name}
open CIRCTSSA.Private CIRCTSSA.Private.Ports
set_option maxHeartbeats 60000000
set_option maxRecDepth 180000

namespace {scope}"""
    ]
    if group == "CSR":
        code.append(repeat_proofs())
    initial = sig["inputs"] + sig["state"]
    base = len(initial)
    gates(
        code,
        [(i, w) for i, (_, w) in enumerate(initial) if i in needed],
        ((i, rows[i - base]) for i in sorted(needed) if i >= base),
        bit_mux=True,
        global_terms=True,
    )
    code.extend([f"end {scope}", f"open {scope}", *proofs])
    return "\n".join(code) + f"\nend {name}\n"


def immediate_inputs(tile, sig):
    """Propose the mapping into the eight immediate banks. The target is the original update function."""
    layout = (tile / "BoomFullTrace.lean").read_text().split("noncomputable def updatePair")[1]
    layout = layout.split("noncomputable def updateHW")[0]
    source = (tile / "BoomOutputs.lean").read_text()
    bindings = {}
    for b in range(8):
        section = source.split(f"namespace Bank{b}\n")[1]
        args = json.loads(section.split("-- Joint inputs and current state ")[1].splitlines()[0])
        chunk = layout.split(f"checked (BoomOutputs.Bank{b}.equal ")[1].split("checked (")[0]
        terms = re.findall(r"\((?:u \d+ \d+|BitVec.extractLsb' \d+ \d+ q(?:\.[12])+)\)", chunk)
        for (t, n, w), value in zip(args, terms, strict=True):
            index = sig[t].index([n, w]) + (len(sig["inputs"]) if t == "state" else 0)
            if bindings.setdefault(index, (value, w)) != (value, w):
                raise ValueError("inconsistent bank mapping")

    return bindings


def attach(tile, name, side, sig):
    bindings = immediate_inputs(tile, sig)

    def lookup(ids):
        if len(ids) == 1:
            j = ids[0]
            return f"(bif i == {j} then {bindings[j][0]}.toNat else extra i)"
        m = len(ids) // 2
        return f"(bif Nat.ble {ids[m]} i then {lookup(ids[m:])} else {lookup(ids[:m])})"

    imports = "".join(f"import {name}{g}\n" for g in GROUPS)
    packed = "read0 f s, " + ", ".join(f"read{i} s" for i in range(1, 8))
    eqs = ", ".join(f"bank{i}" for i in range(8))
    lemmas = ", ".join(f"port{i}" for i in bindings)
    update = "updateHW" if side == "hw" else "updateRef"
    body = [
        imports
        + f"""import PrivateBridge
namespace {name}
open CIRCTSSA.Private CIRCTSSA.Private.Ports BoomFullTrace BoomOutputs
set_option maxRecDepth 120000
set_option maxHeartbeats 30000000
def coordinates (extra : Nat → Nat) (q : Registers) (u : Valuation) (i : Nat) :=
  {lookup(sorted(bindings))}
"""
    ]
    for i, (value, w) in bindings.items():
        body.append(f"""theorem port{i} (extra : Nat → Nat) (q : Registers) (u : Valuation) :
    BitVec.ofNat {w} (coordinates extra q u {i}) = {value} := PrivateBridge.word {value}""")
    body.append(f"""
noncomputable def updated (extra : Nat → Nat) : Update := fun q u =>
  let f := coordinates extra q u
  let s := (Next.edge tile rows (regs tile f) (pins tile f)).2
  ({packed})

theorem attached (extra : Nat → Nat) : updated extra = {update} := by
  funext q u
  simp only [updated, {eqs}]
  simp only [{lemmas}]
  rfl

end {name}
""")
    return "\n".join(body), len(bindings)


def compile_banks(compile_module, out, tile, records):
    """Share each wire lemma across all banks in its group. Check the original update definitions last."""
    names = {"hw": "PrivateHW", "firrtl": "PrivateFIRRTL"}
    data = {side: parse((tile / (side + ".ssa")).read_bytes(), True) for side in records}

    def run(task):
        side, group = task
        name = names[side]
        src = proof(tile, name, side, *data[side], group=group)
        compile_module(out, tile, name + group, src)
        return src.count(" : Holds tile f ")

    def connect(side):
        name = names[side]
        src, bindings = attach(tile, name, side, data[side][0])
        if bindings != 646:
            raise ValueError("wrong immediate BOOM input set")
        compile_module(out, tile, name + "Attach", src)
        return {"theorem": name + ".attached", "arguments": bindings, "wire_proofs": counts[side]}

    # Schedule the two largest proofs first. Avoid re-elaborating their
    # shared wires in each of the six smaller register banks.
    tasks = [(side, group) for group in ("Registers", "CSR", "Buffers") for side in records]
    workers = max(1, min(len(tasks), int(os.getenv("FC_LEAN_JOBS", "4"))))
    counts = {side: {} for side in records}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for (side, group), n in zip(tasks, pool.map(run, tasks), strict=True):
            counts[side][group] = n
        for side, result in zip(records, pool.map(connect, records), strict=True):
            records[side]["immediate"] = result


def outgoing(tile):
    """Pair each decoded output queue with its actual packet selector and physical slot."""
    body = [
        """import CIRCTImmediate
import CIRCTQueueLink
open CIRCTSSA CIRCTSSA.Private CIRCTSSA.Private.Ports BoomFullTrace
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 512
set_option maxRecDepth 120000
"""
    ]
    for side, name, circuit in (("hw", "PrivateHW", "native"), ("firrtl", "PrivateFIRRTL", "reference")):
        sig, rows, ids = parse((tile / (side + ".ssa")).read_bytes(), True)
        base = len(sig["inputs"]) + len(sig["state"])
        body.append(f"namespace {name}\nopen BuffersProof\n")
        body.append("""
def populate (extra : Nat → Nat) (q : RawState) (n : Nat) :=
  if n = 40 then (ramShape2.pack (visible q.2 2)).toNat else
  if n = 44 then (ramShape3.pack (visible q.2 3)).toNat else
  if n = 48 then (ramShape4.pack (visible q.2 4)).toNat else extra n
""")
        # Slot in BoomFullTrace, SSA state index, bit offset in bank 0
        # and number of trailing fields. Lean checks all four choices.
        for k, j, bit, skips in ((2, 11, 364, 8), (3, 15, 11, 4), (4, 19, 0, 0)):
            w = sig["state"][j][1] // 2
            result = ids[len(sig["outputs"]) + j]
            args = queue(rows, base, len(sig["inputs"]) + j, result)
            test, active, _ = rows[result - base][2:]
            guard, put, _ = rows[active - base][2:]
            inv = rows[guard - base][3]
            one = rows[inv - base][3]
            offset = rows[put - base][3]
            path = ", ".join(map(str, (*args, one, test, inv, guard, offset, put, active, result)))
            control = " ".join(map(str, args))
            holds = " ".join(f"(h{n} f)" for n in args)
            extract = "  rw [BitVec.extractLsb'_append_eq_of_le (by decide)]\n" * skips
            body.append(f"""
def path{k} : Queue.Path := ⟨{path}⟩
theorem checkedPath{k} : path{k}.Checked tile {j} {w} :=
  ⟨rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, rfl⟩

theorem selectQueue{k} (f : Nat → Nat) (s : Array Nat) :
    (read0 f s).extractLsb' {bit} {w * 2} = Queue.read tile f {w} {control} := by
  unfold read0
{extract}  exact BitVec.extractLsb'_append_eq_right

theorem outgoing{k} (extra : Nat → Nat) (q : RawState) (i : Stimulus) (old : Nat) :
    let spec := slots.get {k}
    let f := coordinates extra (materialize q.1 (visible q.2)).1 i.1
    Queue.issued tile {j} (rows.read 19 {j}) f =
      Memory.packet spec.1 old (decide (resetPin i.1 = 1))
        (spec.2 (fire (Immediate.{circuit} extra) q i).2) := by
  intro spec f
  have h := Queue.linked checkedPath{k} (by decide) {holds}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) old
  have rst : x28 f = resetPin i.1 := port28 _ _ _
  rw [rst, Queue.reset] at h
  change Queue.issued tile {j} {w} f =
    Memory.packet (Queue.shape {w}) old (decide (resetPin i.1 = 1))
      ((read0 f (Next.edge tile rows (regs tile f) (pins tile f)).2).extractLsb' {bit} {w * 2}).toNat
  rw [selectQueue{k}]
  exact h

theorem physicalQueue{k} (extra : Nat → Nat) (q : RawState) (i : Stimulus) (noise : Payload) :
    let spec := slots.get {k}
    let values := populate extra q
    let f := coordinates values (materialize q.1 (visible q.2)).1 i.1
    (Next.edge tile rows (regs tile f) (pins tile f)).2[{j}]! =
      (spec.1.pack (BoomSRAM.image
        ((physicalStep (Immediate.{circuit} values) q i noise).2.2 {k}))).toNat := by
  intro spec values f
  rw [Queue.saved {j} f (by decide +kernel) (by decide +kernel)]
  rw [show tile.named.width (tile.inputs.size+{j}) = {w * 2} by decide +kernel]
  have start : BitVec.ofNat {w * 2} (f (tile.inputs.size+{j})) =
      spec.1.pack (BoomSRAM.image (q.2 {k})) := PrivateBridge.word _
  rw [start, outgoing{k} values q i]
  exact Memory.physicalPacket (Immediate.{circuit} values) q i noise {k}
""")
        body.append(f"end {name}\n")
    return "\n".join(body)
