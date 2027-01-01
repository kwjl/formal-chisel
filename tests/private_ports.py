"""Generate checked equations for the complete primary output vector.

Only the proposed proof depends on the operation dispatch here. Lean's
statement uses the independently numbered graph and the existing public
BoomOutputs definition. No matching on the let-bindings of that definition.
"""

import json

from private_certificate import parse


def parameters(tile, sig):
    outputs = sig["outputs"]
    if len(outputs) != 58:
        raise ValueError("expected all 58 BOOM output pins")
    published = (tile / "BoomOutputs.lean").read_text()
    args = json.loads(published.split("-- Joint inputs and current state ", 1)[1].splitlines()[0])
    order = json.loads(published.split("-- Ordered results ", 1)[1].splitlines()[0])
    if order != [n for n, _ in outputs] or len(args) != 120:
        raise ValueError("different symbolic tile ABI")

    def locate(kind, n, w):
        return sig[kind].index([n, w]) + (len(sig["inputs"]) if kind == "state" else 0)

    params = [(locate(*arg), arg[2]) for arg in args]
    if len(dict(params)) != len(params):
        raise ValueError("aliased symbolic input")
    return params


def binding(tile, side, name, raw):
    sig, rows, ids = parse(raw, True)
    base = len(sig["inputs"]) + len(sig["state"])
    outputs = sig["outputs"]
    ids = ids[:len(outputs)]
    params = parameters(tile, sig)
    arguments = " ".join(f"(BitVec.ofNat {w} (f {i}))" for i, w in params)
    types = " × ".join(f"BitVec {w}" for n, w in outputs)
    result = ", ".join(f"x{i}" for i in range(len(outputs)))
    values = ", ".join(f"x{i}.toNat" for i in range(len(outputs)))
    code = [f"""import {name}
import CIRCTPorts
import BoomOutputs

namespace {name}
open CIRCTSSA.Private CIRCTSSA.Private.Ports
set_option maxHeartbeats 12000000
set_option maxRecDepth 80000

def words (out : {types}) :=
  let ({result}) := out
  [{values}]

noncomputable def symbolic (f : Nat → Nat) :=
  words (BoomOutputs.{side} {arguments})

theorem certified : tile.Certified := Design.certify checked

theorem outputs (f : Nat → Nat) : observed tile f = symbolic f := by"""]
    prove = "(by decide +kernel)"
    gates(code, params, enumerate(rows[:max(ids)+1-base], base), bit_mux=False)
    # The typed local terms are only a witness for definitional equality.
    # The checked statement contains the original symbolic function itself.
    code.append("  have p58 := Ports.last tile f")
    for j, i in reversed(list(enumerate(ids))):
        code.append(f"  have p{j} := Ports.first h{i} {prove} {j} {prove} rfl p{j+1}")
    code += ["  exact p0", "", f"end {name}", ""]
    return "\n".join(code)


def paired(tile):
    """Match only the 120 slots consumed by BoomOutputs. Other values stay free."""
    code = ["""import PrivateHWPorts
import PrivateFIRRTLPorts

namespace PrivatePair
open CIRCTSSA.Private.Ports
set_option maxHeartbeats 12000000
set_option maxRecDepth 80000"""]
    for side in ("hw", "firrtl"):
        with (tile / (side + ".ssa")).open("rb") as stream:
            sig = json.loads(stream.readline())
        params = parameters(tile, sig)
        code.append(f"def {side} (shared other : Nat → Nat) (i : Nat) : Nat :=")
        for j, (slot, _) in enumerate(params):
            code.append(f"  if i == {slot} then shared {j} else")
        code.append("  other i")
    arguments = " ".join(f"(BitVec.ofNat {w} (shared {j}))" for j, (_, w) in enumerate(params))
    code.append(f"""
theorem agree (shared left right : Nat → Nat) :
    observed PrivateHW.tile (hw shared left) =
    observed PrivateFIRRTL.tile (firrtl shared right) := by
  rw [PrivateHW.outputs, PrivateFIRRTL.outputs]
  exact congrArg PrivateHW.words (BoomOutputs.equal {arguments})

end PrivatePair
""")
    return "\n".join(code)


def observation_inputs(tile, sig):
    """Reconstruct the argument map used by the symbolic feedback loop.

    The final proof checks the map directly against observeHW and observeRef.
    No equations are inferred from the names of generated let-bindings.
    """
    import re

    params = parameters(tile, sig)
    source = (tile / "BoomFullTrace.lean").read_text()
    marker = "  checked (BoomOutputs.equal "
    if source.count(marker) != 1:
        raise ValueError("missing or repeated observation map")
    rhs = source.split(marker)[1].splitlines()[0]
    terms = re.findall(r"\((?:u \d+ \d+|BitVec.extractLsb' \d+ \d+ q(?:\.[12])+)\)", rhs)
    if " ".join(terms) + ")" != rhs or len(terms) != len(params):
        raise ValueError("unexpected observation projection")
    return terms


def bridge(tile):
    with (tile / "hw.ssa").open("rb") as stream:
        sig = json.loads(stream.readline())
    terms = observation_inputs(tile, sig)
    fields = ", ".join(f"x{i}" for i in range(len(sig["outputs"])))
    packed = ", ".join(f"BitVec.ofNat {w} (xs[{i}]!)" for i, (_, w) in enumerate(sig["outputs"]))
    inputs = "\n".join(f"  if i == {i} then {x}.toNat else" for i, x in enumerate(terms))
    body = [f"""import PrivatePair
import BoomSoC

namespace PrivateBridge
open BoomOutputs (BankState Observation Valuation)
open BoomFullTrace BoomSoC CIRCTSSA.Private.Ports
set_option maxHeartbeats 16000000
set_option maxRecDepth 80000

def pack (xs : List Nat) : Observation := ({packed})

theorem restore (o : Observation) : pack (PrivateHW.words o) = o := by
  rcases o with ⟨{fields}⟩
  simp [pack, PrivateHW.words]

def arguments (q : BankState) (u : Valuation) (i : Nat) :=
{inputs}
  0

theorem word {{w : Nat}} (x : BitVec w) : BitVec.ofNat w x.toNat = x := by simp
"""]
    for side, short, module in (("hw", "HW", "PrivateHW"), ("firrtl", "Ref", "PrivateFIRRTL")):
        with (tile / (side + ".ssa")).open("rb") as stream:
            params = parameters(tile, json.loads(stream.readline()))
        body.append(f"""
noncomputable def graph{short} (other : Nat → Nat) : Observe :=
  fun q u => pack (observed {module}.tile (PrivatePair.{side} (arguments q u) other))

theorem attached{short} (other : Nat → Nat) : graph{short} other = observe{short} := by
  funext q u
  unfold graph{short}
  rw [{module}.outputs]
  unfold {module}.symbolic""")
        for i, ((slot, w), x) in enumerate(zip(params, terms, strict=True)):
            body.append(f"  have p{i} : BitVec.ofNat {w} (PrivatePair.{side} (arguments q u) other {slot}) = {x} := word {x}")
        facts = ", ".join(f"p{i}" for i in range(len(params)))
        body.append(f"  simp only [{facts}]\n  exact restore (observe{short} q u)\n")
    body.append("""
-- The private observations and shared controller execute normalized graphs.
-- Register and SRAM successors still execute the banked symbolic equations.
noncomputable def left (other : Nat → Nat) :=
  step (graphHW other) updateHW supplyHW advanceHW feedHW

noncomputable def right (other : Nat → Nat) :=
  step (graphRef other) updateRef supplyRef advanceRef feedRef

theorem trace64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    sourceTrace (left l) (BoomFabric.raw.graph BoomFabric.source) a x (i :: xs) =
    sourceTrace (right r) (BoomFabric.rawRef.graph BoomFabric.reference) b y (i :: xs) := by
  unfold left right
  rw [attachedHW, attachedRef]
  exact sourceIndependent64 a b i hi x y xs

-- Select the sliced graph or the independently exported replay program. The
-- proof for each selection depends on the concrete per-row certificates.
open CIRCTSSA.Private

def execute (d : Design) (slice : Bool) (f : Nat → Nat) :=
  let eval := if slice then CIRCTSSA.run d.project else RTLReplay.step d.program
  (eval (regs d f) (Ports.pins d f)).1.toList

theorem execute_eq (d : Design) (ok : d.Certified) (slice : Bool) :
    execute d slice = observed d := by
  funext f
  cases slice
  · simp only [execute, observed, Bool.false_eq_true, if_false, ok.2.2.1]
  · have hs : (regs d f).size = d.regs := by simp [regs, start, Design.base]
    have hu : (Ports.pins d f).size = d.inputs.size := by simp [Ports.pins, start, Design.base]
    have h := Design.edge ok.1 (s := regs d f) (t := regs d f)
      ⟨hs, hs, fun _ _ => rfl⟩ hu
    simp only [execute, observed, if_true, h.1]

noncomputable def loweredHW (slice : Bool) (other : Nat → Nat) :=
  step (fun q u => pack (execute PrivateHW.tile slice
    (PrivatePair.hw (arguments q u) other))) updateHW supplyHW advanceHW feedHW

noncomputable def loweredRef (slice : Bool) (other : Nat → Nat) :=
  step (fun q u => pack (execute PrivateFIRRTL.tile slice
    (PrivatePair.firrtl (arguments q u) other))) updateRef supplyRef advanceRef feedRef

-- The shared controller now runs its replay program too.
theorem lowered64 (p q : Bool) (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    BoomSoC.trace (loweredHW p l) BoomFabric.hw a x (i :: xs) =
    BoomSoC.trace (loweredRef q r) BoomFabric.firrtl b y (i :: xs) := by
  unfold loweredHW loweredRef
  rw [execute_eq _ PrivateHW.certified, execute_eq _ PrivateFIRRTL.certified]
  change BoomSoC.trace (left l) _ _ _ _ = BoomSoC.trace (right r) _ _ _ _
  unfold left right
  rw [attachedHW, attachedRef]
  exact independent64 a b i hi x y xs

end PrivateBridge
""")
    return "\n".join(body)


def gates(code, params, ops, *, bit_mux, global_terms=False):
    """Emit reusable wire lemmas for banks or local bindings for the output tuple."""
    prove = "(of_decide_eq_true rfl)" if global_terms else "(by decide +kernel)"
    boolean = set()

    def ref(j):
        return f"(x{j} f)" if global_terms else f"x{j}"

    def word(j):
        return f"(BitVec.ofBool {ref(j)})" if j in boolean else ref(j)

    def flag(j):
        return ref(j) if j in boolean else f"(BitVec.getLsbD {ref(j)} 0)"

    def emit(i, expr, proof):
        if global_terms:
            var = "f" if " f)" in expr or "(f " in expr else "_f"
            code.append(f"noncomputable def x{i} ({var} : Nat → Nat) := {expr}")
            code.append(f"theorem h{i} (f : Nat → Nat) : Holds tile f {i} {word(i)} := {proof}")
        else:
            code.append(f"  let x{i} := {expr}")
            gap = "\n    " if proof.startswith("gate ") else " "
            code.append(f"  have h{i} : Holds tile f {i} {word(i)} :={gap}{proof}")

    for i, w in params:
        emit(i, f"BitVec.ofNat {w} (f {i})", f"initial tile f {i} {w} {prove} rfl")

    def read(j, scalar=False):
        h = f"(h{j} f)" if global_terms else f"h{j}"
        term = f"(Ports.read (i := {i}) {h} {prove} {prove} {prove})"
        return f"(bit {ref(j)} {term})" if scalar and j not in boolean else term

    for i, (k, w, a, b, c) in ops:
        if w == 1 and (k in (0, 1, 2, 3, 12, 14, 15, 16) or (k == 11 and bit_mux)):
            boolean.add(i)
        if k == 0:
            expr = str(bool(a)).lower() if w == 1 else f"BitVec.ofNat {w} {a}"
            proof = "rfl"
            tag = "constant"
        elif k in (1, 2, 3) and w == 1:
            tag, op, rule = {1: ("and", "&&", "logicalAnd"), 2: ("or", "||", "logicalOr"),
                             3: ("xor", "^^", "logicalXor")}[k]
            expr = f"{flag(a)} {op} {flag(b)}"
            proof = f"{rule} {flag(a)} {flag(b)} {read(a, True)} {read(b, True)}"
        elif k == 16:
            tag = "ult"
            expr = f"BitVec.ult {word(a)} {word(b)}"
            proof = f"unsignedLt {word(a)} {word(b)} {read(a)} {read(b)}"
        elif k in (1, 2, 3, 4, 5, 7, 8, 10, 14, 15):
            tag, op, rule = {1: ("and", "&&&", "wordAnd"), 2: ("or", "|||", "wordOr"),
                             3: ("xor", "^^^", "wordXor"), 4: ("add", "+", "addWord"),
                             7: ("shl", "<<<", "shiftLeftWord"), 15: ("ne", "!=", "unequal"),
                             5: ("sub", "-", "subtract"), 8: ("shru", ">>>", "shift"),
                             10: ("concat", "++", "Ports.append"), 14: ("eq", "==", "Ports.equal")}[k]
            expr = f"{word(a)} {op} {word(b)}"
            proof = f"{rule} {word(a)} {word(b)} {read(a)} {read(b)}"
        elif k == 11 and bit_mux and w == 1:
            tag = "mux"
            expr = f"bif {flag(a)} then {flag(b)} else {flag(c)}"
            proof = f"selectBit {flag(a)} {flag(b)} {flag(c)} {read(a, True)} {read(b, True)} {read(c, True)}"
        elif k == 11:
            tag = "mux"
            expr = f"bif {flag(a)} then {word(b)} else {word(c)}"
            proof = f"Ports.select {flag(a)} {word(b)} {word(c)} {read(a, True)} {read(b)} {read(c)}"
        elif k == 12:
            tag = "extract"
            expr = f"BitVec.getLsbD {word(a)} {b}" if w == 1 else f"BitVec.extractLsb' {b} {w} {word(a)}"
            proof = f"{'partBit' if w == 1 else 'part'} {word(a)} {read(a)}"
        elif k == 13 and b == 1 and w in (24, 25):
            tag = "replicate"
            expr = f"BitVec.replicate {w} (BitVec.ofBool {flag(a)})"
            proof = f"repeat{w} {flag(a)} {read(a, True)}"
        elif k == 21:
            tag = "arrayGet"
            expr = (f"bif {word(b)} == BitVec.ofNat 1 1 then BitVec.extractLsb' {w} {w} {word(a)} "
                    f"else BitVec.extractLsb' 0 {w} {word(a)}")
            proof = (f"{'Ports.rows' if global_terms else 'rows'} (w := {w}) {word(a)} {word(b)} {read(a)} {read(b)} {prove} "
                     f"(Ports.width tile {a} {2*w} {prove} rfl)")
        else:
            raise ValueError(f"unexpected operation in private output cone {k}")
        emit(i, expr, f"gate (o := ⟨.{tag}, {w}, {a}, {b}, {c}⟩) {prove} {prove} rfl ({proof})")
