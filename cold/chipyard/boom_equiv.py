"""Output and state-cone miters for two independently translated BOOM tiles.

The CIRCT importer emits straight-line Lean with immutable let bindings.
Slice only that restricted syntax, retaining transitive data dependencies.
A malformed transition or undeclared input fails instead of becoming a cut.
"""
import json
import re

from state_layout import plan, project


_VAR = re.compile(r"\b[iqv]\d+\b")


class Transition:
    def __init__(self, signature, text, name):
        self.signature = signature
        self.inputs = {}
        for prefix, kind in (("i", "inputs"), ("q", "state")):
            for index, (path, width) in enumerate(signature[kind]):
                self.inputs[f"{prefix}{index}"] = kind, path, width
        header = f"def {name} " + (" " if not self.inputs else "") + "".join(
            f"({v} : BitVec {w}) " for v, (_, _, w) in self.inputs.items())
        results = signature["outputs"] + signature["state"]
        types = " × ".join(f"BitVec {w}" for _, w in results)
        first, *rows, last = text.strip().splitlines()
        if first.replace("(_", "(") != header + ": " + types + " :=":
            raise ValueError("unexpected CIRCT transition header")
        self.nodes = {}
        for line in rows:
            key, sep, term = line.removeprefix("  let ").partition(" := ")
            if not sep or not re.fullmatch(r"v\d+", key) or key in self.nodes:
                raise ValueError("malformed CIRCT let binding")
            self.nodes[key] = term
        # The emitted expression language contains no tuple operations
        # inside a result. Require an exact, flat return ABI.
        if not last.startswith("  (") or not last.endswith(")"):
            raise ValueError("expected a CIRCT result tuple")
        values = last[3:-1].split(", ")
        if len(values) != len(results):
            raise ValueError("unexpected CIRCT result count")
        self.results = dict(zip([k for k, w in results], values, strict=True))
        if len(self.results) != len(results):
            raise ValueError("duplicate CIRCT output or state")

    def cone(self, names):
        """Collect definitions in their original dependency order."""
        roots = [self.results[k] for k in names]
        live = set(_VAR.findall(" ".join(roots)))
        code = []
        for key, value in reversed(self.nodes.items()):
            if key in live:
                live.remove(key)
                code.append((key, value))
                live.update(_VAR.findall(value))
        if not live <= self.inputs.keys():
            raise ValueError("unbound or forward CIRCT definition")
        return list(reversed(code)), roots, {k: self.inputs[k] for k in sorted(live)}


def miter(native, reference, mapping, names, *, state=False, required_state=None, large=False):
    """Compare all selected results, universally quantifying their joint support."""
    native_cone, ref_cone = native.cone(names), reference.cone(names)
    available = dict(native.signature["state"])
    widths = dict(reference.signature["state" if state else "outputs"])
    params = {}

    def parameter(desc):
        kind, path, width = desc
        bits = available[path] if kind == "state" else width
        key = kind, path
        if key not in params:
            params[key] = len(params), bits
        number, size = params[key]
        if size != bits:
            raise ValueError("inconsistent input projection")
        ident = f"x{number}"
        if width != bits:
            return project(mapping["memories"][path], ident)
        return ident

    def definition(cone, hw):
        code, roots, inputs = cone
        symbols = {k: parameter(desc) for k, desc in inputs.items()}

        def translate(expr):
            return _VAR.sub(lambda m: symbols.get(m[0], m[0]), expr)

        body = "".join(f"  let {key} := {translate(value)}\n" for key, value in code)
        terms = []
        for name, expr in zip(names, roots, strict=True):
            term = translate(expr)
            if hw and state and name in mapping["memories"] and name not in mapping.get("commands", {}):
                term = project(mapping["memories"][name], "(" + term + ")")
            terms.append(term)
        # Concatenate a bank once so bv_decide can share the control
        # logic for every entry, instead of rebuilding it for each bit.
        if state and large:
            # Left-associated appends force Lean to normalize a growing
            # width expression for each field. Keep high-to-low order.
            def pack(chunk):
                if len(chunk) == 1:
                    return chunk[0]
                mid = len(chunk) // 2
                return f"({pack(chunk[:mid])} ++ {pack(chunk[mid:])})"

            return body + "  " + pack(terms)
        return body + "  (" + (" ++ " if state else ", ").join(terms) + ")"

    hw, ref = definition(native_cone, True), definition(ref_cone, False)

    def binders(body):
        used = {int(i) for i in re.findall(r"\bx(\d+)\b", body)} if body else set()
        return "".join(f" ({'_' if body and i not in used else ''}x{i} : BitVec {w})"
                       for i, w in params.values())

    call = "".join(f" x{i}" for i, _ in params.values())
    size = sum(widths[name] for name in names)
    ty = f"BitVec {size}" if state else " × ".join(f"BitVec {widths[name]}" for name in names)
    ports = [(k, name, w) for (k, name), (_, w) in params.items()]
    solve = """  dsimp only [hw, firrtl]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst""" if state else """  first
  | rfl
  | simp only [hw, firrtl, Prod.mk.injEq] <;> bv_decide"""
    if large and state:
        solve = solve.replace("bv_decide ", "bv_decide (maxSteps := 200000) (timeout := 60) ")
    elif state and "commands" in mapping:
        solve = solve.replace("  bv_decide ", "  all_goals bv_decide ")
    if hw == ref:
        solve = "  rfl"
    elif state and not params:
        solve = "  decide"
    premise = ""
    if required_state is not None:
        # Keep the constraint explicit in the theorem. In particular, do
        # not replace the corresponding registers by constants in the RTL.
        fields, expected = required_state
        if (not state or not fields or len(set(fields)) != len(fields)
                or any(("state", k) not in params for k in fields)
                or not 0 <= expected < (1 << sum(available[k] for k in fields))):
            raise ValueError("invalid packed state premise")
        args = " ++ ".join(f"x{params['state', k][0]}" for k in fields)
        premise = f" (_initial : {args} = {expected})"
    return f"""
-- Joint inputs and current state {json.dumps(ports)}
-- Ordered results {json.dumps(names)}
noncomputable def hw{binders(hw)} : {ty} :=
{hw}
noncomputable def firrtl{binders(ref)} : {ty} :=
{ref}
theorem equal{binders(None)}{premise} : hw{call} = firrtl{call} := by
{solve}
""", ports


def _successor(native, ref, mapping, support, *, layout=None):
    """Discharge the next-state equations of the entire output support.

    Only split along result boundaries. The joint valuation is indexed
    by (kind, hierarchical name, width) across all generated theorems.
    """
    groups = {}
    widths = dict(ref.signature["state"])
    for kind, path, bits in sorted(support):
        if kind == "inputs":
            continue
        if widths.get(path) != bits:
            raise ValueError(f"unmapped output dependency {path}")
        # Group the ROB valid bits by bank to share the wide enqueue,
        # exception and branch predicates within one bit-vector miter.
        if path.startswith("core.rob.rob_val_"):
            group = path.rsplit("_", 1)[0]
        elif path.startswith("core.rob."):
            group = path
        else:
            group = path.split(".")[0]
        groups.setdefault(group, []).append(path)

    pieces, coords, args, binders, rules = [], {}, [], [], []
    joints, banks, sizes = {}, [], []
    for i, fields in enumerate(groups.values()):
        code, pins = miter(native, ref, mapping, fields, state=True)
        banks.append(pins)
        pieces.append(f"namespace Bank{i}\n{code}end Bank{i}\n")
        for pin in pins:
            joints.setdefault(pin, len(joints))
        call = "".join(f" (x {width} {joints[k, n, width]})" for k, n, width in pins)
        args.append(f" (Bank{i}.METHOD{call})")
        rules.append(f"Bank{i}.equal")
        lo = 0
        for name in reversed(fields):
            w = widths[name]
            coords[name] = f"(BitVec.extractLsb' {lo} {w} p{i})"
            lo += w
        binders.append(f" (p{i} : BitVec {lo})")
        sizes.append(lo)
    inputs = [name for name, bits in native.signature["inputs"]]
    use = "".join(" " + (coords[n] if k == "state" else f"(u {w} {inputs.index(n)})")
                  for k, n, w in support)
    call = "".join(args)
    has_inputs = any(k == "inputs" for k, _, _ in support)
    arg = " (u : Valuation)" if has_inputs else ""
    apply = " u" if has_inputs else ""
    pieces.append(f"""
-- Each valuation index denotes a single wire, shared across all banks.
-- {json.dumps(list(joints))}
abbrev Valuation := (width : Nat) → Nat → BitVec width
noncomputable def observeHW{arg}{"".join(binders)} := hw{use}
noncomputable def observeRef{arg}{"".join(binders)} := firrtl{use}
theorem observe_equal{arg}{"".join(binders)} :
    observeHW{apply}{"".join(f" p{i}" for i in range(len(groups)))} =
    observeRef{apply}{"".join(f" p{i}" for i in range(len(groups)))} := equal{use}
theorem after_one_edge (x : Valuation){arg} :
    observeHW{apply}{call.replace("METHOD", "hw")} =
    observeRef{apply}{call.replace("METHOD", "firrtl")} := by
  rw [{", ".join(rules + ["observe_equal"])}]
""")
    if layout is not None:
        layout.extend(zip(groups.values(), banks, strict=True))
    if banks:
        pieces.append(_feedback(native, banks, sizes, coords, joints, support))
    return "\n".join(pieces)


def _feedback(native, banks, sizes, coords, joints, support):
    """Close the loop on the state actually observed at the tile boundary.

    Keep each other state *read* as a shared command at each edge. This
    proves a conditional trace property and enumerates the open interface
    for a future proof of the upstream state relation.
    """
    external = {pin: index for pin, index in joints.items()
                if pin[0] != "state" or pin[1] not in coords}
    for pin in support:
        if pin[0] == "inputs" and pin not in external:
            external[pin] = len(joints) + len(external)

    def read(pin):
        kind, name, bits = pin
        if kind == "state" and name in coords:
            return coords[name]
        return f"(x {bits} {external[pin]})"

    values = [f"q{'.2' * i}{'.1' if i + 1 < len(banks) else ''}" for i in range(len(banks))]
    bank_calls = []
    for i, pins in enumerate(banks):
        call = "".join(" " + read(pin) for pin in pins)
        bank_calls.append(f"Bank{i}.METHOD{call}")
    pins = "".join(" " + read(pin) for pin in support)
    step = "(METHOD" + pins + ", (" + ",\n    ".join(bank_calls) + "))"
    step = re.sub(r"\bp(\d+)\b", lambda m: values[int(m[1])], step)
    state = " × ".join(f"BitVec {bits}" for bits in sizes)
    observation = " × ".join(f"BitVec {w}" for _, w in native.signature["outputs"])
    interface = [[index, *pin] for pin, index in external.items()]
    # Explicit congruence avoids reducing the whole circuit during proof search.
    equations = [part.replace("METHOD", "equal") for part in bank_calls]
    equation = equations.pop()
    for part in reversed(["equal" + pins, *equations]):
        equation = f"pairEq ({part}) ({equation})"
    equation = re.sub(r"\bp(\d+)\b", lambda m: values[int(m[1])], equation)
    xname = "x" if external else "_x"
    return f"""
-- Shared external pins and remaining state reads per edge {json.dumps(interface)}
-- Bank feedback uses the actual successor on each side. Upstream read
-- agreement at every edge is a premise, including after reset.
abbrev BankState := {state}
abbrev Observation := {observation}
abbrev Step := BankState → Valuation → Observation × BankState
noncomputable def stepHW (q : BankState) ({xname} : Valuation) : Observation × BankState :=
  {step.replace("METHOD", "hw")}
noncomputable def stepRef (q : BankState) ({xname} : Valuation) : Observation × BankState :=
  {step.replace("METHOD", "firrtl")}

theorem pairEq {{α β : Type}} {{a b : α}} {{c d : β}}
    (h : a = b) (k : c = d) : (a, c) = (b, d) := by rw [h, k]
theorem bank_edge (q : BankState) (x : Valuation) : stepHW q x = stepRef q x :=
  {equation}

def run (f : Step) (q : BankState) : List Valuation → List Observation × BankState
  | [] => ([], q)
  | x :: xs =>
    let now := f q x
    let later := run f now.2 xs
    (now.1 :: later.1, later.2)

theorem bank_induction (f g : Step) (h : ∀ q x, f q x = g q x)
    (q : BankState) (xs : List Valuation) : run f q xs = run g q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => rw [run, run, h, ih]

theorem trace_of_shared_reads (q : BankState) (xs : List Valuation) :
    run stepHW q xs = run stepRef q xs :=
  bank_induction stepHW stepRef bank_edge q xs
"""


def prove_outputs(a, hw, b, firrtl, digests, out, lean, *, upstream=False, complete=False,
                  deterministic=False, controllers=None):
    """All outputs before and after one edge with arbitrary paired state."""
    mapping = plan(a, b)
    native, ref = Transition(a, hw, "hw"), Transition(b, firrtl, "firrtl")
    if controllers is not None:
        from boom_sram_controller import connect
        connect(native, ref, mapping, controllers)
    names = [k for k, _ in b["outputs"]]
    if not names:
        raise ValueError("empty output interface")
    body, support = miter(native, ref, mapping, names)
    layout = []
    after = _successor(native, ref, mapping, support, layout=layout)
    code = f"""import Std.Tactic.BVDecide
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
-- Every BoomTile output now and after one edge. No induction premise.
namespace BoomOutputs
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
{body}
{after}
end BoomOutputs
"""
    upstream = upstream or complete or deterministic
    if deterministic:
        import boom_gate
        if boom_gate.enabled(mapping, digests):
            boom_gate.compile_prover(out, lean)
            code = boom_gate.outputs(code)
    lean(out, "BoomOutputs.lean", code, module=True, export=upstream)
    print(f"PASS {len(names)} BOOM outputs now and after one edge, {len(support)} dependencies", flush=True)
    if upstream:
        from boom_upstream import prove
        prove(native, ref, mapping, layout, support, digests, out, lean, complete=complete,
              deterministic=deterministic)
    return out / "BoomOutputs.lean"


def state_witnesses(native, ref):
    """Find a direct refutation of unrestricted next-state equality.

    A native-only register feeds a matched destination whose reference
    update is a literal. Also recover the source's original hold-or-load
    update. The guard is universally quantified for the invariant lemma.
    No assumption on its cone is needed for the counterexample.
    """
    widths = dict(ref.signature["state"])
    available = dict(native.signature["state"])
    dead = set(ref.signature["layout"]["unused"])

    def literal(t, expr):
        expr = t.nodes.get(expr, expr)
        return re.fullmatch(r"BitVec\.ofNat (\d+) (\d+)", expr)

    for dest, bits in widths.items():
        if dest in dead or available.get(dest) != bits:
            continue
        driver = native.results[dest]
        if not driver.startswith("q") or driver not in native.inputs:
            continue
        _, src, n = native.inputs[driver]
        if src in widths or n != bits:
            continue
        value = literal(ref, ref.results[dest])
        if not value or int(value[1]) != bits:
            continue
        update = native.results[src]
        mux = re.fullmatch(r"\(bif (v\d+) then (q\d+) else (v\d+)\)", update)
        if not mux or mux[2] != driver or mux[1] not in native.nodes:
            continue
        load = literal(native, mux[3])
        if load and load.groups() == value.groups() and int(value[2]) < (1 << bits):
            yield src, dest, update, load[0], bits


def prove_initialization(a, hw, b, firrtl, digests, out, lean):
    """The former 12 witnesses must still be real registers on both sides.

    Check the actual updates, including both imported expressions. The
    destinations may start arbitrarily. Neither reset nor a convenient
    valuation of any eliminated rename register is a premise of the proof.
    """
    mapping = plan(a, b)
    native, ref = Transition(a, hw, "hw"), Transition(b, firrtl, "firrtl")
    fields = {f"lsu.dis_uops_{i}_bits_{name}": w
              for i in range(3)
              for name, w in (("debug_tsrc", 3), ("iw_p1_speculative_child", 3),
                              ("iw_p2_speculative_child", 3), ("rxq_idx", 2))}
    for sig in (a, b):
        if not fields.items() <= dict(sig["state"]).items():
            raise ValueError("missing or resized BOOM initialization destination")
    body, pins = miter(native, ref, mapping, list(fields), state=True)
    if pins:
        raise ValueError(f"expected constant BOOM initialization updates, found {pins[0]}")
    code = f"""import Std.Tactic.BVDecide
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
-- Ordered field widths {json.dumps(list(fields.items()))}
namespace BoomRegisterBoundary
{body}
abbrev Word := BitVec {sum(fields.values())}

theorem cleared : hw = (0 : Word) ∧ firrtl = (0 : Word) := by decide

def trace (update q : Word) : Nat → List Word
  | 0 => [q]
  | n + 1 => q :: trace update update n

theorem all_edges (q : Word) (n : Nat) :
    trace hw q n = trace firrtl q n ∧ trace hw q n = q :: List.replicate n 0 := by
  rw [cleared.1, cleared.2]
  refine ⟨rfl, ?_⟩
  induction n generalizing q with
  | zero => rfl
  | succ n ih => rw [trace, ih, List.replicate_succ]
end BoomRegisterBoundary
"""
    lean(out, "BoomRegisterBoundary.lean", code, module=True, export=False)
    print(f"PASS {len(fields)} BOOM initialization updates and arbitrary-length traces", flush=True)
    return out / "BoomRegisterBoundary.lean"


def prove_register_boundary(a, hw, b, firrtl, digests, out, lean):
    """Check both the unrestricted counterexample and a conditional repair."""
    plan(a, b)
    native, ref = Transition(a, hw, "hw"), Transition(b, firrtl, "firrtl")
    cases = list(state_witnesses(native, ref))
    if not cases:
        return []
    code = ['import Init', '-- SHA256 of each ordered SV input ' + json.dumps(digests, sort_keys=True),
            'namespace BoomRegisterBoundary']
    for i, (src, dest, update, value, bits) in enumerate(cases):
        code.append(f"""
-- {json.dumps(src)} drives {json.dumps(dest)}
-- Source next value {update}. Quantify its hold predicate over both values.
namespace Field{i}
abbrev Word := BitVec {bits}
def hw (q : Word) := q
def firrtl : Word := {value}
def next (q : Word) (hold : Bool) : Word := bif hold then q else {value}

theorem unrestricted_fails : ¬ (∀ q : Word, hw q = firrtl) := by
  intro h
  have bad := h (~~~firrtl)
  revert bad
  decide

theorem initial_and_step (hold : Bool) :
    hw firrtl = firrtl ∧ next firrtl hold = firrtl := by
  cases hold <;> decide

theorem conditional_trace (holds : List Bool) :
    hw (holds.foldl next firrtl) = firrtl := by
  induction holds with
  | nil => rfl
  | cons h t ih =>
    rw [List.foldl_cons, (initial_and_step h).2]
    exact ih
end Field{i}
""")
    code.append("end BoomRegisterBoundary\n")
    lean(out, "BoomRegisterCounterexample.lean", "\n".join(code), module=True, export=False)
    print(f"PASS Lean refuted unrestricted field equality for {len(cases)} updates "
          "and checked their conditional invariants", flush=True)
    return cases
