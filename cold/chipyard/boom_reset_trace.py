"""Reset convergence certificates for the two deterministic BoomTile exports.

Each lemma unfolds the original native next-state function, with every
other input unconstrained. The paired miter transfers the result to the
FIRRTL implementation. The wiring layer instantiates both proofs with
the same physical connections and the actual top-level reset pin.
"""


def _clear(name, pins, value="0"):
    # The BTB includes several wide reads with a common reset mux.
    budget = " (maxSteps := 500000)" if sum(w >= 15000 for _, _, w in pins) >= 2 else ""
    index = pins.index(("inputs", "reset", 1))
    params = "".join(f" (x{i} : BitVec {w})" for i, (_, _, w) in enumerate(pins))
    call = "".join(f" x{i}" for i in range(len(pins)))
    return f"""
theorem {name}.cleared{params} (h : x{index} = 1) :
    {name}.hw{call} = {value} := by
  subst x{index}
  simp{budget} [{name}.hw]
"""


def _header(name):
    return (f"import {name}\nset_option maxRecDepth 120000\n"
            "set_option maxHeartbeats 32000000\nset_option exponentiation.threshold 2000000\n")


def quiet(outputs):
    return "(" + ", ".join("0" for _ in outputs) + ")"


def initial(layout):
    if [bank for bank, _ in layout if "fcStart" in bank] != [["fcStart"]]:
        raise ValueError("reset recovery pulse must have its own one-bit state bank")
    return ["1" if fields == ["fcStart"] else "0" for fields, _ in layout]


def check_outputs(out, lean, layout, support, outputs):
    code = _header("BoomOutputs") + _clear("BoomOutputs", support, quiet(outputs))
    for j, ((_, pins), value) in enumerate(zip(layout, initial(layout), strict=True)):
        code += _clear(f"BoomOutputs.Bank{j}", pins, value)
    lean(out, "ClearBoomOutputs.lean", code, module=True)


def check_bank(bank):
    name, fields, pins, _ = bank
    return "Clear" + name, fields, pins, _header(name) + _clear(name, pins)


def wire(j, name, args, header_vars, pin):
    params = " ".join(f"({k} : {t})" for k, t in header_vars)
    return f"""theorem clearWire{j} {params} (h : u 1 {pin} = 1) :
    (wire{j} q u z d).hw = 0 :=
  {name}.cleared{args} h
"""


def layer(i, label, terms, result, params, call, pin, outputs, layout):
    from boom_upstream import _tree

    if i == 4:
        proof = _tree([f"clearWire{j} q u z d h" for j in range(len(terms))], "pairEq ({}) ({})")
        image = _tree(["0"] * len(terms), "({}, {})")
    else:
        proofs = [f"{name}.cleared{args} h" for name, args in terms]
        proof = proofs[-1]
        for p in reversed(proofs[:-1]):
            proof = f"pairEq ({p}) ({proof})"
        image = (quiet(outputs) if i == 0 else
                 "(" + ", ".join(initial(layout) if i == 1 else ["0"] * len(terms)) + ")")
    return f"""def {label}Image : {result} := {image}
theorem {label}Clear {params} (h : u 1 {pin} = 1) :
    {label}HW {call} = {label}Image :=
  {proof}
"""
