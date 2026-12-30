"""Prove observations of the two full tile imports following synchronous reset.

The cone selector only *forgets* facts. It may replace an operand by a
universally quantified value of the same type, independent on each side.
It never substitutes a guessed constant, assumes an internal equality or
deletes a guard. A poor choice can make Lean reject a correct comparison.
"""

from functools import lru_cache
import json
import re

from boom_equiv import Transition, _VAR
from state_layout import plan, project


_TOKENS = re.compile(r"[()]| (?:then|else|&&|\|\||\^\^|==|!=) ")


def _parts(text):
    """Split only shallow Boolean operators in the translator's syntax."""
    parts = []
    depth = start = 0
    for token in _TOKENS.finditer(text):
        if token[0] == "(":
            depth += 1
        elif token[0] == ")":
            depth -= 1
        elif depth == 0:
            parts.extend((text[start:token.start()], token[0].strip()))
            start = token.end()
    return [*parts, text[start:]]


def _support(text, known):
    """Predict irrelevant operands of selects and short-circuit operations.

    Return a possible constant and the identifiers to keep expanding.
    These hints are only used for choosing independent universal inputs.
    The original Lean expression remains in the theorem even if the
    predicted result is constant.
    """
    while text.startswith("(") and text.endswith(")") and len(_parts(text)) == 1:
        text = text[1:-1]
    if text in ("true", "false"):
        return int(text == "true"), set()
    if _VAR.fullmatch(text):
        return known[text], {text}
    if m := re.fullmatch(r"BitVec.ofNat \d+ (\d{1,32})", text):
        return int(m[1]), set()
    if text.startswith("bif "):
        parts = _parts(text[4:])
        if len(parts) == 5 and parts[1::2] == ["then", "else"]:
            b, test = _support(parts[0], known)
            if b is not None:
                value, arm = _support(parts[2] if b else parts[4], known)
                return value, test | arm
            left, yes = _support(parts[2], known)
            right, no = _support(parts[4], known)
            if left is not None and left == right:
                return left, yes | no
            return None, test | yes | no
    parts = _parts(text)
    if len(parts) == 1:
        if text.startswith("BitVec.ofBool "):
            return _support(text.removeprefix("BitVec.ofBool "), known)
        if text.startswith("BitVec.getLsbD "):
            source, _, idx = text.removeprefix("BitVec.getLsbD ").rpartition(" ")
            if idx.isdigit():
                value, used = _support(source, known)
                return None if value is None else (value >> int(idx)) & 1, used
    elif len(set(parts[1::2])) == 1 and parts[1] in ("&&", "||", "^^", "==", "!="):
        op = parts[1]
        value, used = _support(parts[0], known)
        for part in parts[2::2]:
            if (op == "&&" and value == 0) or (op == "||" and value == 1):
                break
            other, ids = _support(part, known)
            if (op == "&&" and other == 0) or (op == "||" and other == 1):
                return other, ids
            used |= ids
            if value is None or other is None:
                value = None
            elif op in ("^^", "!="):
                value = int(value != other)
            elif op == "==":
                value = int(value == other)
            else:
                value = other
        return value, used
    return None, set(_VAR.findall(text))


def _layers(model, names, reset):
    """Close every edge over the exact previous state before choosing cuts."""
    layers = []
    for _ in range(len(reset) + 1):
        code, values, pins = model.cone(names)
        layers.append((code, list(zip(names, values, strict=True)), pins))
        names = sorted(n for kind, n, _ in pins.values() if kind == "state")
    steps = []
    for edge, (code, roots, pins) in enumerate(reversed(layers)):
        known, definitions = {}, {}
        for key, (kind, name, _) in pins.items():
            if kind == "inputs" and name == "reset" and edge < len(reset):
                known[key] = reset[edge]
            else:
                known[key] = steps[-1][0][name] if kind == "state" and edge else None
        for key, expr in code + roots:
            known[key], keep = _support(expr, known)
            definitions[key] = expr, keep
        steps.append((known, definitions, pins))
    return steps


def _time_cut(name):
    # Even if the unrelated CSR contents diverge, both counters must
    # still agree. Keep only clock control and the two counter fragments.
    return name.startswith("core.csr.") and name.removeprefix("core.csr.") not in {
        "large_1", "small_1", "reg_mcountinhibit", "io_status_cease_r", "reg_wfi"}


def reset_miter(native, ref, names, reset, digests, *, cut=lambda _: False):
    """Unroll with the specified reset samples and arbitrary remaining inputs.

    The final observation sees fresh unrestricted pins, including reset.
    Only the initial projected state and time-indexed interface are shared.
    """
    mapping = plan(native.signature, ref.signature)
    widths = dict(native.signature["state"])
    if dict(native.signature["inputs"]).get("reset") != 1:
        raise ValueError("expected a one-bit synchronous reset pin")
    if not reset or reset[0] != 1 or any(v not in (0, 1) for v in reset):
        raise ValueError("expected an initially asserted reset sequence")
    if not names or len(set(names)) != len(names):
        raise ValueError("expected distinct output names")
    params = {}

    def parameter(desc, bits):
        number, size = params.setdefault(desc, (len(params), bits))
        if bits != size:
            raise ValueError("inconsistent reset parameter type")
        return f"x{number}"

    def body(model, side):
        sizes = model.signature["let_widths"]
        if any(type(w) is not int or w < 0 for w in sizes):
            raise ValueError("invalid CIRCT let type")
        types = dict(zip(model.nodes, sizes, strict=True))
        steps = _layers(model, names, reset)
        rows = []

        @lru_cache(None)
        def resolve(edge, var):
            _, definitions, pins = steps[edge]
            if var in pins:
                kind, name, bits = pins[var]
                if kind == "inputs":
                    if name == "reset" and edge < len(reset):
                        return f"(BitVec.ofNat 1 {reset[edge]})"
                    return parameter((kind, edge, name), bits)
                if edge:
                    if cut(name):
                        return parameter(("free", side, edge, name), bits)
                    return resolve(edge - 1, name)
                base = parameter((kind, name), widths[name])
                return base if widths[name] == bits else project(mapping["memories"][name], base)
            expr, keep = definitions[var]

            def read(match):
                key = match[0]
                if key in keep:
                    return resolve(edge, key)
                # Scope cuts by side, step and original SSA identifier. Even
                # identically named temporaries in both imports are unrelated.
                bits = pins[key][2] if key in pins else types[key]
                return parameter(("cut", side, edge, key), bits)

            value = _VAR.sub(read, expr)
            if _VAR.fullmatch(expr):
                return value
            key = f"v{len(rows)}"
            rows.append(f"  let {key} := {value}")
            return key

        roots = [resolve(len(reset), name) for name in names]
        resolve.cache_clear()
        return "\n".join(rows + ["  (" + " ++ ".join(roots) + ")"])

    hw, firrtl = body(native, "hw"), body(ref, "firrtl")
    size = sum(dict(native.signature["outputs"])[name] for name in names)

    def binders(text=None):
        used = set(re.findall(r"\bx\d+\b", text)) if text else None
        args = []
        for i, w in params.values():
            key = f"x{i}"
            if used is not None and key not in used:
                key = "_" + key
            ty = f"BitVec {w}" if w else "Bool"
            args.append(f" ({key} : {ty})")
        return "".join(args)

    call = "".join(f" x{i}" for i, _ in params.values())
    return f"""import Std.Tactic.BVDecide
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
-- Reset on successive sampled edges {json.dumps(reset)}
-- Outputs {json.dumps(names)}
-- Initial state, time-indexed inputs and independent cuts {json.dumps(list(params))}
namespace BoomReset
set_option maxRecDepth 60000
set_option maxHeartbeats 25000000
noncomputable def hw{binders(hw)} : BitVec {size} :=
{hw}
noncomputable def firrtl{binders(firrtl)} : BitVec {size} :=
{firrtl}
theorem after_reset{binders()} : hw{call} = firrtl{call} := by
  first
  | rfl
  | dsimp only [hw, firrtl]
    all_goals bv_decide (maxSteps := 500000) (timeout := 60) -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
end BoomReset
"""


def prove_reset(a, hw, b, firrtl, digests, out, lean):
    native, ref = Transition(a, hw, "hw"), Transition(b, firrtl, "firrtl")
    for port, label in (("custom_rob_empty", "Empty"), ("time", "Time")):
        name = "auto_trace_source_out_" + port
        code = reset_miter(native, ref, [name], [1, 0], digests, cut=_time_cut)
        lean(out, f"BoomReset{label}.lean", code, module=True, export=False)
        print(f"PASS {name} after synchronous reset and one active edge", flush=True)
