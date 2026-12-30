"""Factor masked RAM updates without bit-blasting the full array."""

import re

import boom_frontier


def _commands(term, typed, dependent, control):
    """Cut at complete Boolean enables and shifted row addresses.

    A variable inside a guard may have no counterpart in the other lowering.
    Compare the guards as units. Both the command equality and the reassembly
    of the original two RAM updates are checked by Lean.
    """
    def lift(expr, bits):
        if dependent.intersection(re.findall(r"\b[xv]\d+\b", expr)):
            return expr
        key = f"v{1000000000 + len(control)}"
        if key in typed:
            raise ValueError("command name collision")
        typed[key] = bits
        control.append(f"  let {key} := {expr}")
        return key

    # The shift argument has the form ((BitVec.setWidth W addr) * rowBits).
    # Stop at the matching parenthesis, even for muxed addresses.
    def address(m):
        return lift(m[0], int(m[1]))

    expr = r"[^()]*"
    for _ in range(12):
        expr = rf"[^()]*(?:\({expr}\)[^()]*)*"
    term = re.sub(r"\(BitVec.setWidth (\d+) " + expr + r"\)(?= \* \d+\))", address, term)
    return re.sub(r"\bbif ((?:(?!\bbif | then ).)*) then ",
                  lambda m: "bif " + lift(m[1], 0) + " then ", term)


def _ram_miter(native, ref, name, body, pins):
    return boom_frontier._ram_miter(native, ref, name, body, pins,
                                   split_commands=_commands)


# The latency-one memory read uses only the stored address. Extract the
# complete row, leaving all validity, forwarding and lane logic in the miter.
_ROW = re.compile(
    r"\(BitVec.extractLsb' 0 (\d+) \((x\d+) >>> \(\(BitVec.setWidth \d+ "
    r"\((v\d+) - x\d+\)\) \* \1\)\)\)")


def read_miter(body, pins, threshold=1024):
    """Prove equality on arbitrary rows, then instantiate the actual reads.

    Lean checks that applying the smaller theorem to these concrete shifts
    and extracts definitionally yields the entire original goal. Distinct
    address operands always produce distinct arguments.
    """
    original, statement = boom_frontier._definitions_and_goal(body)
    words = {}
    split = []
    for label in ("hw", "firrtl"):
        _, *lines = original[original.index(f"noncomputable def {label} "):].splitlines()
        bindings = {}
        for line in lines:
            if not line.startswith("  let "):
                break
            key, expr = line[6:].split(" := ", 1)
            bindings[key] = expr

        def replace(m):
            width, mem, offset = m.groups()
            if pins[int(mem[1:])][2] < threshold:
                return m[0]
            const = bindings.get(offset, "")
            if not re.fullmatch(r"BitVec.ofNat \d+ \d+", const):
                return m[0]
            term = m[0].replace("(" + offset + " - ", "((" + const + ") - ")
            index, _ = words.setdefault(term, (len(words), int(width)))
            return f"row{index}"

        result = _ROW.sub(replace, line)
        live = set(re.findall(r"\b[vx]\d+\b", result))
        rows = [result]
        for key, expr in reversed(bindings.items()):
            if key in live:
                term = _ROW.sub(replace, expr)
                rows.append(f"  let {key} := {term}")
                live.update(re.findall(r"\b[vx]\d+\b", term))
        split.append("\n".join(reversed(rows)))
    if not words:
        raise ValueError("no synchronous RAM read in miter")
    args = "".join(f" x{i}" for i in range(len(pins)))
    small = args + "".join(f" row{i}" for i in range(len(words)))
    full = args + "".join(f" {term}" for term in words)

    def params(text):
        used = set(re.findall(r"\b(?:x|row)\d+\b", text))
        types = [(f"x{i}", w) for i, (_, _, w) in enumerate(pins)]
        types.extend((f"row{i}", w) for i, w in words.values())
        return "".join(f" ({'' if k in used else '_'}{k} : BitVec {w})" for k, w in types)

    return original + f"""
noncomputable def hwRead{params(split[0])} :=
{split[0]}
noncomputable def refRead{params(split[1])} :=
{split[1]}
theorem rowsEqual{params(small)} : hwRead{small} = refRead{small} := by
  dsimp only [hwRead, refRead]
  bv_decide (maxSteps := 200000) (timeout := 60) -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
theorem equal{statement} := by
  exact rowsEqual{full}
"""
