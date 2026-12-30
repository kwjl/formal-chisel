"""Build and check a state map from two complete CIRCT transition signatures.

The map is only a candidate simulation relation. Its field equations can be
checked independently of the separate obligation that transitions preserve it.
"""

import json


def _fields(name, layout, total):
    rows, word = layout["rows"], layout["word"]
    if rows < 1 or word < 1 or rows * word != total:
        raise ValueError(f"{name} storage dimensions do not match its state")
    result = {}
    for port, pin, lo, width in layout["fields"]:
        key = (port, pin)
        if not port or not pin or key in result or lo < 0 or width <= 0 or lo + width > word:
            raise ValueError(f"{name} invalid, ambiguous or out-of-range field")
        result[key] = (lo, width)
    return result


def _memory(name, native, ref, nbits, rbits):
    if native["rows"] != ref["rows"]:
        raise ValueError(f"{name} memory depth changed")
    wide = _fields(name, native, nbits)
    narrow = _fields(name, ref, rbits)
    fields = set()
    for key, (dst, width) in narrow.items():
        if key not in wide or wide[key][1] != width:
            raise ValueError(f"{name} missing field or mismatched width at {key}")
        fields.add((wide[key][0], dst, width))
    # Multiple read ports may observe the same field. They must agree
    # exactly, with no duplicate sources or overlapping destinations.
    fields = sorted(fields, key=lambda f: f[1])
    end = 0
    for _, dst, width in fields:
        if dst != end:
            raise ValueError(f"{name} overlapping or missing reference field")
        end += width
    if end != ref["word"]:
        raise ValueError(f"{name} uncovered reference bits")
    end = 0
    for src, _, width in sorted(fields):
        if src < end:
            raise ValueError(f"{name} overlapping native field")
        end = src + width
    return {"rows": ref["rows"], "native": native["word"],
            "reference": ref["word"], "fields": fields}


def plan(native, reference):
    """Require a matching path, a complete field map or a provably unused binder."""
    if any(native[k] != reference[k] for k in ("clock", "inputs", "outputs")):
        raise ValueError("CIRCT transition interface mismatch")
    states = dict(native["state"])
    layout, ref = native["layout"], reference["layout"]
    unread = set(ref["unused"])
    memories, unused = {}, []
    for name, width in reference["state"]:
        bits = states.get(name)
        if bits == width:
            continue
        if bits is None and name in unread:
            unused.append(name)
        elif (bits is not None and bits > width and
              name in layout["memories"] and name in ref["memories"]):
            memories[name] = _memory(name, layout["memories"][name],
                                     ref["memories"][name], bits, width)
        else:
            raise ValueError(f"Unmatched state {name} (native {bits}, reference {width})")
    return {"memories": memories, "unused": unused}


def _runs(fields):
    """Merge adjacent extracts, preserving low-to-high layout."""
    runs = []
    for src, _, width in fields:
        if runs and runs[-1][0] + runs[-1][1] == src:
            runs[-1][1] += width
        else:
            runs.append([src, width])
    return runs


def project(memory, value):
    """Lean expression for the flat projection in the transition ABI."""
    wide = memory["native"]
    runs = _runs(memory["fields"])
    parts = [f"(BitVec.extractLsb' {row * wide + start} {length} {value})"
             for row in range(memory["rows"]) for start, length in runs]
    return "(" + " ++ ".join(reversed(parts)) + ")"


def proof(mapping, digests):
    """Check every named row slice and surjectivity of the word projection."""
    code = ["import Std.Tactic.BVDecide",
            "-- SHA256 of ordered SV inputs " + json.dumps(digests, sort_keys=True),
            "-- State map " + json.dumps(mapping, sort_keys=True),
            "namespace StateLayout", "set_option maxRecDepth 16000",
            "set_option maxHeartbeats 8000000"]
    unique = {}
    for path, m in mapping["memories"].items():
        key = json.dumps(m, sort_keys=True)
        idx = unique.get(key, len(unique))
        code.append(f"-- {json.dumps(path)} uses projection {idx}")
        if key in unique:
            continue
        unique[key] = idx
        rows, n, r = m["rows"], m["native"], m["reference"]
        fields = m["fields"]
        word = project(dict(m, rows=1), "x")
        # Build a right inverse by zeroing the discarded positions.
        inverse = []
        offset = 0
        for src, dst, width in sorted(fields):
            if src > offset:
                inverse.append(f"(BitVec.ofNat {src - offset} 0)")
            inverse.append(f"(BitVec.extractLsb' {dst} {width} y)")
            offset = src + width
        if offset < n:
            inverse.append(f"(BitVec.ofNat {n - offset} 0)")
        inv = " ++ ".join(reversed(inverse))
        code.extend([f"namespace Layout{idx}",
                     f"def word (x : BitVec {n}) : BitVec {r} := {word}",
                     f"def extend (y : BitVec {r}) : BitVec {n} := {inv}",
                     f"theorem onto (y : BitVec {r}) : word (extend y) = y := by",
                     "  unfold word extend", "  bv_decide"])
        checks = [f"BitVec.extractLsb' {dst} {width} (word x) = "
                  f"BitVec.extractLsb' {src} {width} x" for src, dst, width in fields]
        rows_match = [f"BitVec.extractLsb' {i * r} {r} (packed q) = "
                      f"word (BitVec.extractLsb' {i * n} {n} q)" for i in range(rows)]
        code.extend([f"def matchesFields (x : BitVec {n}) : Prop :=",
                     "  " + " ∧\n  ".join(checks),
                     f"theorem read (x : BitVec {n}) : matchesFields x := by",
                     "  unfold matchesFields word", "  bv_decide",
                     f"theorem allRows (q : BitVec {n * rows}) (i : Fin {rows}) :",
                     f"    matchesFields (BitVec.extractLsb' (i.val * {n}) {n} q) := read _",
                     f"def packed (q : BitVec {n * rows}) : BitVec {r * rows} := {project(m, 'q')}",
                     f"theorem packing (q : BitVec {n * rows}) :",
                     "  " + " ∧\n  ".join(rows_match) + " := by",
                     "  unfold packed word", "  bv_decide",
                     f"end Layout{idx}"])
    return "\n".join([*code, "end StateLayout", ""])
