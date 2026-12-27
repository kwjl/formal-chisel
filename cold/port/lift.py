#!/usr/bin/env python3
"""One-time porting aid for this Large BOOM revision. Never used by fc cold.

Recover shared constructors, aggregate connections and affine for loops from
Chisel commands and their Scala source positions. The output is a specialized
source port. It cannot recover the full parameter space of the Scala program.
"""

import argparse
import bisect
import json
import re
from collections import defaultdict
from hashlib import sha256
from pathlib import Path

import pla

ROOT = Path(__file__).resolve().parents[2]
source = ROOT / "build/native"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("target", type=Path, help="empty output directory for the new port")
target = parser.parse_args().target
target.mkdir(exist_ok=True, parents=True)
if any(target.iterdir()):
    parser.error("choose an empty directory to avoid mixing port revisions")

# Keep two classes as their actual Scala sources. The LSU file also defines
# unrelated classes, so carry over just the forwarding class and its imports.
revision = sha256((ROOT / "cold/sources.lock").read_bytes()).hexdigest()[:16]
boom = ROOT / ".tools/cold/sources" / revision / "boom/src/main/scala/v4"
(target / "BoomRAS.scala").write_bytes((boom / "ifu/bpd/ras.scala").read_bytes())
lsu = (boom / "lsu/lsu.scala").read_text()
age = lsu[lsu.index("class ForwardingAgeLogic(") :]
preamble = lsu.split("\n\n", 1)[0] + "\n\npackage boom.v4.lsu\n\nimport chisel3._\nimport chisel3.util._\n\n"
(target / "ForwardingAgeLogic.scala").write_text(preamble + age[: age.index("\n}") + 2] + "\n")

header = "// Derived from pinned Chisel sources. See ../boom-licenses/ for attribution and licenses.\n"
records = {}
types = {}
by_first = defaultdict(list)
source_names = {json.dumps(t): name for t, name in json.loads((source / "source.names.json").read_text())}
counter = defaultdict(int)


def dtype(t):
    if isinstance(t, str):
        return t
    if t and isinstance(t[0], int):
        return f"Vec({t[0]}, {dtype(t[1])})"
    fields = tuple((k, flip, dtype(v)) for k, flip, v in t)
    if fields not in records:
        base = source_names.get(json.dumps(t), "Bundle")
        if base in ("DecoupledIO", "Valid") and fields and fields[-1][0] == "bits":
            elem = fields[-1][2]
            if elem.isidentifier():
                base += "_" + elem
        counter[base] += 1
        name = base if counter[base] == 1 else f"{base}_{counter[base]}"
        if name in types:
            raise ValueError(f"duplicate type {name}")
        records[fields] = name
        types[name] = fields
    return records[fields]


def leaves(t, prefix="", rev=False):
    if t.startswith("Vec("):
        size, elem = t[4:-1].split(", ", 1)
        for i in range(int(size)):
            yield from leaves(elem, f"{prefix}[{i}]", rev)
    elif t in types:
        # Chisel visits fields in reverse insertion order for bulk connects.
        for k, flipped, elem in reversed(types[t]):
            yield from leaves(elem, f"{prefix}.{k}", rev ^ flipped)
    else:
        yield prefix, rev


def bulk(rows):
    """Recover <> and DontCare over bundle fields, including Vecs and flips."""
    i = 0
    while i < len(rows):
        site, cmd = rows[i]
        dst, sep, src = cmd.partition(" := ")
        matched = False
        if sep and "." in dst:
            invalid = src == "DontCare"
            for suffix, body, bundle in by_first[dst.split(".")[-1]]:
                if not dst.endswith(suffix) or (not invalid and not src.endswith(suffix)):
                    continue
                a, b = dst[: -len(suffix)], src[: -len(suffix)]
                if body[0][1] and not invalid:
                    a, b = b, a
                if i + len(body) > len(rows):
                    continue
                for j, (path, flip) in enumerate(body):
                    if invalid:
                        check = f"{a}{path} := DontCare"
                    elif flip:
                        check = f"{b}{path} := {a}{path}"
                    else:
                        check = f"{a}{path} := {b}{path}"
                    if rows[i + j] != (site, check):
                        break
                else:
                    op = f"invalidate({bundle}, {a})" if invalid else f"connect({bundle}, {a}, {b})"
                    yield site, op
                    i += len(body)
                    matched = True
                    break
        if not matched:
            yield rows[i]
            i += 1


digits = re.compile(r"\d+")


def loops(rows):
    """Only fold complete, balanced repetitions with exactly affine indices."""
    shapes, numbers = [], []
    pos = defaultdict(list)
    depth = [0]
    for site, s in rows:
        shape = site, digits.sub("#", s)
        pos[shape].append(len(shapes))
        shapes.append(shape)
        numbers.append(tuple(map(int, digits.findall(s))))
        depth.append(depth[-1] + s.endswith("{") - s.startswith("}"))
    i = 0
    while i < len(rows):
        choices = pos[shapes[i]]
        start = bisect.bisect_right(choices, i)
        best = (0, 0)
        for j in choices[start : start + 16]:
            p = j - i
            if j + 2 * p > len(rows) or p > 2048:
                break
            if depth[i] != depth[j] or shapes[i] != shapes[j + p]:
                continue
            if shapes[i:j] != shapes[j : j + p] or shapes[i:j] != shapes[j + p : j + 2 * p]:
                continue
            if min(depth[i:j]) < depth[i] or any(
                '"' in s or s.startswith("} else") and depth[k] == depth[i]
                for k, (_, s) in enumerate(rows[i:j], i)
            ):
                continue
            n = 2
            while i + (n + 1) * p <= len(rows) and shapes[i:j] == shapes[i + n * p : j + n * p]:
                if not all(
                    a + n * (b - a) == c
                    for k in range(i, j)
                    for a, b, c in zip(numbers[k], numbers[k + p], numbers[k + n * p])
                ):
                    break
                n += 1
            if n >= 3 and (n - 1) * p > best[0]:
                best = (n - 1) * p, p
        saved, period = best
        if not saved:
            yield rows[i][1]
            i += 1
            continue
        yield f"for i in 0 until {saved // period + 1} {{"
        for k in range(i, i + period):
            vals = iter(zip(numbers[k], numbers[k + period]))

            def replace(m, vals=vals):
                a, b = next(vals)
                if a == b:
                    return m.group()
                scale = "" if b - a == 1 else f"*{b - a}"
                offset = "" if not a else f"+{a}"
                return "${i" + scale + offset + "}"

            yield digits.sub(replace, rows[k][1])
        yield "}"
        i += saved + period


def indent(lines):
    level = 1
    for s in lines:
        level -= s.startswith("}")
        assert level > 0
        yield "  " * level + s + "\n"
        level += s.endswith("{")
    assert level == 1


modules = [json.loads(line) for line in (source / "source.jsonl").open()]
aliases = {k: dtype(v) for k, v in json.loads((source / "source.types.json").read_text()).items()}
for m in modules:
    for port in m["ports"]:
        port[2] = dtype(port[2])
for name in types:
    body = list(leaves(name))
    if len(body) >= 3:
        suffix = body[0][0]
        by_first[suffix.split(".")[-1]].append((suffix, body, name))
for choices in by_first.values():
    choices.sort(key=lambda entry: -len(entry[1]))
with (target / "Bundles.nch").open("w") as f:
    f.write(header)
    for name, fields in types.items():
        f.write(f"\nbundle {name} {{\n")
        for k, flip, v in fields:
            f.write("  " + ("flip " if flip else "") + f"{k}: {v}\n")
        f.write("}\n")

seen, classes, variants = {}, {}, defaultdict(int)
design = [header, "top BoomTile\n"]
special = {"BoomRAS": "nRasEntries=32, vaddrBitsExtended=40", "ForwardingAgeLogic": "n=24"}
for m in modules:
    base = re.sub(r"\W", "", m["base"])
    ports = [("output " if d else "input ") + f"{n}: {t}" for n, d, t in m["ports"]]
    rows = []
    for site, s in m["ops"]:
        if " = Module(" in s:
            s = s.split("(")[0] + "(" + classes[s.split("(")[1][:-1]] + ")"
        elif re.search(r" = (Wire|Reg|RegInit|Mem|SyncReadMem)\(", s):
            s = re.sub(r"(?<=[( ])T_\d+(?=[,)])", lambda match: aliases[match.group()], s, count=1)
        rows.append((site, s))
    key = base, tuple(ports), tuple(s for _, s in rows)
    if key in seen:
        classes[m["name"]] = seen[key]
        continue
    variants[base] += 1
    name = base if variants[base] == 1 else base + "_Variant" + str(variants[base])
    classes[m["name"]] = seen[key] = name
    if base in special:
        assert name == base
        design.append(f"scala {base}({special[base]})\n")
        continue
    design.append(f"include {name}\n")
    path = re.sub(r"^.*?/sources/[^/]+/", "", m["site"])
    with (target / (name + ".nch")).open("w") as f:
        f.write(header + "// " + path + "\n")
        f.write(f"class {name} as {base} {{\n")
        f.writelines(indent(ports))
        if base == "plusarg_reader":
            f.write('  blackbox plusarg_reader(DEFAULT=13, FORMAT="boom_timeout=%d", WIDTH=5)\n')
        else:
            f.writelines(indent(loops(list(bulk(pla.lift(rows))))))
        f.write("}\n")
(target / "LargeBoom.nch").write_text("".join(design))
(target / "annotations.json").write_text(
    json.dumps(json.loads((source / "source.anno.json").read_text()), indent=2) + "\n"
)
print(f"{len(modules)} instances, {len(seen)} classes, {len(types)} bundles")
