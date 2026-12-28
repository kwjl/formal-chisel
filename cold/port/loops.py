"""Recover affine loops for the offline Chisel and SpinalHDL source ports."""

import bisect
import re
from collections import defaultdict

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
