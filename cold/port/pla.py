"""Recover MSB-first PLA product terms from Chisel's pla.scala."""

import re


def lift(rows):
    result = []
    selects = ("pla.scala 90:45", "pla.scala 91:29")
    i = 0
    while i < len(rows):
        site, command = rows[i]
        if site.endswith("pla.scala 77:22"):
            pos, width = re.fullmatch(r"val (\w+) = Wire\(U(\d+)\)", command).groups()
        if site.endswith("pla.scala 78:21"):
            inv, src = re.fullmatch(r"val (\w+) = not\((\w+)\)", command).groups()
            if src != pos:
                raise ValueError(command)
        if not site.endswith(selects):
            result.append((site, command))
            i += 1
            continue

        pattern = ["?"] * int(width)
        prior = -1
        names = set()
        while rows[i][0].endswith(selects):
            name, src, bit = re.fullmatch(r"val (\w+) = bits\((\w+), (\d+), \3\)", rows[i][1]).groups()
            bit = int(bit)
            if not prior < bit < len(pattern):
                raise ValueError(rows[i])
            prior = bit
            pattern[-1 - bit] = {pos: "1", inv: "0"}[src]
            names.add(name)
            i += 1
        while rows[i][0].endswith("pla.scala 98:53"):
            name, a, b = re.fullmatch(r"val (\w+) = cat\((\w+), (\w+)\)", rows[i][1]).groups()
            names.remove(a)
            names.remove(b)
            names.add(name)
            i += 1
        site, reduction = rows[i]
        out, operand = re.fullmatch(r"val (\w+) = andr\((\w+)\)", reduction).groups()
        if not site.endswith("pla.scala 98:70") or names != {operand}:
            raise ValueError(reduction)
        mask = "".join(pattern)
        result.append((site, f'val {out} = product({pos}, {inv}, "{mask}")'))
        i += 1
    return result
