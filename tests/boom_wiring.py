"""Bind the exact bytes of both BOOM wrappers and platform openings in Lean.

The kernel checks the byte strings against a separate serializer and the
SoC equations. Splits keep literals and reduction depth bounded. They do
not supply instance identities or connection names to the serializer.
"""

import json
from pathlib import Path
import re

TEMPLATE = Path(__file__).resolve().parents[1] / "formal/BoomWiring.lean.in"


def wrapper(text):
    """Capture the header, 64 instance regions and footer, preserving every byte."""
    cuts = [m.start() for m in re.finditer("^  assign cpu_atomic", text, re.MULTILINE)]
    if len(cuts) != 64:
        raise ValueError("64 distinct rows required")
    cuts.append(text.index("  NativeFabric #("))
    return split(text, cuts)


def split(text, positions):
    parts = [text[i:j] for i, j in zip([0, *positions], [*positions, len(text)], strict=True)]
    if "".join(parts) != text:
        raise ValueError("source serialization changed")
    return packed(parts)


def platform(circuit, opened, leaf):
    """Select boundaries only. Lean checks the replacement on both sides."""
    start = "module NativePlatform(\n"
    offset = circuit.index(start) + len(start)
    before = circuit.index("  lines_1024x146 lines_ext (")
    physical = split(circuit, [len(leaf), offset, before, circuit.index("  assign io_ready =", before)])
    logical = split(
        opened,
        [
            offset - len(leaf),
            opened.index("  input          clock,"),
            opened.index("  assign _lines_ext_R0_data = fc_image"),
            opened.index("  assign io_ready ="),
        ],
    )
    return physical, logical


def packed(strings):
    from boom_sram_proof import _bytes

    def piece(text):
        data = text.encode()
        if len(data) <= 5000:
            return _bytes(data)
        chunks = [_bytes(data[k : k + 4096]) for k in range(0, len(data), 4096)]
        return "join [" + ",\n".join(chunks) + "]"

    return "[" + ",\n".join(map(piece, strings)) + "]"


def pins(abi, side):
    return "[" + ", ".join(f"({json.dumps(name)}, {width})" for name, width in abi[side]) + "]"


def certify(source, sig, tile, work, leaf):
    """Embed the exact projections in BoomSoC.lean, including both platform bodies."""
    values = {
        "TILE_IN": pins(tile, "inputs"),
        "TILE_OUT": pins(tile, "outputs"),
        "CTRL_IN": pins(sig, "inputs"),
        "CTRL_OUT": pins(sig, "outputs"),
        "CLOCK": json.dumps(sig["clock"]),
    }
    for kind in ("hw", "firrtl"):
        folder = work / kind
        original = (folder / "NativeSystem.sv").read_bytes().decode()
        cache = (folder / "NativePlatform.sv").read_bytes().decode()
        body = (folder / "OpenPlatform.sv").read_bytes().decode()
        system = (folder / "OpenSystem.sv").read_bytes().decode()
        a, b = platform(cache, body, leaf)
        values[kind.upper() + "_CLOSED"] = a
        values[kind.upper() + "_OPEN"] = b
        if kind == "hw":
            baseline = original, system
            values["CLOSED"] = wrapper(original)
            values["OPEN"] = wrapper(system)
        elif baseline != (original, system):
            raise ValueError("wrapper difference")
    proof = re.sub(r"@([A-Z_]+)@", lambda m: values[m[1]], TEMPLATE.read_text())
    if source.count("-- INSERT WIRING") != 1:
        raise ValueError("missing wiring insertion point")
    return source.replace("-- INSERT WIRING", proof)
