"""Match every changed leaf to the two serializations of the verified RAM IR."""
import json
from pathlib import Path
import re

from boom_reset import DIGESTS, LOGICAL, digest_split
from boom_sram import parse

ROOT = Path(__file__).resolve().parents[2]


def _quote(text):
    return json.dumps(text, ensure_ascii=False)


def _bytes(data):
    # Exact length and every byte in the order of BoomSRAM.Bytes.pack.
    # Using base 256 lets Lean check even the large SRAM leaves in its
    # kernel without evaluating the runtime's String operations.
    return f"⟨{len(data)}, {hex(int.from_bytes(data, 'little'))}⟩"


def _descriptor(m):
    # Lean re-emits the actual declaration from the geometry. The rest
    # of the prefix is unchanged between the two implementations.
    decl = re.search(r"^  var logic .*Memory\[0:\d+\];\n", m.prefix, re.M)
    if not decl:
        raise ValueError("missing physical memory geometry")
    header, pipeline = m.prefix[:decl.start()], m.prefix[decl.end():]
    writes = ", ".join(f"⟨{_quote(g)}, {_quote(a)}, {l}, {_quote(d)}⟩"
                       for g, a, _, d, l in m.writes)
    reads = ", ".join("⟨" + ", ".join(map(_quote, r)) + "⟩" for r in m.reads)
    return (f"⟨{_bytes(header.encode())}, {m.depth}, {m.lane_bits}, {m.lanes}, {_bytes(pipeline.encode())}, "
            f"{_quote(m.clock)}, [{writes}], [{reads}]⟩")


def table(kind, physical, logical):
    if list(physical) != list(logical):
        raise ValueError("changed BOOM module order")
    pairs = []
    for name, src in logical.items():
        if b"Memory <= '{default:'0}" not in src:
            if src != physical[name]:
                raise ValueError(f"{name} changed outside SRAM lowering")
            continue
        m = parse(src.decode())
        pairs.append(f"⟨{_descriptor(m)}, {_bytes(physical[name])}, {_bytes(src)}⟩")
    if not pairs:
        raise ValueError("empty SRAM table")
    entries = ",\n  ".join(pairs)
    return f"""
def {kind} : List Pair := [
  {entries}]

theorem {kind}Bytes : {kind}.all Pair.check = true := by decide +kernel

theorem {kind}Replacement : Certified {kind} := certificate {kind}Bytes
"""


def certify(out, lean, images):
    specs = []
    for kind in ("hw", "firrtl"):
        physical, logical = images[kind]
        if digest_split(physical) != DIGESTS[kind] or digest_split(logical) != LOGICAL[kind]:
            raise ValueError(f"unreviewed {kind} synthesis pair")
        specs.append(table(kind, physical, logical))
    code = (ROOT / "formal/BoomSRAM.lean").read_text()
    code += f"""
-- Ordered physical SV SHA256 {json.dumps(DIGESTS, sort_keys=True)}
-- Ordered logical SV SHA256 {json.dumps(LOGICAL, sort_keys=True)}
namespace BoomSRAM
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
{''.join(specs)}
end BoomSRAM
"""
    lean(out, "BoomSRAM.lean", code, module=True)
