"""Build the direct graph-to-bank proof terms for the closed BOOM feedback set."""

import json
import re

from private_banks import cone, immediate_inputs
from private_certificate import parse
from private_ports import observation_inputs, parameters
from private_rows import BACKENDS, sites


def graph(tile, side):
    sig, rows, ids = parse((tile / (side + ".ssa")).read_bytes(), True)
    indices = {
        (kind, n): j + (len(sig["inputs"]) if kind == "state" else 0)
        for kind in ("state", "inputs")
        for j, (n, w) in enumerate(sig[kind])
    }
    regs = {n: (j, w, ids[j + len(sig["outputs"])]) for j, (n, w) in enumerate(sig["state"])}
    mem = {s.name: s for s in sites(tile, side)[0]}
    return sig, rows, indices, regs, mem


def geometry(tile):
    order = json.loads((tile / "BoomWiring.lean").read_text().split("-- Padding order ")[1].splitlines()[0])
    layout = json.loads((tile / "StateLayout.lean").read_text().split("-- State map ")[1].splitlines()[0])[
        "memories"
    ]
    return order, layout


def bank(tile, side, graph, module, shapes=None):
    """Propose topological gate records and a packed register or command per result.

    The numeric stream is input to CIRCTTerms.bank. Each proof must check
    against both the graph and the original symbolic bank application.
    """
    sig, rows, indices, regs, mem = graph
    data = (tile / (module + ".lean")).read_text()
    names = json.loads(data.split("-- Ordered results ")[1].splitlines()[0])
    args = json.loads(data.split("-- Joint inputs and current state ")[1].splitlines()[0])
    ins = [indices[t, n] for t, n, _ in args]
    inputs = sig["inputs"] + sig["state"]
    base = len(inputs)
    order, layout = shapes or geometry(tile)
    roots = []
    outs = []
    for n in names:
        if n not in mem:
            j, w, i = regs[n]
            roots.append(i)
            outs.extend([i, j, 0])
            continue
        m = mem[n]
        width = layout[n]["reference"] if n in layout else m.bits
        proj = order.index(n) + 1 if n in order and side == "hw" else 0
        outs.extend([m.reset, width * m.rows * m.lanes, len(m.order)])
        roots.append(m.reset)
        for lane, (e, a, x, l) in zip(m.order, m.controls, strict=True):
            roots.extend([e, a, l])
            g = mask = mode = mid = 0
            # The single-lane PTW RAM has a separate write-mode input.
            # The graph and bank proofs check the proposed enable tree.
            if m.lanes == 1 and m.name == "ptw.l2_tlb_ram_ext.Memory":
                g, mode = rows[e - base][2:4]
            if m.lanes > 1:
                mid = e
                g, mask = rows[e - base][2:4]
                if rows[mask - base][0] != 12:
                    mid, mode = g, mask
                    g, mask = rows[mid - base][2:4]
                if rows[mask - base][0] != 12:
                    raise ValueError("missing mask")
            outs.extend([e, a, l, width, proj, g, mask, mode, mid, x if m.lanes > 1 else 0, lane])
    needed = cone(rows, base, roots)
    if not {i for i in needed if i < base} <= set(ins):
        raise ValueError("missing primary")
    ops = []
    narrow = False
    for i in sorted(needed.union(ins)):
        if i >= base:
            ops.extend((i, *rows[i - base]))
            continue
        n, w = inputs[i]
        if side == "firrtl" and n in order:
            narrow = True
            ops.extend((i, 33, w, order.index(n), 0, 0))
        else:
            ops.extend((i, 32, w, 0, 0, 0))
    name = "PrivateHW" if side == "hw" else "PrivateFIRRTL"
    num = module[12:]
    guard = str(narrow).lower()

    def txt(xs):
        return '"' + " ".join(map(str, xs)) + '"'

    return f"""import {module}
import CIRCTTerms
import {name}Next
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
run_cmd (CIRCTSSA.Private.Terms.bank `{name}.linked{num} `{name}.tile `{module}.{side}
    {txt(ops)}
    {txt(ins)}
    {txt(outs)} {guard})
"""


def projections(tile):
    from state_layout import project

    text = (tile / "StateLayout.lean").read_text()
    layout = json.loads(text.split("-- State map ")[1].splitlines()[0])["memories"]
    names = json.loads((tile / "BoomWiring.lean").read_text().split("-- Padding order ")[1].splitlines()[0])
    with (tile / "firrtl.ssa").open("rb") as f:
        sig = json.loads(f.readline())
    mods = [
        "import CIRCTPacket\nimport BoomWiring\nopen CIRCTSSA.Private CIRCTSSA.Private.Ports BoomFullTrace\nnamespace PrivateMap"
    ]
    terms = []
    proofs = []
    for j, n in enumerate(names):
        m = layout[n]
        w = m["native"]
        k = m["reference"]
        rows = m["rows"]
        i = len(sig["inputs"]) + sig["state"].index([n, k * rows])
        mods.append(f"def row{j} (x : BitVec {w}) : BitVec {k} := {project(dict(m, rows=1), 'x')}")
        terms.append(f"  if i == {i} then (Ram{j}.project (BitVec.ofNat {w * rows} (f {i}))).toNat else")
        proofs.append(f"""
theorem input{j} (d : Design) (f : Nat → Nat)
    (lo : Nat.ble {i + 1} d.base = true) (sz : d.named.width {i} = {k * rows}) :
    Holds d (view f) {i} (Ram{j}.project (BitVec.ofNat {w * rows} (f {i}))) := by
  have eq := Logic.input d (view f) {i} {k * rows} lo sz
  change Holds d (view f) {i} (BitVec.ofNat {k * rows} (Ram{j}.project (BitVec.ofNat {w * rows} (f {i}))).toNat) at eq
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using eq
""")
    return "\n".join(
        [*mods, "def view (f : Nat → Nat) (i : Nat) :=", *terms, "  f i", *proofs, "end PrivateMap", ""]
    )


PARTS = 8
LIMITS = """
set_option maxHeartbeats 800000000
set_option maxRecDepth 120000
"""


def ports(tile, side):
    with (tile / (side + ".ssa")).open("rb") as stream:
        sig = json.loads(stream.readline())
    bindings = immediate_inputs(tile, sig)
    obs = {}
    for (i, w), value in zip(parameters(tile, sig), observation_inputs(tile, sig), strict=True):
        obs[i] = (re.sub(r"\bq\b", "q.1", value), w)
    for i in bindings.keys() & obs.keys():
        if bindings[i] != obs[i]:
            raise ValueError("incompatible immediate and observation inputs")
    return bindings, obs


def under_context(s):
    return re.sub(r"\b([qu])\b", r"c.\1", s)


def mapping(tile, side, names):
    name = dict(BACKENDS)[side]
    bindings, obs = ports(tile, side)
    extra = "".join(
        f"  if i == {i} then {under_context(value)}.toNat else\n"
        for i, (value, _) in obs.items()
        if i not in bindings
    )
    return (
        "import CIRCTRoute\n"
        + "".join("import Link" + side + n + "\n" for n in names)
        + LIMITS
        + f"""
open CIRCTSSA.Private.Route
namespace {name}
def initialInputs (c : Context) (i : Nat) :=
{extra}  coordinates c.extra c.q c.u i
end {name}

run_cmd CIRCTSSA.Private.Route.coordinates {str(side == "hw").lower()}
"""
    )


def bindings(side, j):
    lo, hi = j * 180 // PARTS, (j + 1) * 180 // PARTS
    return (
        f"import Coord{side}\n"
        + LIMITS
        + f"""
run_cmd CIRCTSSA.Private.Route.attach {str(side == "hw").lower()} {lo} {hi}
"""
    )


def group(tile, side):
    name = dict(BACKENDS)[side]
    bindings, obs = ports(tile, side)
    ref = "HW" if side == "hw" else "Ref"
    drive = "sources c" if side == "hw" else "PrivateMap.view (sources c)"
    imports = "".join(f"import Bind{side}{j}\n" for j in range(PARTS))
    claims = []
    for i, (value, w) in (bindings | obs).items():
        expr = under_context(value)
        claims.append(f"""theorem inputAt{i} (c : Context) :
    BitVec.ofNat {w} ({drive} {i}) = {expr} := PrivateBridge.word {expr}
""")

    def facts(xs):
        return ", ".join(f"inputAt{i}" for i in xs)

    return (
        imports
        + LIMITS
        + f"""
run_cmd CIRCTSSA.Private.Route.compose {str(side == "hw").lower()}

namespace {name}
open CIRCTSSA.Private CIRCTSSA.Private.Ports CIRCTSSA.Private.Route BoomFullTrace BoomOutputs

{"".join(claims)}
noncomputable def immediate (c : Context) : BankState :=
  let f := {drive}
  let s := (Next.edge tile rows (regs tile f) (pins tile f)).2
  (read0 f s, read1 s, read2 s, read3 s, read4 s, read5 s, read6 s, read7 s)

theorem immediateEq (c : Context) : immediate c = update{ref} c.q c.u := by
  simp only [immediate, bank0, bank1, bank2, bank3, bank4, bank5, bank6, bank7]
  simp only [{facts(bindings)}]
  rfl

noncomputable def sample (c : Context) : Observation :=
  PrivateBridge.pack (observed tile ({drive}))

theorem sampleEq (c : Context) : sample c = observe{ref} c.q.1 c.u := by
  unfold sample
  rw [outputs]
  unfold symbolic
  simp only [{facts(obs)}]
  exact PrivateBridge.restore (observe{ref} c.q.1 c.u)

end {name}
"""
    )


def connections(tile, side):
    name = dict(BACKENDS)[side]
    which = "native" if side == "hw" else "reference"
    items, _, _ = sites(tile, side)
    order = json.loads((tile / "BoomWiring.lean").read_text().split("-- Padding order ")[1].splitlines()[0])
    with (tile / "firrtl.ssa").open("rb") as f:
        widths = dict(json.loads(f.readline())["state"])
    drive = "sources c" if side == "hw" else "PrivateMap.view (sources c)"
    src = [
        f"""import CIRCTDeep
import Command{side}Ports

namespace {name}
open CIRCTSSA.Private CIRCTSSA.Deep
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
"""
    ]
    claims = []
    proofs = []
    for m in items:
        k = m.key
        cmd = f"(command{k} ({drive}))"
        if side == "hw" and m.name in order:
            op = {1: "one", 3: "three"}[len(m.order)]
            cmd = f"(Commands.{op} PrivateMap.row{order.index(m.name)} {m.address} {widths[m.name]} {cmd})"
        claims.append(f"Connected {which} {k} issued{k}")
        proofs.append(f"connected{k}")
        src.append(f"""
noncomputable def issued{k} (c : Route.Context) := {cmd}.toNat

theorem connected{k} : {claims[-1]} := by
  apply connect
  intro extra q i
  exact congrArg BitVec.toNat (commandField{k} (current extra q i))
""")
    src.append("\ndef attachedCommands : Prop :=\n  " + " ∧\n  ".join(claims))
    src.append("\ntheorem commands : attachedCommands :=\n  ⟨" + ", ".join(proofs) + "⟩\nend " + name + "\n")
    return "".join(src)


# Pin the entire set independently of the generated import list.
BANKS = tuple(
    sorted(
        f"{label}{j}"
        for label, count in (
            ("", 12),
            ("Front", 23),
            ("Deep", 33),
            ("Cache", 27),
            ("Core", 30),
            ("Fetch", 12),
            ("Bpd", 43),
        )
        for j in range(count)
    )
)
MODULES = [
    "CIRCTLogic",
    "CIRCTPacket",
    "CIRCTMap",
    "CIRCTTerms",
    "CIRCTRoute",
    *(f"Link{s}{b}" for s, _ in BACKENDS for b in BANKS),
    *(f"Coord{s}" for s, _ in BACKENDS),
    *(f"Bind{s}{j}" for s, _ in BACKENDS for j in range(PARTS)),
    *(f"Group{s}" for s, _ in BACKENDS),
    "CIRCTDeep",
    *(f"Attached{s}Ports" for s, _ in BACKENDS),
    "CIRCTComplete",
]
ROOTS = [
    *(f"{name}.{term}{b}" for _, name in BACKENDS for term in ("linked", "bound") for b in BANKS),
    *(
        f"{name}.{term}Eq"
        for _, name in BACKENDS
        for term in ("sample", "immediate", "supply", "advance", "feed")
    ),
    *(f"{name}.connected{i}" for _, name in BACKENDS for i in range(96)),
    *(f"{name}.commands" for _, name in BACKENDS),
    *(
        f"CIRCTSSA.Deep.{term}"
        for term in (
            "nativeEq",
            "referenceEq",
            "agreement",
            "independent64",
            "source64",
            "connect",
            "qualified64",
        )
    ),
]


def compile_deep(compile_module, out, tile, feedback):
    import os
    from concurrent.futures import ThreadPoolExecutor
    from pathlib import Path

    template = Path(__file__).resolve().parents[1] / "formal"

    def static(name):
        compile_module(out, tile, name, (template / (name + ".lean")).read_text())

    banks = sorted(p.stem.removeprefix("BoomReadBank") for p in tile.glob("BoomReadBank*.lean"))
    if tuple(banks) != BANKS:
        raise ValueError("unexpected private bank set")
    fields = []
    for b in BANKS:
        data = (tile / f"BoomReadBank{b}.lean").read_text()
        fields.extend(json.loads(data.split("-- Ordered results ")[1].splitlines()[0]))
    immediate = [
        n
        for group in (tile / "BoomOutputs.lean").read_text().split("-- Ordered results ")[2:]
        for n in json.loads(group.splitlines()[0])
    ]
    if len(fields) != 17171 or len(immediate) != 119 or set(fields + immediate) != feedback:
        raise ValueError("missing or repeated private feedback slot")
    static("CIRCTLogic")
    static("CIRCTPacket")
    compile_module(out, tile, "CIRCTMap", projections(tile))
    static("CIRCTTerms")
    static("CIRCTRoute")
    workers = min(8, max(1, int(os.getenv("FC_LEAN_JOBS", "4"))))
    results = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:

        def check(item):
            compile_module(out, tile, *item)

        for side, _ in BACKENDS:
            design = graph(tile, side)
            memories = set(design[-1])
            if len(memories.intersection(fields)) != 93 or len(memories.intersection(immediate)) != 3:
                raise ValueError("incorrect private SRAM coverage")
            shapes = geometry(tile)
            jobs = [(f"Link{side}{b}", bank(tile, side, design, "BoomReadBank" + b, shapes)) for b in BANKS]
            list(pool.map(check, sorted(jobs, key=lambda t: -len(t[1]))))
            check(("Coord" + side, mapping(tile, side, BANKS)))
            results[side] = {"banks": len(banks), "fields": len(fields), "memories": 93}
            del design, jobs
        list(pool.map(check, [(f"Bind{s}{i}", bindings(s, i)) for i in range(PARTS) for s, _ in BACKENDS]))
        list(pool.map(check, [("Group" + s, group(tile, s)) for s, _ in BACKENDS]))
    static("CIRCTDeep")
    return results
