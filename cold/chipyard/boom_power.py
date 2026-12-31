"""Reset analysis for two independently powered instances of the closed tile.

Generate local reset lemmas over the *existing* bank functions. Each use
of a local lemma must reduce definitionally to a projection of the complete
transition. The trace with independent RAMs states its remaining correspondence
explicitly. Neither circuit needs a reset override.
"""

from pathlib import Path
import json
import re

_TEMPLATE = Path(__file__).resolve().parents[2] / "formal/BoomPower.lean.in"

# High-to-low fields in the three outgoing FIFO words. A change to any
# offset or output name must fail the full observation proof in Lean.
_ROWS = {
    "a": "opcode param size source address mask data corrupt",
    "c": "opcode param size source address data corrupt",
    "e": "sink",
}
_INNER = ["buffer_1.nodeOut_a_q", "buffer_2.nodeOut_a_q",
          "buffer_1.nodeOut_c_q", "buffer_1.nodeOut_e_q"]


def _get(lo, w, x):
    return f"(BitVec.extractLsb' {lo} {w} {x})"


def _offsets(fields, widths):
    index = {}
    size = 0
    for field in reversed(fields):
        index[field] = size, widths[field]
        size += widths[field]
    return index, size


def _args(text):
    """Split a list of fully parenthesized Lean arguments."""
    depth = start = 0
    for i, c in enumerate(text):
        if c == "(" and not depth:
            start = i
        depth += (c == "(") - (c == ")")
        if c == ")" and not depth:
            yield text[start:i+1]
        elif not depth:
            if c != " ":
                raise ValueError("unexpected reset argument")
    if depth:
        raise ValueError("unfinished reset argument")


def _instantiate(bank, pins, arguments, *, local=False):
    """Generalize the unrelated wires, retaining exact widths and reset."""
    params, symbolic, actual = [], [], []
    rst = None
    for j, ((kind, path, width), arg) in enumerate(zip(pins, _args(arguments), strict=True)):
        if local and arg.endswith((" q.1.1)", " q.2.1)")):
            symbolic.append(arg.replace(" q.1.1)", " a)").replace(" q.2.1)", " b)"))
            continue
        var = f"x{j}"
        params.append(f" ({var} : BitVec {width})")
        symbolic.append(var)
        actual.append(re.sub(r"\b(q|z\.1|z\.2|u)\b",
                             lambda m: {"q": "q.1", "z.1": "q.2.1", "z.2": "i.2.1",
                                        "u": "i.1"}[m[0]], arg))
        if (kind, path, width) == ("inputs", "reset", 1):
            rst = var
    if not rst:
        raise ValueError(f"missing synchronous reset at {bank}")
    head = " (a : Outer) (b : Inner)" if local else ""
    call = " q.1.1.1 q.1.2.1 " if local else " "
    return (head + "".join(params) + f" (h : {rst} = 1)",
            f"({bank}.hw " + " ".join(symbolic) + ")", call + " ".join(actual) + " h")


def generate(ref, layout, modules, banks, producers, count):
    widths = dict(ref.signature["state"])
    outputs = dict(ref.signature["outputs"])
    if len(outputs) != 58 or len(layout) != 7:
        raise ValueError("unexpected BOOM observation layout")
    outer, outer_w = _offsets(layout[0][0], widths)
    inner, inner_w = _offsets(modules[0][1], widths)
    idle = [f"{p}.{suffix}" for p in _INNER
            for suffix in ("deq_ptr_value", "enq_ptr_value", "maybe_full")]
    idle_bits = " ++ ".join(_get(*inner[key], "b") for key in idle)
    payload = [f"auto_buffer_out_{c}_bits_{k}" for c, fields in _ROWS.items() for k in fields.split()]
    pos, size = _offsets(payload, outputs)
    if {k for k in outputs if "_bits_" in k} != pos.keys() or size != 370:
        raise ValueError("unexpected BOOM reset payload")
    ram, fields, initializer = {}, [], []
    for c, names in _ROWS.items():
        name = f"buffer.nodeOut_{c}_q.ram_ext.mem"
        off, width = outer[name]
        word = [f"auto_buffer_out_{c}_bits_{k}" for k in names.split()]
        bits = sum(outputs[n] for n in word)
        if bits * 2 != width:
            raise ValueError(f"unexpected queue depth in {name}")
        ram[name] = _get(pos[word[-1]][0], bits, "p") + f" ++ 0#{bits}"
        fields.append(_get(off + bits, bits, "a"))
    control = []
    for n, (lo, w) in reversed(outer.items()):
        initializer.append(ram.get(n, f"0#{w}"))
        if n not in ram:
            control.append(_get(lo, w, "a"))
    # The two ready outputs and ROB-empty assert. All other nonpayload
    # outputs, including valid, are zero. This prediction is checked below.
    high = {"auto_buffer_out_b_ready", "auto_buffer_out_d_ready",
            "auto_trace_source_out_custom_rob_empty"}
    obs = [_get(*pos[n], "p") if n in pos else f"{int(n in high)}#{w}" for n, w in outputs.items()]
    chunks = [f"""
namespace Power
-- Output ABI {json.dumps(ref.signature["outputs"])}
-- Independently variable fields high to low {json.dumps(payload)}
abbrev Outer := BitVec {outer_w}
abbrev Inner := BitVec {inner_w}
abbrev Payload := BitVec {size}
def idle (b : Inner) : Prop := ({idle_bits}) = 0#{len(idle)}
def empty (a : Outer) : Prop := ({" ++ ".join(control)}) = 0#{len(control)}
def word (a : Outer) : Payload := {" ++ ".join(fields)}
def preload (p : Payload) : Outer := {" ++ ".join(initializer)}
def image (p : Payload) : Observation := ({", ".join(obs)})
"""]
    proofs = []
    for j, ((_, pins), (bank, args)) in enumerate(zip(layout, banks, strict=True)):
        decl, expr, call = _instantiate(bank, pins, args, local=j == 0)
        prop = f"empty {expr} ∧ (idle b → word {expr} = word a)" if not j else f"{expr} = 0"
        simp = ", empty, idle, word" if not j else ""
        chunks.append(f"""theorem reset{j}{decl} :
    {prop} := by
  dsimp only [{bank}.hw{simp}]
  bv_decide
""")
        proofs.append(f"reset{j}{call}")
    producer, args = producers[0]
    decl, expr, call = _instantiate(producer, modules[0][2], args)
    chunks.append(f"""theorem innerReset{decl} :
    idle {expr} := by
  dsimp only [{producer}.hw, idle]
  bv_decide
""")
    # Bind to the actual observation, not a newly translated slice.
    tail = ", ".join("0" for _ in layout[1:])
    chunks.append(f"""def clean (q : State) : Prop :=
  empty q.1.1.1 ∧ q.1.1.2 = ({tail}) ∧ idle q.1.2.1

theorem resetStep (q : State) (i : Drive) (h : resetPin i.1 = 1) :
    clean (native q i).2 ∧ (idle q.1.2.1 → word (native q i).2.1.1.1 = word q.1.1.1) := by
  have buf := {proofs[0]}
  exact ⟨⟨buf.1, { _pairs(proofs[1:]) }, innerReset{call}⟩, buf.2⟩

theorem readEmpty (a : Outer) (h : empty a) :
    BoomOutputs.observeHW a {" ".join("0" for _ in layout[1:])} = image (word a) := by
  dsimp only [empty] at h
  simp only [BoomOutputs.observeHW, BoomOutputs.hw, image, word, Prod.mk.injEq]
  all_goals bv_decide
""")
    # Keep all non-payload pins untouched. A real handshake on any channel
    # must retain every bit of the corresponding message.
    def field(n):
        j = list(outputs).index(n)
        return "o" + ".2" * j + (".1" if j+1 < len(outputs) else "")
    guarded = []
    for n, w in outputs.items():
        if n in pos:
            valid = n.split("_bits_")[0] + "_valid"
            guarded.append(f"(if {field(valid)} = 1 then {field(n)} else 0#{w})")
        else:
            guarded.append(field(n))
    chunks.append(f"""def recover (o : Observation) : Payload :=
  {" ++ ".join(field(n) for n in payload)}

def qualified (o : Observation) : Observation :=
  ({", ".join(guarded)})

theorem recoverImage (p : Payload) : recover (image p) = p := by
  dsimp only [recover, image]
  bv_decide

theorem idleImage (p : Payload) : qualified (image p) = image 0 := by
  simp only [qualified, image, Prod.mk.injEq]
  all_goals bv_decide
""")
    chunks.append(_queue(outer, banks, count))
    return "\n".join(chunks) + _TEMPLATE.read_text()


def _pairs(proofs):
    result = proofs[-1]
    for proof in reversed(proofs[:-1]):
        result = f"pairEq ({proof}) ({result})"
    return result


def _queue(outer, banks, count):
    # On a two-entry queue both rows are live when full. Otherwise at
    # most the head is live. The imported packed RAM numbers rows from
    # the high end. The proof checks this invariant against the update.
    ctrl = [_get(lo, w, "a") for lo, w in outer.values() if w == 1]
    live = []
    for c in _ROWS:
        name = "buffer.nodeOut_" + c + "_q."
        off, size = outer[name + "ram_ext.mem"]
        head, tail, full = [_get(*outer[name + n], "a")
                            for n in ("deq_ptr_value", "enq_ptr_value", "maybe_full")]
        for j in (0, 1):
            start = off + (1 - j) * (size // 2)
            occupied = f"(({head} = {tail} ∧ {full} = 1) ∨ ({head} ≠ {tail} ∧ {head} = {j}))"
            row = _get(start, size // 2, "a")
            live.append(f"({occupied} → {row} = {row.replace(' a)', ' b)')})")

    labels = ", ".join(f"hp{i}" for i in range(len(ctrl)))
    name, args = banks[0]
    return f"""
def controls (a : Outer) := ({", ".join(ctrl)})

def occupiedEqual (a b : Outer) : Prop :=
  controls a = controls b ∧ {" ∧ ".join(live)}

def buffered (q : State) (a : Outer) : State :=
  (((a, q.1.1.2), q.1.2), q.2)

def matched (q r : State) : Prop :=
  occupiedEqual q.1.1.1 r.1.1.1 ∧
  q.1.1.2 = r.1.1.2 ∧ q.1.2 = r.1.2 ∧ q.2 = r.2

theorem readActive (a b : Outer) (q : State) (i : Drive) (h : occupiedEqual a b) :
    qualified (native (buffered q a) i).1 = qualified (native (buffered q b) i).1 := by
  change qualified (BoomOutputs.observeHW a q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1
    q.1.1.2.2.2.2.1 q.1.1.2.2.2.2.2.1 q.1.1.2.2.2.2.2.2) =
    qualified (BoomOutputs.observeHW b q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1
    q.1.1.2.2.2.2.1 q.1.1.2.2.2.2.2.1 q.1.1.2.2.2.2.2.2)
  simp only [occupiedEqual, controls, Prod.mk.injEq] at h
  simp only [qualified, BoomOutputs.observeHW, BoomOutputs.hw, Prod.mk.injEq]
  all_goals bv_decide

noncomputable def push (q : Registers) (u : Valuation) (a : Outer) :=
  {name}.hw{args.replace(" q.1.1)", " a)")}

theorem pushActive (a b : Outer) (q : Registers) (u : Valuation) (h : occupiedEqual a b) :
    occupiedEqual (push q u a) (push q u b) := by
  simp only [occupiedEqual, controls, Prod.mk.injEq] at h
  simp only [occupiedEqual, controls, push, {name}.hw, Prod.mk.injEq]
  bv_decide

theorem rest (a b : Outer) (q : State) (i : Drive) (h : controls a = controls b) :
    (native (buffered q a) i).2.1.1.2 = (native (buffered q b) i).2.1.1.2 ∧
    (native (buffered q a) i).2.1.2 = (native (buffered q b) i).2.1.2 ∧
    (native (buffered q a) i).2.2 = (native (buffered q b) i).2.2 := by
  simp only [controls, Prod.mk.injEq] at h
  rcases h with ⟨{labels}⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [native, step, buffered, updateHW, updatePair, joinBanks, checked] <;> rfl
  · simp only [native, step, buffered, supplyHW, supplyPair, joinBanks, checked, {labels}]
  · simp only [native, step, buffered, advanceHW, advancePair, feedHW, feedPair,
      joinBanks, checked, {labels}, {", ".join("wire" + str(i) for i in range(count))}]
"""
