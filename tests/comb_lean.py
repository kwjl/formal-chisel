"""Check the native hardware graph translator independently of any CPU."""

import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from threading import Event
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))

import comb_proof as hw
import fabric_proof

EDGE = """module Edge(input clk, en, reset, input [7:0] d, output logic [7:0] sum, history);
  always_ff @(posedge clk) begin
    if (reset) sum <= 0;
    else if (en) sum <= sum + d;
    history <= sum;
  end
endmodule
"""
# Exercise the raw MLIR path, including the packed table used by RocketALU.
TABLE = """module {
  hw.module @Table(in %packed : i32, in %n : i2, out lane : i8) {
    %x = hw.bitcast %packed : (i32) -> !hw.array<4xi8>
    %y = hw.array_get %x[%n] : !hw.array<4xi8>, i2
    hw.output %y : i8
  }
}
"""
REG = """module {
  hw.module @Sync(in %clk: !seq.clock, in %en: i1, in %d: i8, in %rst: i1, out y: i8) {
    %x = hw.constant 0 : i8
    %q = seq.compreg.ce %d, %clk, %en reset %rst, %x : i8
    hw.output %q : i8
  }
}
"""


HINTS = """module {
  hw.module @Hints(in %x : i8, in %y : i8, out value : i8) {
    %a = "comb.add"(%x, %y) {sv.namehint = "sum"} : (i8, i8) -> i8
    %b = "comb.sub"(%x, %y) {sv.namehint = "sum"} : (i8, i8) -> i8
    hw.output %a : i8
  }
}
"""

REPLICAS = """module Rep(input [7:0] a0,b0,a1,b1,output [7:0] y0,y1);
  assign y0 = a0+b0;
  assign y1 = a1+b1;
endmodule
"""
ARRAY = """module Row(input clock, en, input [1:0] a,r, input [7:0] d, output [7:0] q);
  reg [7:0] cells[3:0];
  always @(posedge clock) if (en) cells[a] <= d;
  assign q = cells[r];
endmodule
"""
HIER = """module Stage(input clk, input [7:0] d, output logic [7:0] q, output [7:0] inv);
  always_ff @(posedge clk) q <= d;
  assign inv = ~q;
endmodule
module Pair(input clk, input [7:0] d, output [7:0] a, b);
  wire [7:0] x, y;
  Stage left(clk, d + b, x, a);
  Stage right(clk, x, b, y);
endmodule
"""
SPLIT = """module Split(input clk, input [1:0] a,r, input [7:0] d, input [1:0] m, output [7:0] y);
  logic [7:0] planes [3:0];
  always @(posedge clk) if (m[0]) planes[a][3:0] <= d[3:0];
  always @(posedge clk) if (m[1]) planes[a][7:4] <= d[7:4];
  assign y = planes[r];
endmodule
"""
BROADCAST = """module Fanout #(parameter integer N = 2, parameter [N-1:0] mask = '0)
  (input bit gate, output wire [N-1:0][1:0] lanes, output wire active);
  for (genvar k=0; k<N; k++) assign lanes[k] = mask[k] ? 2'd1 : 2'd2;
  assign active = gate;
endmodule
"""
PROBE = """hw.module @Watch(out y: i8) {
  %state = llhd.sig : <i8>
  %v = llhd.prb %state : i8
  hw.output %v : i8
}
"""
MEMORY = """hw.module @Ram(in %clk: !seq.clock, in %a: i1, in %d: i8, in %en: i1, out q: i8) {
  %ram = seq.firmem 0, 1, undefined, undefined : <2 x 8, mask 1>
  %q = seq.firmem.read_port %ram[%a], clock %clk : <2 x 8, mask 1>
  seq.firmem.write_port %ram[%a] = %d, clock %clk enable %en : <2 x 8, mask 1>
  hw.output %q : i8
}
"""
PACKED = """hw.module @Packed(in %v: i128, in %idx: i4, in %d: i8, out out: i128) {
  %x = hw.bitcast %v : (i128) -> !hw.array<16xi8>
  %y = hw.array_inject %x[%idx], %d : !hw.array<16xi8>, i4
  %z = hw.bitcast %y : (!hw.array<16xi8>) -> i128
  hw.output %z : i128
}
"""


def reject(reason, *args, **kwargs):
    try:
        hw.extract(*args, **kwargs)
    except ValueError as exc:
        if reason not in str(exc):
            raise
    else:
        raise AssertionError(f"unexpected translation, expected {reason}")


def shared_lowering():
    """Batching must preserve the ordered declarations of every client."""
    with tempfile.TemporaryDirectory() as tmp, patch.object(
        fabric_proof, "FORMAL", Path(tmp).resolve()
    ):
        folder = Path(tmp)
        (folder / "rep.sv").write_text(REPLICAS)
        (folder / "proof.in").write_text("namespace @namespace@\n@logic@end @namespace@\n")
        view = {"top": "Rep", "slice": True, "function": "repSum", "repeat": 2,
                "inputs": {"a{i}": 8, "b{i}": 8}, "outputs": {"y{i}": 8}}
        other = {"top": "Rep", "slice": True, "function": "right",
                 "inputs": {"b1": 8, "a1": 8}, "outputs": {"y1": 8}}
        a = {"file": "rep.sv", "template": "proof.in", "views": [view]}
        b = dict(a, views=[other])
        with patch.object(fabric_proof, "extract", wraps=hw.extract) as lower:
            result = fabric_proof.module_batch(folder, {"A": a, "B": b})
            assert lower.call_count == 1
        for name, binding in (("A", a), ("B", b)):
            assert result[name] == fabric_proof.module_proof(folder, name, binding)
        # Proof-only mode applies to the named function, even in a
        # shared import. All declarations and bodies must be retained.
        marked = dict(a, views=[dict(view, proof_only=True), other])
        ordinary = fabric_proof.module_proof(folder, "A", dict(a, views=[view, other]))
        code = fabric_proof.module_proof(folder, "A", marked)
        assert code == ordinary.replace("def repSum ", "noncomputable def repSum ")
        assert "noncomputable def repSum " in code and "noncomputable def right " not in code

        # Completion order is independent of the positional Lean contract.
        # B can be consumed while A's first parent is still being imported.
        (folder / "peer.sv").write_text(REPLICAS.replace("module Rep", "module Peer"))
        peer = dict(view, top="Peer", function="peerSum")
        combined = dict(a, views=[view, peer], harness=["peer.sv"])
        standalone = dict(b, views=[dict(other, top="Peer")], harness="peer.sv")
        clients = {"A": combined, "B": standalone}
        expected = fabric_proof.module_batch(folder, clients)
        with patch.object(fabric_proof, "extract", wraps=hw.extract) as lower:
            grouped = fabric_proof.batch_proofs(folder, clients, shared_roots={"Rep", "Peer"})
            assert dict(grouped) == expected
            assert lower.call_count == 1
        # Never merge a probe with its standalone design. A second probe
        # may share the probe import even when a bare top is also present.
        (folder / "twin.sv").write_text(REPLICAS.replace("module Rep", "module Twin"))
        third = dict(peer, top="Twin", function="twinSum")
        roots = dict(clients, C=dict(b, views=[third], harness="twin.sv"))
        expected_roots = fabric_proof.module_batch(folder, roots)
        with patch.object(fabric_proof, "extract", wraps=hw.extract) as lower:
            grouped = fabric_proof.batch_proofs(
                folder, roots, shared_roots={"Rep"}, probe_roots={"Peer", "Twin"}
            )
            assert dict(grouped) == expected_roots
            assert lower.call_count == 2
        try:
            dict(fabric_proof.batch_proofs(
                folder, roots, shared_roots={"Rep"}, probe_roots={"Rep"}
            ))
        except ValueError as err:
            assert "separate roots" in str(err)
        else:
            raise AssertionError("overlapping observed and bare modules accepted")
        release = Event()

        def delayed(sv, top, *args, **opts):
            if top == "Rep" and not release.wait(10):
                raise AssertionError("independent translation did not start")
            return hw.extract(sv, top, *args, **opts)

        with ThreadPoolExecutor(max_workers=2) as pool, patch.object(
            fabric_proof, "extract", side_effect=delayed
        ) as lower:
            stream = fabric_proof.batch_proofs(folder, clients, pool=pool)
            try:
                assert next(stream) == ("B", expected["B"])
            finally:
                release.set()
            assert list(stream) == [("A", expected["A"])]
            assert lower.call_count == 2
            first, second = [call.args[0] for call in lower.call_args_list]
            assert type(first) is bytes and first is second
            assert first == REPLICAS.encode() + b"\n" + (folder / "peer.sv").read_bytes()
        for bad, reason in (
            (dict(view, proof_only="false"), "boolean proof_only"),
            (dict(view, outputs={"y0": 8}), "distinct outputs"),
            (dict(view, inputs={"a0": 8, "a{i}": 8, "b{i}": 8}), "duplicate hardware pin"),
        ):
            try:
                fabric_proof.module_proof(folder, "Bad", dict(a, views=[bad]))
            except ValueError as exc:
                assert reason in str(exc), exc
            else:
                raise AssertionError(f"expected {reason}")
        (folder / "proof.in").write_text("theorem unrelated : True := trivial\n")
        try:
            fabric_proof.module_proof(folder, "Bad", a)
        except ValueError as exc:
            assert "RTL binding" in str(exc)
        else:
            raise AssertionError("accepted a template that drops the hardware")


def routing():
    # Same-width fields on opposite lanes, implicit zero extension of the
    # smaller producer and a genuine dynamic selector outside the contract.
    sv = """
module Leaf(input [3:0] d, output [1:0] y); endmodule
module Buses(input [1:0][3:0] x, input k, output [7:0] y, output z);
  wire [1:0] l,h;
  Leaf low(x[0], l), high(x[1], h);
  assign y = {2'b0,h,2'b0,l};
  assign z = k;
endmodule
"""
    units = {"low": "Leaf", "high": "Leaf"}
    pins = [("low.d", "x/8/0", 4), ("high.d", "x/8/4", 4),
            ("y/8/0", "low.y", 2), ("y/8/4", "high.y", 2),
            ("y/8/2", "#0", 2), ("y/8/6", "#0", 2)]
    opts = ("Buses", {"k": 1}, {"z": 1}, "passHW")
    links = ("routes", units, pins)
    valid = hw.extract(sv, *opts, slice=True, links=links)
    # The command and the shared library must accept the same byte
    # sequences, including a UTF-8 comment and a wiring contract prefix.
    raw = ("// λ\n" + sv).encode()
    for worker in (hw._translate(), None):
        with patch.object(hw, "_translate", return_value=worker):
            assert hw.extract(raw, *opts, slice=True, links=links) == valid
            reject("NUL", raw + b"\0", *opts, slice=True, links=links)
            reject("NUL", sv + "\0", *opts, slice=True)
            reject("NUL", raw, *opts, slice=True, links=("routes", {"a\0": "Leaf"}, pins))
            reject("NUL", raw, *opts[:-1], "truncated\0name", slice=True)
    reject("unexpected module", sv, *opts, slice=True,
           links=("routes", dict(units, high="Other"), pins))
    reject("out of bounds", sv, *opts, slice=True,
           links=("routes", units, [("high.d", "x/8/5", 4)]))
    reject("non-static", sv.replace("x[1]", "x[k]"), *opts, slice=True, links=links)
    reject("multiple origins", sv, *opts, slice=True,
           links=("routes", units, [("y/8/1", "x/8/0", 2)]))
    reject("pin maps require", sv, *opts, links=links)
    forbidden = sv.replace("x[1]", "x[0]")
    bad = hw.extract(forbidden, *opts, slice=True, links=links)
    # Exercise tag/payload separation, the largest supported literal
    # and a differing last field just across a group boundary.
    wide = """module Wide(input k, output z, output [62:0] w);
      assign z = k;
      assign w = 63'h7fffffffffffffff;
    endmodule"""
    spec = ("Wide", {"k": 1}, {"z": 1}, "wideHW")
    same = [("z", "k", 1)] * 32
    maximum = [("w", f"#{2**63 - 1}", 63)]
    def packed(field):
        return hw.extract(wide, *spec, slice=True, links=("wide", {}, same + field))

    full = packed(maximum)
    assert "33 routes, 64 bits each" in full
    high = packed([("w", "#0", 63)])
    assert "33 routes, 64 bits each" in high
    # The first source bit and literal one have the same payload.
    tag = packed([("z", "#1", 1)])
    assert "33 routes, 4 bits each" in tag
    graph = EDGE + EDGE.replace("Edge", "Reference")
    good = hw.extract(graph, "Edge", {}, {}, "nodes", topology="Reference")
    changed = hw.extract(graph.replace("sum + d", "sum - d", 1),
                         "Edge", {}, {}, "nodes", topology="Reference")
    reject("distinct", EDGE, "Edge", {}, {}, "nodes", topology="Edge")
    return valid + good + full, (bad, changed, high, tag)


def literal_views():
    """Keep real constants, order and dependency checks on early Moore views."""
    source = """module Front(input [3:0] d, output [3:0] mask, output [2:0] op, output ready);
  assign ready = 1'b1;
  assign mask = d;
  assign op = 3'h4;
endmodule
module Peer(input flag, output response);
  assign response = 1'b0;
endmodule
"""
    query = ("Front", {}, {"ready": 1, "op": 3}, "frontHW")
    batch = dict(slice=True, views=[("peerHW", {}, {"response": 1}, "Peer"),
                                    ("opcodeHW", {}, {"op": 3}, "Front")])
    reference = hw.extract(source, *query, **batch)
    assert reference == hw.extract(source, *query, module_closure=True, **batch)
    for old, new in (("3'h4", "3'h5"), ("1'b0", "1'b1")):
        changed = source.replace(old, new)
        assert reference != hw.extract(changed, *query, module_closure=True, **batch) == hw.extract(
            changed, *query, **batch)
    for old, new in (("3'h4", "d[2:0]"), ("1'b0", "flag")):
        reject("undeclared slice input", source.replace(old, new), *query,
               module_closure=True, **batch)
    reject("width mismatch", source, "Front", {}, {"op": 4}, "sizeHW",
           slice=True, module_closure=True)
    reject("missing slice signal", source, "Front", {}, {"fake": 1}, "missingHW",
           slice=True, module_closure=True)
    # A consumer with an explicit cut retains the real data path.
    args = (source, "Front", {"d": 4}, {"mask": 4, "op": 3}, "dataHW")
    assert hw.extract(*args, module_closure=True, **batch) == hw.extract(*args, **batch)


def module_closure():
    """The selection is conservative and Slang still reads the real children."""
    child = """module Leaf(input [7:0] d, output [7:0] q);
  assign q = d + 8'd1;
endmodule
"""
    src = """module Root(input [7:0] d, output [7:0] q);
  Mid stage(.d(d), .q(q));
endmodule
module Mid(input [7:0] d, output [7:0] q);
  Leaf data(.d(d), .q(q));
endmodule
""" + REPLICAS + child
    ports = ("Root", {"d": 8}, {"q": 8}, "outputHW")
    normal = hw.extract(src, *ports)
    assert hw.extract(src, *ports, module_closure=True) == normal
    changed = src.replace("d + 8'd1", "d - 8'd1")
    assert normal != hw.extract(changed, *ports, module_closure=True) == hw.extract(changed, *ports)
    reject("cannot import", src.removesuffix(child), *ports, module_closure=True)
    # A macro defined in an otherwise unused module must remain in scope.
    macro = src.replace("assign y0", "`define DELTA 8'd3\n  assign y0").replace("8'd1", "`DELTA")
    assert normal != hw.extract(macro, *ports, module_closure=True) == hw.extract(macro, *ports)
    peer = [("peerHW", {"a0": 8, "b0": 8}, {"y0": 8}, "Rep")]
    assert hw.extract(src, *ports, slice=True, views=peer, module_closure=True) == hw.extract(
        src, *ports, slice=True, views=peer)

    # Compare the selected slice schedule with the full unit on both a
    # reset/enable mux and a procedural loop whose bounds need lowering.
    loop = """module Bits(input [7:0] a, output logic [7:0] b);
  always_comb begin
    for (int i = 0; i < 8; ++i) b[i] = a[7-i];
  end
endmodule
"""
    for unit, top, inputs, outputs in (
        (EDGE, "Edge", {"sum": 8, "reset": 1, "en": 1, "d": 8}, {"sum.next": 8}),
        (loop, "Bits", {"a": 8}, {"b": 8}),
    ):
        args = (REPLICAS + unit, top, inputs, outputs, "selectedHW")
        assert hw.extract(*args, slice=True, module_closure=True) == hw.extract(*args, slice=True)
    reject("undeclared slice input", EDGE, "Edge", {"sum": 8, "reset": 1, "d": 8},
           {"sum.next": 8}, "lostEnable", slice=True, module_closure=True)

    # Both updates sample the same pre-edge register. Preserve every
    # enable dependency and keep the unused sibling out of the selection.
    pair = REPLICAS + """module Guarded(input clk, rst, en, input [7:0] d,
                  output logic [7:0] q, history);
  always_ff @(posedge clk) begin
    if (rst) q <= 0;
    else if (en) q <= q + d;
    if (en) history <= q ^ d;
  end
endmodule
"""
    cuts = {"q": 8, "rst": 1, "en": 1, "d": 8, "history": 8}
    observed = {"q.next": 8, "history.next": 8}
    query = ("Guarded", cuts, observed, "guardedHW")
    reference = hw.extract(pair, *query, slice=True)
    assert reference == hw.extract(pair, *query, slice=True, module_closure=True)
    for changed in (pair.replace("q + d", "q - d"), pair.replace("q ^ d", "q | d")):
        actual = hw.extract(changed, *query, slice=True, module_closure=True)
        assert reference != actual == hw.extract(changed, *query, slice=True)
    reject("undeclared slice register", pair, "Guarded", {k: w for k, w in cuts.items() if k != "q"},
           observed, "lostRegister", slice=True, module_closure=True)


def tests():
    shared_lowering()
    module_closure()
    literal_views()
    # Port order and the order of state elements are specified independently.
    ins = {"reset": 1, "en": 1, "d": 8}
    outs = {"sum": 8, "history": 8}
    state = {"history": 8, "sum": 8}
    edge = (EDGE, "Edge", ins, outs, "edge")
    table = (TABLE, "Table", {"packed": 32, "n": 2}, {"lane": 8}, "tableHW")
    reg = (REG, "Sync", {"en": 1, "d": 8, "rst": 1}, {"y": 8}, "regHW")

    pair = (HIER, "Pair", {"d": 8}, {"a": 8, "b": 8}, "pairStep")
    next_pair = ("Pair", {"right.q": 8, "left.q": 8, "d": 8},
                 {"left.q.next": 8, "right.q.next": 8}, "pairHW")
    second = HIER.replace("Pair(input clk,", "Pair(input clk, clk2,").replace(
        "right(clk,", "right(clk2,")
    for circuit in (second, HIER.replace("right(clk,", "right(~clk,")):
        reject("single direct clock", circuit, *next_pair, slice=True)
    reject("undeclared slice register", HIER, "Pair", {"d": 8}, next_pair[2],
           "missing", slice=True)
    mem = (MEMORY, "Ram", {"a": 1, "d": 8, "en": 1}, {"q": 8}, "ramStep")
    packed = (PACKED, "Packed", {"v": 128, "idx": 4, "d": 8}, {"out": 128}, "packedHW")

    split = (
        SPLIT,
        "Split",
        {"a": 2, "r": 2, "d": 8, "m": 2, "watchIndex": 2, "otherRow0": 8},
        {"y": 8},
        "splitStep",
    )

    # A single Slang compilation may host unrelated full transitions. The
    # watched row must not change the state layout of either plain peer.
    group = [("splitStep", split[2], split[3], "Split", {"planes": 8}, "watch"),
             ("pairStep", pair[2], pair[3], "Pair", {"right.q": 8, "left.q": 8}, "plain")]
    joined = (EDGE + SPLIT + HIER, *edge[1:])
    grouped = hw.extract(*joined, state=state, transitions=group)
    assert grouped == hw.extract(*joined, state=state, transitions=group, module_closure=True)
    assert grouped == (hw.extract(*edge, state=state)
                       + hw.extract(*split, state={"planes": 8}, watch_row=True)
                       + hw.extract(*pair, state=group[1][4]))
    reject("interface", *joined, state=state,
           transitions=[group[0], (*group[1][:4], {"missing": 8}, "plain")])
    reject("duplicate label", *joined, state=state, transitions=[group[0], group[0]])
    reject("complete transition", *joined, transitions=group)

    def broadcast():
        return hw.extract(BROADCAST, "Fanout", {}, {"lanes": 6}, "fanoutHW",
                          constants=True, parameters={"N": 3, "mask": "3'h7"})

    reject("not constant", BROADCAST, "Fanout", {}, {"active": 1}, "bad", constants=True)
    reject("uniform constant", BROADCAST, "Fanout", {}, {"lanes": 4}, "bad",
           constants=True, parameters={"mask": "2'h1"})
    reject("invalid constant output", BROADCAST, "Fanout", {}, {"missing": 1}, "bad", constants=True)

    # An LLHD process boundary must be an explicit, unique input cut.
    watch = ("Watch", {"state": 8}, {"y": 8}, "watchHW")
    reject("dependency llhd.prb", PROBE, "Watch", {}, {"y": 8}, "bad", mlir=True, slice=True)
    reject("invalid slice port", PROBE, "Watch", {"state.next": 8}, {"y": 8}, "bad",
           mlir=True, slice=True)
    duplicate = PROBE.replace("  hw.output", "  %v2 = llhd.prb %state : i8\n  hw.output")
    reject("ambiguous LLHD probe", duplicate, *watch, mlir=True, slice=True)
    # Shared name indices retain ambiguity, including on later views.
    # Unselected ambiguous names must not poison an otherwise valid view.
    ports = {"x": 8, "y": 8}
    valid = (HINTS, "Hints", ports, {"value": 8}, "hintValue")
    reject("ambiguous slice signal sum", *valid, slice=True, mlir=True,
           views=[("hintSum", ports, {"sum": 8})])
    reject("undeclared slice input", *valid, slice=True, mlir=True,
           views=[("missingY", {"x": 8}, {"value": 8})])
    first = ("Rep", {"a0": 8, "b0": 8}, {"y0": 8}, "repSum")
    peers = [("repSum", {"a1": 8, "b1": 8}, {"y1": 8})]
    row = ("Row", {"en": 1, "a": 2, "r": 2, "d": 8}, {"q": 8}, "rowStep")
    reject("require --slice", REPLICAS, *first, views=peers)
    reject("unequal hardware replicas", REPLICAS.replace("a1+b1", "a1-b1"),
           *first, slice=True, views=peers)
    reject("undeclared slice input", REPLICAS, "Rep", {"a0": 8}, {"y0": 8},
           "missing", slice=True)
    reject("indexed array", *packed, mlir=True, indexed_arrays=True)

    def graph(_):
        return (
            broadcast()
            + hw.extract(*valid, mlir=True, slice=True)
            + hw.extract(PROBE, *watch, mlir=True, slice=True)
            + hw.extract(REPLICAS, *first, slice=True, views=peers)
            + hw.extract(ARRAY, *row, state={"cells": 32}, array_registers=True,
                         indexed_arrays=True)
            + hw.extract(*edge, state=state)
            + hw.extract(*table, mlir=True)
            + hw.extract(*reg, state={"q": 8}, mlir=True)
            + hw.extract(*pair, state={"right.q": 8, "left.q": 8})
            + hw.extract(HIER, *next_pair, slice=True)
            + hw.extract(*mem, state={"ram": 16}, mlir=True)
            + hw.extract(*packed, mlir=True)
            + hw.extract(*split, state={"planes": 8}, watch_row=True)
        )

    # Exercise the CLI even when the shared library was provisioned.
    with patch.object(hw, "_translate", return_value=None):
        reference = graph(0)
    with ThreadPoolExecutor(max_workers=4) as pool:
        assert all(source == reference for source in pool.map(graph, range(12)))
    reject("interface", *pair, state={"right.q": 8, "missing.q": 8})
    # A live traversal may omit dead lets from Lean, but every unconsumed
    # child result must still pass the hardware graph and operator checks.
    unused = """module Child(input [7:0] x, y, output [7:0] z, extra);
      assign z = x + y; assign extra = x / y;
    endmodule
    module Top(input [7:0] x, y, output [7:0] z);
      Child c(.x(x), .y(y), .z(z), .extra());
    endmodule"""
    reject("unsupported operation comb.divu", unused, "Top", {"x": 8, "y": 8}, {"z": 8},
           "dead", live=True)
    reject("no split RAM", *edge, state=state, watch_row=True)
    reject(
        "overlapping",
        SPLIT.replace("planes[a][7:4]", "planes[a][3:0]"),
        *split[1:],
        state={"planes": 8},
        watch_row=True,
    )
    reject("latency", MEMORY.replace("0, 1,", "1, 1,"), *mem[1:], state={"ram": 16}, mlir=True)
    reject("latency", MEMORY.replace("undefined, undefined", "new, undefined"),
           *mem[1:], state={"ram": 16}, mlir=True)
    write = next(line for line in MEMORY.splitlines() if "write_port" in line)
    reject("single unmasked", MEMORY.replace(write, write + "\n" + write),
           *mem[1:], state={"ram": 16}, mlir=True)
    reject("--transition", *edge)
    reject("interface", *edge, state={"history": 7, "sum": 8})
    reject("interface", EDGE, "Edge", ins, {"sum": 8}, "edge", state=state)
    reject("invalid Lean", EDGE, "Edge", ins, outs, "bad\nidentifier", state=state)
    reject("unexpected top", TABLE, "Wrong", *table[2:], mlir=True)
    reject(
        "power-of-two",
        TABLE.replace("i32", "i24").replace("4xi8", "3xi8"),
        "Table",
        {"packed": 24, "n": 2},
        table[3],
        "bad",
        mlir=True,
    )
    reject(
        "cyclic",
        """hw.module @Loop(in %x: i8, out y: i8) {
             %y = comb.add %z, %x : i8
             %z = comb.and %x, %y : i8
             hw.output %y : i8
           }""",
        "Loop",
        {"x": 8},
        {"y": 8},
        "cycle",
        mlir=True,
    )
    reject(
        "unsupported operation",
        "module D(input [7:0] x, y, output [7:0] z); assign z = x/y; endmodule",
        "D",
        {"x": 8, "y": 8},
        {"z": 8},
        "unsupported",
    )
    reject(
        "at most one clock",
        REG.replace("in %clk:", "in %extra: !seq.clock, in %clk:"),
        *reg[1:],
        state={"q": 8},
        mlir=True,
    )
    reject(
        "asynchronous reset",
        REG.replace(
            "seq.compreg.ce %d, %clk, %en reset", "seq.firreg %d clock %clk reset async"
        ),
        *reg[1:],
        state={"q": 8},
        mlir=True,
    )
    maps, mutations = routing()
    code = (
        "import Std\n"
        + maps
        + reference
        + """
example (a b : BitVec 8) : hintValue a b = a + b := rfl
example (a b : BitVec 8) : repSum a b = a + b := rfl

example (en : BitVec 1) (a r k : BitVec 2) (d : BitVec 8) (cells : BitVec 2 → BitVec 8) :
    (rowStep en a r d cells).1 = cells r ∧
    (rowStep en a r d cells).2 k = (if en = 1 ∧ k = a then d else cells k) := by
  have h : en = 0 ∨ en = 1 := by bv_decide
  rcases h with h | h <;> simp [rowStep, h]

example (v : BitVec 8) : watchHW v = v := rfl
example : fanoutHW = 21#6 := by decide

example (d right left : BitVec 8) :
    pairStep d right left = (~~~left, right, left, d + right) := by
  simp only [pairStep, Prod.mk.injEq]
  bv_decide

example (d right left : BitVec 8) :
    pairHW right left d = ((pairStep d right left).2.2.2, (pairStep d right left).2.2.1) := by
  simp only [pairHW, pairStep, Prod.mk.injEq]

example (a en : BitVec 1) (d hi lo : BitVec 8) :
    ramStep a d en (hi ++ lo) =
      (if a = 1 then hi else lo,
       if en = 0 then hi ++ lo else if a = 1 then d ++ lo else hi ++ d) := by
  simp only [ramStep, Prod.mk.injEq]
  bv_decide

example (a r watch m : BitVec 2) (d other old : BitVec 8) :
    splitStep a r d m watch other old =
      (if r = watch then old else other,
       (if a = watch ∧ m.getLsbD 1 then d.extractLsb' 4 4 else old.extractLsb' 4 4) ++
       (if a = watch ∧ m.getLsbD 0 then d.extractLsb' 0 4 else old.extractLsb' 0 4)) := by
  simp only [splitStep, Prod.mk.injEq]
  bv_decide

example (v : BitVec 128) (i : BitVec 4) (d : BitVec 8) :
    (packedHW v i d >>> (i ++ 0#3)).setWidth 8 = d := by
  unfold packedHW
  bv_decide

example (rst en : BitVec 1) (d h s : BitVec 8) :
    edge rst en d h s = (s,h,s,if rst = 1 then 0 else if en = 1 then s+d else s) := by
  simp only [edge, Prod.mk.injEq, true_and]
  bv_decide

example (x : BitVec 32) (n : BitVec 2) :
    tableHW x n = (x >>> (n ++ 0#3)).setWidth 8 := by
  unfold tableHW
  bv_decide

example (rst en : BitVec 1) (d q : BitVec 8) :
    regHW en d rst q = (q,if rst = 1 then 0 else if en = 1 then d else q) := by
  simp only [regHW, Prod.mk.injEq, true_and]
  bv_decide
"""
    )
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "Circuit.lean"
        path.write_text(code)
        local = ROOT / ".tools/lean/bin/lean"
        lean = os.getenv("LEAN") or (str(local) if local.exists() else "lean")
        subprocess.run([lean, "-DwarningAsError=true", path], check=True, timeout=60)
        for mutant in mutations:
            path.write_text(mutant)
            proc = subprocess.run([lean, path], capture_output=True, text=True, timeout=60, check=False)
            assert proc.returncode == 1 and "type mismatch" in proc.stdout, proc.stdout


if __name__ == "__main__":
    tests()
    print(
        "PASS native CIRCT-to-Lean HW graph, hierarchy, packed arrays, memory and transitions"
    )
