#!/usr/bin/env python3
"""Direct MLIR integration checks. Requires the prepared cold-build tools."""

import json
import os
import struct
import subprocess
import tempfile
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FC = ROOT / "target/release/fc"
BUILDER = ROOT / ".tools/cold/direct"


def build(directory, *options, env=None):
    subprocess.run([FC, "cold", "--out", directory, *options], cwd=ROOT, env=env, check=True)
    return json.loads((directory / "metrics.json").read_text())


def check_sharing(root):
    """Small binary Chisel fixtures exercise the fast path and its guards."""

    def word(n):
        return struct.pack(">i", n)

    def blob(data):
        return word(len(data)) + data

    def module(name, typ, body):
        return b"\x01" + blob(name) + word(1) + blob(b"i") + b"\0" + typ + blob(body)

    def instance(name, target, async_reset=False):
        source = b"\x01" + blob(b"i")
        if async_reset:
            source = b"\x08" + blob(b"asAsyncReset") + word(1) + source + word(0)

        return b"\x04" + blob(name) + blob(target) + b"\x06\x02\x01" + blob(name) + blob(b"i") + source

    uint = b"\x01" + word(1)
    for label, typ, second, annotations, expected in (
        ("equal", uint, b"", [], 1),
        ("different", uint, b"\x0e", [], 0),
        ("inferred", b"\x01" + word(-1), b"", [], 0),
        ("async", b"\x05", b"", [], 0),
        # The leaves have the same abstract Reset port. Only the right-hand
        # instance receives an asynchronous reset from a primitive in Root.
        ("mixed", b"\x04", b"", [], 0),
        ("annotated", uint, b"", [{"class": "firrtl.passes.InlineAnnotation", "target": "~Root|Leaf"}], 0),
    ):
        directory = root / label
        directory.mkdir()
        events = directory / "fixture.fcb"
        events.write_bytes(
            b"FCB1"
            + blob(b"Root")
            + blob(json.dumps(annotations).encode())
            + word(3)
            + module(b"Leaf", typ, b"")
            + module(b"Duplicate", typ, second)
            + module(
                b"Root",
                typ if typ == b"\x05" else uint,
                instance(b"left", b"Leaf") + instance(b"right", b"Duplicate", label == "mixed"),
            )
        )
        result = subprocess.run(
            [BUILDER, events, "fast"], cwd=directory, capture_output=True, timeout=10, check=False
        )
        if result.returncode or json.loads(result.stdout)["shared_modules"] != expected:
            raise SystemExit(f"Unexpected sharing for {label}: {result.stdout!r} {result.stderr!r}")

    # A parent may differ in the symbol of an already interned child. A
    # similarly spelled string in another expression must remain literal.
    for label, change_leaf, change_parent, annotated, expected in (
        ("parent", False, False, False, 2),
        ("different_child", True, False, False, 0),
        ("different_parent", False, True, False, 1),
        ("annotated_parent", False, False, True, 1),
    ):
        directory = root / label
        directory.mkdir()
        events = directory / "hierarchy.fcb"
        annotations = (
            [{"class": "firrtl.passes.InlineAnnotation", "target": "~Root|Parent"}] if annotated else []
        )
        # Exercise nested statement counts before the instance.
        conditional = b"\x08\x01" + blob(b"i") + word(1) + b"\x0e" + word(0)
        events.write_bytes(
            b"FCB1"
            + blob(b"Root")
            + blob(json.dumps(annotations).encode())
            + word(5)
            + module(b"Leaf", uint, b"")
            + module(b"Leaf_10", uint, b"\x0e" if change_leaf else b"")
            + module(b"Parent", uint, conditional + instance(b"x", b"Leaf"))
            + module(
                b"Other", uint, conditional + instance(b"x", b"Leaf_10") + (b"\x0e" if change_parent else b"")
            )
            + module(b"Root", uint, instance(b"left", b"Parent") + instance(b"right", b"Other"))
        )
        result = subprocess.run(
            [BUILDER, events, "fast"], cwd=directory, capture_output=True, timeout=10, check=True
        )
        if json.loads(result.stdout)["shared_modules"] != expected:
            raise SystemExit(f"Unexpected sharing for {label}: {result.stdout!r}")

    # One unknown width flows through a module port and a conditional wire.
    # Both arms constrain it, and connecting to a smaller output requires
    # implicit truncation after inference, including for signed integers.
    def ref(name):
        return b"\x01" + blob(name)

    def connect(dest, src):
        return b"\x06" + dest + src

    for typ in (b"\x01", b"\x02"):
        events = root / "narrow.fcb"
        child = (
            b"\x01" + blob(b"Channel") + word(2)
            + blob(b"x") + b"\0" + typ + word(-1)
            + blob(b"z") + b"\1" + typ + word(-1)
            + blob(connect(ref(b"z"), ref(b"x")))
        )
        body = (
            b"\x04" + blob(b"child") + blob(b"Channel")
            + connect(b"\x02" + ref(b"child") + blob(b"x"), ref(b"wide"))
            + ref(b"tmp") + typ + word(-1)
            + connect(ref(b"tmp"), ref(b"small"))
            + b"\x08" + ref(b"sel") + word(1)
            + connect(ref(b"tmp"), b"\x02" + ref(b"child") + blob(b"z")) + word(0)
            + connect(ref(b"out"), ref(b"tmp"))
        )
        top = (
            b"\x01" + blob(b"Narrow") + word(4)
            + blob(b"wide") + b"\0" + typ + word(19)
            + blob(b"small") + b"\0" + typ + word(3)
            + blob(b"sel") + b"\0" + uint
            + blob(b"out") + b"\1" + typ + word(7)
            + blob(body)
        )
        events.write_bytes(b"FCB1" + blob(b"Narrow") + blob(b"[]") + word(2) + child + top)
        outputs = []
        for profile in ("fast", "release"):
            work = root / f"narrow-{typ[0]}-{profile}"
            work.mkdir()
            run = subprocess.run([BUILDER, events, profile, "--timing"], cwd=work,
                                 check=True, capture_output=True, timeout=10)
            if profile == "fast" and (b"direct::WidthSlice" not in run.stderr or b"InferWidths" in run.stderr):
                raise SystemExit("Width test failed to exercise sparse inference")
            outputs.append({f.name: f.read_bytes() for f in work.iterdir()})
        if outputs[0] != outputs[1] or b"[18:0]" not in outputs[0].get("Channel.sv", b""):
            raise SystemExit("Width inference changed ports or truncation at a conditional join")

    # A mux whose result width is known can still constrain its selector.
    # Unsized literal widths also require resizing the backing integer, so
    # the fast pipeline must delegate this case to the full stock solver.
    three = b"\x01" + word(3)
    ports = (blob(b"x") + b"\0" + three + blob(b"y") + b"\0" + three + blob(b"z") + b"\1" + three)
    selector = (
        ref(b"w") + b"\x01" + word(-1)
        + connect(ref(b"w"), ref(b"x"))
        + connect(ref(b"z"), b"\x07" + ref(b"w") + ref(b"x") + ref(b"y"))
    )
    literal = connect(ref(b"z"), b"\x05" + word(-1) + blob(b"4"))
    for label, body in (("selector", selector), ("literal", literal)):
        events = root / f"{label}.fcb"
        top = b"\x01" + blob(b"Probe") + word(3) + ports + blob(body)
        events.write_bytes(b"FCB1" + blob(b"Probe") + blob(b"[]") + word(1) + top)
        outputs = []
        for profile in ("fast", "release"):
            work = root / f"{label}-{profile}"
            work.mkdir()
            run = subprocess.run([BUILDER, events, profile, "--timing"], cwd=work,
                                 capture_output=True, timeout=10)
            if label == "selector":
                if run.returncode != 1 or b"cannot satisfy all width requirements" not in run.stderr:
                    raise SystemExit(f"{profile} lost the selector width constraint")
            elif run.returncode or b"InferWidths" not in run.stderr:
                raise SystemExit(f"{profile} failed to invoke stock inference for an unsized literal")
            outputs.append({f.name: f.read_bytes() for f in work.iterdir()})
        if outputs[0] != outputs[1]:
            raise SystemExit(f"Width fallback changed {label} output")

    # A failed width inference must join the workers interning aggregate names
    # and propagate CIRCT's diagnostic without emitting a partial design.
    directory = root / "inference-failure"
    directory.mkdir()
    events = directory / "width.fcb"
    vector = b"\x07" + word(1024) + b"\x01" + word(-1)
    lanes = b"\x01" + blob(b"lanes")
    body = lanes + vector + b"\x06" + lanes + lanes
    events.write_bytes(
        b"FCB1" + blob(b"Root") + blob(b"[]") + word(1) + module(b"Root", uint, body)
    )
    for profile in ("fast", "release"):
        run = subprocess.run([BUILDER, events, profile], cwd=directory, capture_output=True, timeout=10)
        if run.returncode != 1 or b"uninferred width" not in run.stderr or list(directory.glob("*.sv")):
            raise SystemExit(f"{profile} failed to diagnose an unresolved vector width: {run!r}")


def check_separate_always(root):
    """Integrated BOOM uses one procedure per register during linked import."""
    source = root / "Shift.scala"
    source.write_text("""import chisel3._
class Shift extends Module {
  val x = IO(Input(UInt(32.W)))
  val y = IO(Output(UInt(32.W)))
  val first = RegNext(x)
  val second = RegNext(first)
  y := second
}
""")
    events = root / "shift.fcb"
    subprocess.run([BUILDER.parent / "chisel", "--generate", events, "Shift", source], check=True)
    for separate in (False, True):
        outputs = []
        args = ["--separate-always"] if separate else []
        for profile in ("fast", "release"):
            work = root / f"shift-{profile}-{separate}"
            work.mkdir()
            subprocess.run([BUILDER, events, profile, *args, "--timing"], cwd=work,
                           check=True, capture_output=True, timeout=10)
            outputs.append((work / "Shift.sv").read_bytes())
        if outputs[0] != outputs[1] or outputs[0].count(b"always @(posedge clock)") != 1 + separate:
            raise SystemExit("Unexpected clocked register grouping or mismatched release RTL")


def check_propagation(root):
    """Require the fast solver to preserve the stock RTL across module boundaries."""
    # A common value is reached via a wire, a child output and an expression.
    # The other bindings disagree or depend on an input and must stay dynamic.
    shared = """import chisel3._

class Sink extends Module {
  val common = IO(Input(UInt(4.W)))
  val mixed = IO(Input(UInt(4.W)))
  val different = IO(Input(UInt(4.W)))
  val data = IO(Input(UInt(4.W)))
  val y = IO(Output(UInt(4.W)))
  val bypass = Wire(UInt(4.W))
  bypass := common
  val q = RegNext(data)
  y := Mux(mixed === q, bypass, data ^ different)
}

class Source extends Module {
  val x = IO(Input(UInt(4.W)))
  val y = IO(Output(UInt(4.W)))
  y := x + 1.U
}

class Shared extends Module {
  val a = IO(Input(UInt(4.W)))
  val b = IO(Input(UInt(4.W)))
  val x = IO(Output(UInt(4.W)))
  val y = IO(Output(UInt(4.W)))
  val source = Module(new Source)
  source.x := 2.U(4.W)
  val left = Module(new Sink)
  val right = Module(new Sink)
  left.data := a
  right.data := b
  left.mixed := 1.U(4.W)
  right.mixed := a
  left.common := source.y
  right.common := 3.U(4.W)
  left.different := 9.U(4.W)
  right.different := 7.U(4.W)
  x := left.y
  y := right.y
}
"""
    # Signed extension must be left to CIRCT. Writes of a constant do not
    # imply a constant memory read, even when the address ports are identical.
    widths = """import chisel3._

class Extend extends Module {
  val q = IO(Input(SInt(6.W)))
  val addr = IO(Input(UInt(3.W)))
  val e = IO(Input(Bool()))
  val value = IO(Output(SInt(6.W)))
  val mem = Mem(8, SInt(6.W))
  when(e) { mem(addr) := q }
  value := Mux(e, q, mem(addr))
}
class Data extends Module {
  val a = IO(Input(UInt(3.W)))
  val z = IO(Input(Bool()))
  val y = IO(Output(SInt(6.W)))
  val store = Module(new Extend)
  store.q := (-2).S(3.W)
  store.addr := a
  store.e := z
  y := store.value
}
"""
    # All three leaves have the same operation count and port count. The
    # first two differ only in a local name, which blocks early FCB sharing.
    # CIRCT must still merge them, while keeping the subtraction separate.
    leaves = "".join(
        f"""
class {name} extends Module {{
  val i = IO(Input(UInt(8.W)))
  val y = IO(Output(UInt(8.W)))
  val {wire} = Wire(UInt(8.W))
  {wire} := i {op} 1.U
  y := {wire}
}}
"""
        for name, wire, op in (("Sum", "a", "+"), ("SumAlias", "alias", "+"), ("Difference", "a", "-"))
    )
    prepare = "import chisel3._\n" + leaves + """
class Prepare extends Module {
  val x = IO(Input(Vec(3, UInt(8.W))))
  val y = IO(Output(Vec(3, UInt(8.W))))
  val sum = Module(new Sum)
  val renamed = Module(new SumAlias)
  val sub = Module(new Difference)
  val lanes = Wire(Vec(3, UInt(8.W)))
  sum.i := x(0)
  renamed.i := x(1)
  sub.i := x(2)
  lanes(0) := sum.y
  lanes(1) := renamed.y
  lanes(2) := sub.y
  y := RegNext(lanes)
}
"""
    # A late source cannot replace a wire at an earlier use. Preserve
    # annotations and last-connect priority while forwarding simple aliases.
    aliases = """import chisel3._

class AliasSource extends Module {
  val i = IO(Input(UInt(8.W)))
  val y = IO(Output(UInt(8.W)))
  y := i + 1.U
}
class Aliases extends Module {
  val x = IO(Input(UInt(8.W)))
  val select = IO(Input(Bool()))
  val y = IO(Output(UInt(8.W)))
  val inputAlias = Wire(UInt(8.W))
  inputAlias := x
  val late = Wire(UInt(8.W))
  val saved = RegNext(late)
  val source = Module(new AliasSource)
  source.i := inputAlias
  late := source.y
  val kept = Wire(UInt(8.W))
  kept := saved
  dontTouch(kept)
  val selected = Wire(UInt(8.W))
  selected := kept
  when(select) { selected := source.y }
  y := selected
}
"""
    # A live subtree can use an output as internal storage even when its
    # parent never reads that port. A separate instance survives only via
    # a preserved register. Exercise both kinds of roots and a dead sibling.
    liveness = """import chisel3._
class Fanout extends Module {
  val i = IO(Input(UInt(8.W)))
  val extra = IO(Input(UInt(8.W)))
  val y = IO(Output(UInt(8.W)))
  val discard = IO(Output(UInt(8.W)))
  val temporary = IO(Output(UInt(8.W)))
  temporary := i ^ 7.U
  y := RegNext(temporary)
  discard := extra + 1.U
}
class Observer extends Module {
  val i = IO(Input(UInt(8.W)))
  val y = IO(Output(UInt(8.W)))
  val witness = RegNext(i)
  dontTouch(witness)
  y := i + 2.U
}
class Liveness extends Module {
  val i = IO(Input(UInt(8.W)))
  val y = IO(Output(UInt(8.W)))
  val live = Module(new Fanout)
  live.i := i
  live.extra := i
  val unused = Module(new Fanout)
  unused.i := i
  unused.extra := i
  val watched = Module(new Observer)
  watched.i := live.y
  y := live.y
}
"""
    for top, source in (
        ("Liveness", liveness),
        ("Shared", shared),
        ("Data", widths),
        ("Prepare", prepare),
        ("Aliases", aliases),
    ):
        scala = root / (top + ".scala")
        scala.write_text(source)
        events = root / (top + ".fcb")
        subprocess.run(
            [BUILDER.parent / "chisel", "--generate", events, top, scala],
            cwd=root,
            check=True,
        )
        outputs = {}
        for profile in ("fast", "release"):
            directory = root / (top + "-" + profile)
            directory.mkdir()
            run = subprocess.run(
                [BUILDER, events, profile, "--timing"],
                cwd=directory,
                check=True,
                capture_output=True,
                timeout=10,
            )
            if (b"direct::IMDeadCodeElim" in run.stderr) != (profile == "fast"):
                raise SystemExit(f"Unexpected dead code elimination pass for {profile}")
            if top == "Shared" and profile == "fast" and json.loads(run.stdout)["shared_modules"] != 1:
                raise SystemExit("Constant propagation fixture failed to share its sinks")
            if top == "Prepare" and profile == "fast" and json.loads(run.stdout)["shared_modules"] != 0:
                raise SystemExit("Deduplication fixture did not reach the CIRCT pass unmerged")
            outputs[profile] = {f.name: f.read_bytes() for f in directory.glob("*.sv")}
        if top + ".sv" not in outputs["fast"] or outputs["fast"] != outputs["release"]:
            raise SystemExit(f"Fast pipeline changed {top} RTL")
        if top == "Liveness":
            rtl = outputs["fast"]
            if (
                b"witness" not in rtl.get("Observer.sv", b"")
                or b"unused" in rtl["Liveness.sv"]
                or any(port in rtl["Fanout.sv"] for port in (b"extra", b"temporary", b"discard"))
            ):
                raise SystemExit("DCE changed an annotated root or retained unused instances or ports")
        if top == "Prepare" and set(outputs["fast"]) != {"Prepare.sv", "Sum.sv", "Difference.sv"}:
            raise SystemExit("Deduplication merged the wrong modules")
        if top == "Aliases" and b"kept" not in outputs["fast"]["Aliases.sv"]:
            raise SystemExit("Wire forwarding removed a preserved alias")
        if top == "Shared":
            sink = outputs["fast"]["Sink.sv"]
            if b"common" in sink or b"mixed" not in sink or b"different" not in sink:
                raise SystemExit("Failed to distinguish uniform, dynamic and conflicting sources")
            # A preserved port must remain even when its value is known at all sites.
            scala.write_text(source.replace("bypass := common", "bypass := dontTouch(common)"))
            subprocess.run(
                [BUILDER.parent / "chisel", "--generate", events, top, scala],
                cwd=root,
                check=True,
            )
            raw = events.read_bytes()
            for target in (b"~Shared|Sink>common", b"~Shared|Sink_1>common"):
                if target not in raw:
                    raise SystemExit(f"Missing dontTouch annotation for {target!r}")
            kept = root / "kept"
            kept.mkdir()
            subprocess.run([BUILDER, events, "fast"], cwd=kept, check=True, capture_output=True, timeout=10)
            if b"common" not in (kept / "Sink.sv").read_bytes():
                raise SystemExit("Constant propagation removed a preserved port")


def check_feedback(root):
    """Check paths through distinct instances of the same nested modules and memory aliases."""
    template = """import chisel3._

class Relay extends Module {
  val i = IO(Input(UInt(3.W)))
  val y = IO(Output(UInt(3.W)))
  y := i ^ 3.U
}

class Bridge extends Module {
  val i = IO(Input(UInt(3.W)))
  val y = IO(Output(UInt(3.W)))
  val relay = Module(new Relay)
  relay.i := i
  y := relay.y
}

class Feedback extends Module {
  val a = IO(Input(UInt(3.W)))
  val y = IO(Output(UInt(3.W)))
"""
    hierarchy = """
  val left = Module(new Bridge)
  val right = Module(new Bridge)
  left.i := right.y
  right.i := left.y ^ a
  y := left.y
"""
    memory = """
  val index = Wire(UInt(3.W))
  val ram = Mem(8, UInt(3.W))
  ram(a) := 1.U
  index := ram(index) ^ a
  y := index
"""
    combined = memory.replace(
        "index := ram(index) ^ a",
        "val bridge = Module(new Bridge)\n  bridge.i := ram(index)\n  index := bridge.y",
    )
    alias = hierarchy.replace(
        "left.i := right.y", "val link = Wire(UInt(3.W))\n  link := right.y\n  left.i := link"
    )
    # The local graph is built before any child paths are available. A
    # single parent can depend on summaries from several different depths.
    uneven = hierarchy.replace("right = Module(new Bridge)", "right = Module(new Relay)")
    for label, body, cycle in (
        ("instances", hierarchy, True),
        ("uneven", uneven, True),
        ("uneven_state", uneven.replace("left.i := right.y", "left.i := RegNext(right.y)"), False),
        ("alias", alias, True),
        ("unused", hierarchy.replace("y := left.y", "y := a"), True),
        ("registered", hierarchy.replace("left.i := right.y", "left.i := RegNext(right.y)"), False),
        ("asynchronous", memory, True),
        ("synchronous", memory.replace("Mem(", "SyncReadMem("), False),
        ("crossing", combined, True),
    ):
        work = root / label
        work.mkdir()
        source = work / "Feedback.scala"
        source.write_text(template + body + "}\n")
        events = work / "feedback.fcb"
        subprocess.run(
            [BUILDER.parent / "chisel", "--generate", events, "Feedback", source], cwd=work, check=True
        )
        for profile in ("fast", "release"):
            result = subprocess.run(
                [BUILDER, events, profile, "--timing"], cwd=work, capture_output=True, timeout=10, check=False
            )
            if cycle:
                if result.returncode != 1 or b"combinational cycle" not in result.stderr:
                    raise SystemExit(f"{profile} failed to diagnose {label} feedback")
            elif result.returncode:
                raise SystemExit(f"{profile} rejected legal {label} feedback: {result.stderr!r}")
            elif profile == "fast" and (
                b"CheckScalarLoops" not in result.stderr or b"CheckCombLoops" in result.stderr
            ):
                raise SystemExit(f"{label} feedback bypassed the scalar checker")


def check_sv(root):
    """Exercise the optional in-process CIRCT verifier used for linked SoCs."""
    checker = BUILDER.with_name("check-sv")
    if not checker.is_file():
        return
    (root / "definitions.sv").write_text("""`ifdef SYNTHESIS
`define SOURCE Source
`endif
module Source(output logic q);
  assign q = 1'b1;
endmodule
""")
    (root / "linked.sv").write_text("""module Linked(output logic q);
  `SOURCE src(.q(q));
endmodule
""")
    (root / "bad.sv").write_text("module Bad; Unknown child(); endmodule\n")
    # Such names must remain literal files even when the simple file
    # list would otherwise take the direct Slang loading path.
    (root / "--ignore-unknown-modules").write_text("module Extra; endmodule\n")
    (root / "wild*.sv").write_text("module Wild; endmodule\n")
    (root / "wildOther.sv").write_text("broken\n")
    # Slang accepts this class, but the pinned Moore importer rejects its
    # constraint block. A parse-only or lint-only check would miss this.
    (root / "unsupported.sv").write_text("""module Unsupported;
  class C;
    rand int x;
    constraint positive { x > 0; }
  endclass
  C c;
  initial c = new();
endmodule
""")
    for top, files, valid in (
        ("Linked", ["definitions.sv", "linked.sv"], True),
        ("Linked", ["linked.sv", "definitions.sv"], False),
        ("Absent", ["definitions.sv", "linked.sv"], False),
        ("Bad", ["bad.sv"], False),
        ("Bad", ["bad.sv", "--ignore-unknown-modules"], False),
        ("Extra", ["--ignore-unknown-modules"], True),
        ("Wild", ["wild*.sv"], True),
        ("Unsupported", ["unsupported.sv"], False),
        ("Bad", ["missing.sv"], False),
    ):
        run = subprocess.run([checker, top, *files], cwd=root, capture_output=True, timeout=10)
        if run.returncode != (0 if valid else 1) or run.stdout or (not valid and not run.stderr):
            raise SystemExit(f"Unexpected SystemVerilog import result for {top} {files}: {run!r}")
    for path in ("definitions.sv", "./definitions.sv"):
        run = subprocess.run([checker, "--ports-of", "Source,Linked", "Linked", path, "linked.sv"],
                             cwd=root, capture_output=True, check=True, timeout=10)
        expected = {"q": {"width": 1, "direction": "output"}}
        assert json.loads(run.stdout) == {"Source": expected, "Linked": expected}


def main():
    with tempfile.TemporaryDirectory(prefix="fc-verify-") as tmp:
        root = Path(tmp)
        check_sharing(root)
        check_separate_always(root)
        check_propagation(root)
        check_feedback(root)
        check_sv(root)
        invalid = root / "invalid"
        for bad in [b"FIRRTL version 3.3.0\n", b"FCB1\0\0\0\x08Boom"]:
            invalid.write_bytes(bad)
            test = subprocess.run([BUILDER, invalid, "fast"], cwd=root, check=False, capture_output=True)
            if test.returncode != 1 or b"direct MLIR:" not in test.stderr or (root / "filelist.f").exists():
                raise SystemExit("Builder failed to reject malformed events cleanly")

        # Wire elimination or propagation before cycle detection can silently
        # erase a live feedback dependency. Exercise both CIRCT profiles.
        cycle = root / "Cycle.scala"
        cycle.write_text("""class Cycle extends Module {
  val io = IO(new Bundle {
    val a = Input(Bool())
    val y = Output(Bool())
  })
  val loop = Wire(Bool())
  loop := io.a ^ loop
  io.y := loop
}
""")
        events = root / "cycle.fcb"
        subprocess.run([BUILDER.parent / "chisel", "--module", events, "Cycle", cycle], cwd=root, check=True)
        for profile in ("fast", "release"):
            result = subprocess.run(
                [BUILDER, events, profile], cwd=root, capture_output=True, timeout=10, check=False
            )
            if result.returncode != 1 or b"combinational cycle" not in result.stderr:
                raise SystemExit(f"{profile} failed to diagnose a live combinational cycle")

        # The JVM branch uses an absolute java path. An invalid launcher option
        # catches that fallback even if a working JDK is installed.
        missing = str(root / "absent")
        env = dict(
            os.environ,
            JAVA_HOME=missing,
            FIRTOOL=missing,
            CLASSPATH=missing,
            JDK_JAVA_OPTIONS="--fc-test-forbid-jvm",
        )
        jvm = root / "jvm"
        build(jvm, "--frontend", "jvm", "--ir", "firrtl", "--profile", "release")
        oracle = build(root / "oracle", "--frontend", "jvm", "--ir", "direct", "--profile", "fast")
        for frontend, profile in product(("native", "hybrid"), ("fast", "release")):
            out = root / f"{frontend}-{profile}"
            metrics = build(out, "--frontend", frontend, "--profile", profile, env=env)
            if (
                metrics["frontend"] != frontend
                or metrics["ir"] != "direct"
                or metrics["direct"]["mlir_ms"] <= 0
                or bool(metrics["direct"]["shared_modules"]) != (profile == "fast")
            ):
                raise SystemExit(f"{out.name} did not construct MLIR")
            if any(oracle[key] != metrics[key] for key in ("input_bytes", "input_digest")):
                raise SystemExit(f"{out.name} differs from Scala Chisel before lowering")
            for name in ("BoomCluster.sv", "HartId.lean"):
                if (out / name).read_bytes() != (jvm / name).read_bytes():
                    raise SystemExit(f"{out.name} changed {name}")
            if frontend == "hybrid":
                if metrics.get("diplomacy_lean_ms", 0) <= 0:
                    raise SystemExit(f"{out.name} skipped the crossbar proof")
                for name in ("Diplomacy.lean", "negotiation.json"):
                    content = (out / name).read_bytes()
                    if not content:
                        raise SystemExit(f"{out.name} produced an empty {name}")
                    if profile == "release" and content != (root / "hybrid-fast" / name).read_bytes():
                        raise SystemExit(f"{out.name} changed {name}")

        rejected = root / "rejected"
        checker = root / "reject-proof"
        checker.write_text('#!/bin/sh\ntest -s "$2" && echo "rejecting $2" >&2\nexit 1\n')
        checker.chmod(0o700)
        test = subprocess.run(
            [FC, "cold", "--out", rejected],
            cwd=ROOT,
            env=dict(env, LEAN=str(checker)),
            check=False,
            capture_output=True,
        )
        if not test.returncode or b"rejecting " not in test.stderr or rejected.exists():
            raise SystemExit("Lean failure must prevent publication")
    print("PASS: direct MLIR, matched release and fast RTL, mandatory Lean and input checks")


if __name__ == "__main__":
    main()
