"""Check the hierarchy backend's scalar FCB1 rules against stock FIRRTL."""

import json
import struct
import subprocess
import tempfile
import unittest
from pathlib import Path

from native_hw import TOOLS, blob, compare, hw_equiv, lean


def word(value):
    return struct.pack(">i", value)


def prim(name, *args):
    operands = [x for x in args if isinstance(x, bytes)]
    params = [word(x) for x in args if isinstance(x, int)]
    return (b"\x08" + blob(name) + word(len(operands)) + b"".join(operands)
            + word(len(params)) + b"".join(params))


def fixture(signed, xwidth, ywidth):
    # Give both compilers exactly the same FCB1 inputs. Widen before casting
    # every result to UInt, so incorrect sign extensions remain observable.
    ports, body = [], []

    def port(name, width, sign=False, output=False):
        ports.append(blob(name) + bytes([output, 1 + sign]) + word(width))
        return b"\x01" + blob(name)

    def observe(name, *args):
        out = port(f"{name}_out{len(body)}", 16, output=True)
        expr = prim("asUInt", prim("pad", prim(name, *args), 16))
        body.append(b"\x06" + out + expr)

    x, y = port("x", xwidth, signed), port("y", ywidth, signed)
    idx, sel = port("idx", 3), port("sel", 1)
    for op in "add sub mul and or xor eq neq lt gt leq geq cat".split():
        observe(op, x, y)
    for op in "not orr andr xorr cvt neg asSInt asUInt".split():
        observe(op, x)
    observe("dshl", x, idx)
    observe("dshr", x, idx)
    observe("pad", x, xwidth + 3)
    observe("mux", sel, x, y)
    observe("tail", x, 1)
    observe("head", x, 1)
    observe("bits", x, xwidth - 1, 1)
    observe("shr", x, xwidth + 1)
    observe("shr", x, 1)
    observe("shl", x, 2)
    commands = b"".join(body)
    return (b"FCB1" + blob("Top") + blob("[]") + word(1) + b"\x01" + blob("Top")
            + word(len(ports)) + b"".join(ports) + word(len(commands)) + commands)


def twins(width=5, annotated=False, nested=False, invert=False):
    # Two independent flops may reuse one definition only when the complete
    # child has fixed port widths and neither instance's type is annotated.
    def port(name, output, data):
        return blob(name) + bytes([output]) + data

    def ref(name):
        return b"\x01" + blob(name)

    def connect(dst, src):
        return b"\x06" + dst + src

    def module(name, ports, body):
        return b"\x01" + blob(name) + word(len(ports)) + b"".join(ports) + word(len(body)) + body

    data = b"\x01" + word(5)
    clock = port("clock", False, b"\x03")
    ports = [clock, port("d", False, b"\x01" + word(width)), port("q", True, data)]
    body = (b"\x02" + blob("state") + data + ref("clock")
            + connect(ref("state"), prim("not", ref("d"))) + connect(ref("q"), ref("state")))
    children = module("Left", ports, body) + module("Right", ports, body)
    if nested:
        # Wrapper definitions have different child symbols, including
        # different encoded lengths. Every other byte must still match.
        inst = b"\x02" + ref("child")
        for name in ("Left", "Right"):
            result = inst + blob("q")
            if invert and name == "Right":
                result = prim("not", result)
            commands = (b"\x04" + blob("child") + blob(name)
                        + connect(inst + blob("clock"), ref("clock"))
                        + connect(inst + blob("d"), ref("d"))
                        + connect(ref("q"), result))
            children += module(name + "Outer", ports, commands)
    ports, body = [clock], b""
    for name, bits in (("Left", 2), ("Right", 5)):
        ident = name.lower()
        ports += [port(ident + "_d", False, b"\x01" + word(bits)), port(ident + "_q", True, data)]
        inst = b"\x02" + ref(ident)
        body += b"\x04" + blob(ident) + blob(name + "Outer" if nested else name)
        body += connect(inst + blob("clock"), ref("clock"))
        body += connect(inst + blob("d"), ref(ident + "_d"))
        body += connect(ref(ident + "_q"), inst + blob("q"))
    meta = [{"class": "firrtl.transforms.DontTouchAnnotation", "target": "~Top|Right>state"}]
    return (b"FCB1" + blob("Top") + blob(json.dumps(meta if annotated else [])) + word(5 if nested else 3)
            + children + module("Top", ports, body))


def hold_pair(values, mode, width=5, *, reverse=False):
    """Two instances of one enabled register. An unrelated live flop keeps
    the clock and combinational path present even when both instances fold."""
    def ref(name):
        return b"\x01" + blob(name)

    def literal(value):
        return b"\x05" + word(width) + blob(str(value))

    def drive(target, value):
        return b"\x06" + target + value

    def module(name, ports, body):
        return b"\x01" + blob(name) + word(len(ports)) + b"".join(ports) + word(len(body)) + body

    data = b"\x01" + word(width)
    common = [blob("clock") + b"\0\3", blob("enable") + b"\0\1" + word(1),
              blob("other") + b"\0\1" + word(1), blob("d") + b"\0" + data]
    ports = common + [blob("q") + b"\1" + data]
    reset = mode == "reset"
    body = (bytes([3 if reset else 2]) + blob("state") + data + ref("clock"))
    if reset:
        body += ref("other") + literal(3)
    declaration = body
    load = ref("d") if mode != "feedback" else prim("xor", ref("state"), ref("d"))
    if mode in ("masked", "unmasked"):
        mask = literal(0) if mode == "masked" else ref("other")
        load = prim("and", prim("and", mask, ref("other")), load)
    wrapped = mode in ("forward", "gate")
    if wrapped:
        body += drive(ref("state"), ref("d"))
    elif mode == "narrow-zero":
        body += drive(ref("state"), b"\5" + word(1) + blob("0"))
    elif mode == "constant-mux":
        arms = prim("mux", ref("other"), literal(0), literal(0))
        body += drive(ref("state"), prim("mux", ref("enable"), arms, literal(0)))
    elif mode == "nested":
        select = prim("mux", ref("enable"), load, ref("state"))
        body += drive(ref("state"), prim("mux", ref("other"), ref("state"), select))
    else:
        body += b"\x08" + ref("enable") + word(1) + drive(ref("state"), load) + word(0)
    if mode == "conflict":
        body += b"\x08" + ref("other") + word(1) + drive(ref("state"), literal(19)) + word(0)
    if mode in ("disabled-write", "live-write"):
        # A conditional clear followed by a disabled feature's set operation.
        gate = literal(0) if mode == "disabled-write" else ref("other")
        guard = prim("and", ref("other"), gate)
        body += b"\x08" + guard + word(1) + drive(ref("state"), literal(1)) + word(0)
    result = ref("state")
    if mode == "gate":
        result = prim("and", ref("enable"), prim("eq", ref("state"), ref("other")))
    child = module("Hold", ports, body + drive(ref("q"), result))
    if wrapped:
        pin = b"\x02" + ref("inner")
        body = b"\x04" + blob("inner") + blob("Hold")
        for n in ("clock", "enable", "other", "d"):
            body += drive(pin + blob(n), ref(n))
        child += module("Wrapper", ports, body + drive(ref("q"), pin + blob("q")))
    cascade = mode == "cascade"
    if cascade:
        masked = prim("and", ref("other"), prim("and", ref("d"), literal(0)))
        write = b"\x08" + ref("enable") + word(1) + drive(ref("state"), masked) + word(0)
        producer = module("Producer", ports,
                          declaration + write + drive(ref("q"), ref("state")))
        child = child + producer if reverse else producer + child
    ports = common + [blob(n) + b"\1" + data for n in ("left_q", "right_q", "z")]
    body = b"\x02" + blob("live") + data + ref("clock")
    body += drive(ref("live"), prim("not", ref("d"))) + drive(ref("z"), ref("live"))
    for name, value in zip(("left", "right"), values, strict=True):
        kind = "Wrapper" if wrapped else "Hold"
        if cascade and name == "left":
            kind = "Producer"
        body += b"\x04" + blob(name) + blob(kind)
        pin = b"\x02" + ref(name)
        for n in ("clock", "enable", "other"):
            tied = mode == "gate" and n == "enable" and value is not None
            body += drive(pin + blob(n), literal(value) if tied else ref(n))
        source = literal(value) if value is not None else ref("d")
        if mode == "forward" and value is not None:
            source = b"\x05" + word(2) + blob(str(value))
        if mode == "gate":
            source = ref("d")
        if cascade and name == "right":
            sibling = b"\x02" + ref("left") + blob("q")
            source = prim("mux", ref("other"), sibling, source)
        if mode in ("or", "and"):
            source = prim(mode, source, prim("mux", ref("other"), source, source))
        if mode == "disconnected":
            body += b"\x07" + pin + blob("d")
        else:
            body += drive(pin + blob("d"), source)
        body += drive(ref(name + "_q"), pin + blob("q"))
    keep = [{"class": "firrtl.transforms.DontTouchAnnotation", "target": "~Top|Hold>state"}]
    meta = blob(json.dumps(keep if mode == "preserve" else []))
    return (b"FCB1" + blob("Top") + meta + word(2 + cascade + wrapped)
            + child + module("Top", ports, body))


class GraphTest(unittest.TestCase):
    def test_reset_only(self):
        # The trap register samples the OLD value of the flag on reset.
        # An incorrect power-up choice is observable one edge later.
        def ref(name):
            return b"\1" + blob(name)

        bit = b"\1" + word(1)
        zero, one = (b"\5" + word(1) + blob(s) for s in ("0", "1"))
        ports = (blob("clock") + b"\0\3" + blob("reset") + b"\0" + bit +
                 blob("d") + b"\0" + bit + blob("q") + b"\1" + bit)
        for mode in ("high", "low", "disabled", "enabled", "variable", "preserve"):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as tmp:
                init = {"low": zero, "variable": ref("d")}.get(mode, one)
                body = b"\3" + blob("flag") + bit + ref("clock") + ref("reset") + init
                if mode in ("disabled", "enabled"):
                    gate = zero if mode == "disabled" else ref("d")
                    enable = prim("and", ref("d"), prim("and", gate, ref("flag")))
                    body += b"\x08" + enable + word(1) + b"\6" + ref("flag") + zero + word(0)
                body += b"\2" + blob("trap") + bit + ref("clock")
                body += b"\5" + blob("sample") + prim("mux", ref("reset"), ref("flag"), ref("d"))
                body += b"\6" + ref("trap") + ref("sample")
                body += b"\6" + ref("q") + ref("trap")
                keep = [{"class": "firrtl.transforms.DontTouchAnnotation", "target": "~Top|Top>flag"}]
                meta = blob(json.dumps(keep if mode == "preserve" else []))
                events = (b"FCB1" + blob("Top") + meta + word(1) +
                          b"\1" + blob("Top") + word(4) + ports + word(len(body)) + body)
                root = Path(tmp) / "reset"
                compare(root, "Top", events, sequential=True, backend="hw-graph")
                sv = (root / "hw-graph/Top.sv").read_text()
                self.assertEqual("flag <=" in sv, mode in ("enabled", "variable", "preserve"))
                if mode == "disabled":
                    subprocess.run([TOOLS / "direct", root / "input.fcb", "hw-icarus"],
                                   cwd=tmp, check=True, capture_output=True)
                    self.assertIn("flag <=", (Path(tmp) / "Top.sv").read_text())
                    taps = Path(tmp) / "taps.json"
                    taps.write_text(json.dumps({"Top": {"fc_sample": "sample"}}))
                    subprocess.run([TOOLS / "direct", root / "input.fcb", "hw-graph",
                                    "--observe-map", taps], cwd=tmp, check=True, capture_output=True)
                    self.assertIn("fc_sample", (Path(tmp) / "Top.sv").read_text())

    def test_hold_or_literal(self):
        for values, mode, fold in (((17, 17), "hold", True), ((0, 0), "hold", True),
                                   ((None, None), "narrow-zero", True),
                                   ((17, 17), "or", True), ((17, 17), "and", True),
                                   ((17, 20), "hold", False), ((17, None), "hold", False),
                                   ((17, 17), "reset", False), ((17, 17), "conflict", False),
                                   ((17, 17), "feedback", False)):
            with self.subTest(values=values, mode=mode), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp) / "hold"
                compare(root, "Top", hold_pair(values, mode), sequential=True, backend="hw-graph")
                proof = (root / "HWEquiv.lean").read_text()
                for instance in ("left", "right"):
                    self.assertEqual(f'["{instance}.state", 5]' in proof, not fold)

    def test_protected_hold(self):
        # Check preservation before reimport optimizations. The second
        # circuit names Hold as the public entry, despite the spare wrapper.
        for mode, top in (("preserve", "Top"), ("hold", "Hold"), ("disconnected", "Top")):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as tmp:
                source = Path(tmp) / "input.fcb"
                source.write_bytes(hold_pair((17, 17), mode).replace(blob("Top"), blob(top), 1))
                subprocess.run([TOOLS / "direct", source, "hw-graph"], cwd=tmp,
                               capture_output=True, check=True)
                self.assertIn("state <=", (Path(tmp) / "Hold.sv").read_text())

    def test_boolean_hold(self):
        # The LSU physical access register has one hold arm. Rename
        # registers with two hold arms retain Boolean feedback gates.
        for mode, value, keep in (("hold", 0, False), ("hold", 1, False),
                                  ("nested", 0, True), ("nested", 1, True),
                                  ("constant-mux", None, False),
                                  ("disabled-write", 0, False), ("live-write", 0, True),
                                  ("masked", None, False), ("unmasked", None, True)):
            with self.subTest(value=value, mode=mode), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp) / "boolean"
                events = hold_pair((value, value), mode, width=1)
                compare(root, "Top", events, sequential=True, backend="hw-graph")
                self.assertEqual("state <=" in (root / "hw-graph/Hold.sv").read_text(), keep)

    def test_boolean_siblings(self):
        # A disabled producer and another requester feed the same mux, as
        # in a TLB and page-table walker. A live requester must prevent
        # specialization regardless of the order of module definitions.
        for reverse in (False, True):
            for other in (0, None):
                with self.subTest(reverse=reverse, other=other), tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp) / "siblings"
                    events = hold_pair((None, other), "cascade", width=1, reverse=reverse)
                    compare(root, "Top", events, sequential=True, backend="hw-graph")
                    self.assertNotIn("state <=", (root / "hw-graph/Producer.sv").read_text())
                    self.assertEqual("state <=" in (root / "hw-graph/Hold.sv").read_text(),
                                     other is None)

    def test_wrapped_inputs(self):
        # A narrow literal is zero-extended through the wrapper. The gate
        # instead masks a comparison on a live, independently loaded flop.
        for mode, value, keep in (("forward", 3, False), ("forward", 2, True),
                                  ("forward", None, True), ("gate", 0, False),
                                  ("gate", None, True)):
            with self.subTest(mode=mode, value=value), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp) / "wrapped"
                gate = mode == "gate"
                events = hold_pair((0 if gate else 3, value), mode, width=1 if gate else 5)
                compare(root, "Top", events, sequential=True, backend="hw-graph")
                sv = (root / "hw-graph/Hold.sv").read_text()
                if gate:
                    self.assertIn("state <= d", sv)
                    self.assertEqual("assign q = 1'h0" in sv, not keep)
                else:
                    self.assertEqual("state <=" in sv, keep)

    def test_conditional_regnext(self):
        # BoomCore samples flush.bits.ftq_idx inside when(RegNext(flush.valid)).
        # The declaration is local, but its register samples on every edge.
        def ref(name):
            return b"\x01" + blob(name)

        data = b"\x01" + word(5)
        ports = (blob("clock") + b"\0\3" + blob("branch") + b"\0\1" + word(1)
                 + blob("enable") + b"\0\1" + word(1)
                 + blob("d") + b"\0" + data + blob("q") + b"\1" + data)
        default = b"\6" + ref("q") + b"\5" + word(5) + blob("0")
        register = b"\2" + blob("state") + data + ref("clock")
        assignment = b"\6" + ref("state") + ref("d")
        output = b"\6" + ref("q") + ref("state")
        for nested in (False, True):
            with self.subTest(nested=nested), tempfile.TemporaryDirectory() as tmp:
                drive = assignment
                if nested:
                    drive = b"\x08" + ref("enable") + word(1) + drive + word(0)
                body = (default + b"\x08" + ref("branch") + word(3) +
                        register + drive + output + word(0))
                events = (b"FCB1" + blob("Top") + blob("[]") + word(1) +
                          b"\1" + blob("Top") + word(5) + ports + word(len(body)) + body)
                compare(Path(tmp) / "scope", "Top", events, sequential=True, backend="hw-graph")

    def test_indexed_write_decoder(self):
        # Both vectors use the same index and enable. A second write to
        # right has a different enable and must retain its own priority.
        def ref(name):
            return b"\1" + blob(name)

        def write(bank, value):
            return b"\6\4" + ref(bank) + ref("index") + ref(value)

        data = b"\1" + word(4)
        ports = [blob("clock") + b"\0\3"]
        ports += [blob(n) + b"\0\1" + word(1) for n in ("enable", "replace", "index")]
        ports += [blob(n) + b"\0" + data for n in ("a", "b")]
        banks = ("left", "right")
        body = b"".join(b"\2" + blob(n) + b"\7" + word(2) + data + ref("clock") for n in banks)
        body += b"\x08" + ref("enable") + word(2) + write("left", "a") + write("right", "b") + word(0)
        body += b"\x08" + ref("replace") + word(1) + write("right", "a") + word(0)
        for bank in banks:
            for i in range(2):
                name = f"{bank}_out{i}"
                ports.append(blob(name) + b"\1" + data)
                body += b"\6" + ref(name) + b"\3" + ref(bank) + word(i)
        events = (b"FCB1" + blob("Top") + blob("[]") + word(1) + b"\1" + blob("Top")
                  + word(len(ports)) + b"".join(ports) + word(len(body)) + body)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "write"
            compare(root, "Top", events, sequential=True, backend="hw-graph")
            # Inspect the input to CIRCT's CSE pass, before it can hide
            # redundant decoder construction in the builder.
            result = subprocess.run([TOOLS / "direct", root / "input.fcb", "hw-graph", "--dump-hw"],
                                    cwd=tmp, check=True, text=True, capture_output=True)
            self.assertEqual(result.stderr.count("comb.icmp"), 2)
            self.assertEqual(result.stderr.count("comb.and"), 4)

    def test_scalar_has_no_operands_or_fields(self):
        # A drive is neither a numbered operand nor an aggregate field.
        bit = b"\1" + word(1)
        ports = blob("x") + b"\0" + bit + blob("y") + b"\1" + bit
        header = b"FCB1" + blob("Top") + blob("[]") + word(1) + b"\1" + blob("Top") + word(2) + ports
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            events = root / "input.fcb"
            taps = root / "taps.json"
            taps.write_text(json.dumps({"Top": {"fc_invalid": "y/0"}}))
            for field in (True, False):
                source = b"\1" + blob("x")
                if field:
                    source = b"\3" + source + word(0)
                body = b"\6\1" + blob("y") + source
                events.write_bytes(header + word(len(body)) + body)
                result = subprocess.run([TOOLS / "direct", events, "hw-graph", "--observe-map", taps],
                                        cwd=root, text=True, capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("expected aggregate" if field else "invalid observation operand", result.stderr)
                self.assertFalse((root / "filelist.f").exists())

    def test_module_sharing(self):
        for options, expected in (({}, 1), ({"width": -1}, 0), ({"annotated": True}, 0),
                                  ({"nested": True}, 2), ({"nested": True, "invert": True}, 1),
                                  ({"nested": True, "annotated": True}, 0)):
            with self.subTest(**options), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp) / "twins"
                result = compare(root, "Top", twins(**options), sequential=True,
                                 backend="hw-graph")
                self.assertEqual(result["shared_modules"], expected)
                proof = (root / "HWEquiv.lean").read_text()
                state = "child.state" if options.get("nested") else "state"
                for instance in ("left", "right"):
                    self.assertIn(f'["{instance}.{state}", 5]', proof)

    def test_widths(self):
        for signed in (True, False):
            for x, y in ((2, 3), (5, 2)):
                with self.subTest(signed=signed, x=x, y=y), tempfile.TemporaryDirectory() as tmp:
                    name = f"{'s' if signed else 'u'}{x}-{y}"
                    compare(Path(tmp) / name, "Top", fixture(signed, x, y), backend="hw-graph")

    def test_parity_translation(self):
        with tempfile.TemporaryDirectory() as tmp:
            native, explicit = Path(tmp) / "native", Path(tmp) / "explicit"
            for folder, body in ((native, "^x"), (explicit, "x[0]^x[1]^x[2]^x[3]^x[4]")):
                folder.mkdir()
                (folder / "Top.sv").write_text(
                    f"module Top(input [4:0] x, output y); assign y = {body}; endmodule\n"
                )
            hw_equiv.prove(native, explicit, "Top", Path(tmp), lean)


if __name__ == "__main__":
    unittest.main()
