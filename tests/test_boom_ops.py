"""Check the hierarchy backend's scalar FCB1 rules against stock FIRRTL."""

import json
import struct
import tempfile
import unittest
from pathlib import Path

from native_hw import blob, compare, hw_equiv, lean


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


class GraphTest(unittest.TestCase):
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
