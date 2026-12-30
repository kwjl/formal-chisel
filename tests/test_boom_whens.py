"""Compare nested conditional drives with FIRRTL ExpandWhens in Lean."""

import tempfile
import unittest
from pathlib import Path

from test_boom_ops import blob, compare, word


def conditional_drives():
    def ref(name):
        return b"\x01" + blob(name)

    def drive(target, source):
        return b"\x06" + ref(target) + ref(source)

    def when(condition, yes, no=()):
        return (b"\x08" + ref(condition) + word(len(yes)) + b"".join(yes)
                + word(len(no)) + b"".join(no))

    data = b"\x01" + word(7)
    ports = [blob("clock") + b"\x00\x03"]
    ports += [blob(n) + b"\x00\x01" + word(1) for n in ("valid", "load", "store", "forward")]
    ports += [blob(n) + b"\x00" + data for n in ("a", "b", "c", "d")]
    ports += [blob(n) + b"\x01" + data for n in ("sample", "nested", "defined")]

    # BOOM samples the wakeup payload even on invalid cycles. For a
    # DontCare default the priority between sibling assignments inside
    # valid remains observable when valid is false. A later forwarding
    # assignment must still use its own guard.
    def siblings(target):
        return when("valid", [
            when("load", [drive(target, "a")]),
            when("store", [drive(target, "b")]),
        ])

    body = b"\x01" + blob("payload") + data + b"\x07" + ref("payload")
    body += siblings("payload") + when("forward", [drive("payload", "c")])
    body += b"\x02" + blob("saved") + data + ref("clock")
    body += drive("saved", "payload") + drive("sample", "saved")

    # Both outer arms start from the same invalid default. The independent
    # inner branch decisions must not inherit a drive from the opposite arm.
    body += b"\x07" + ref("nested")
    body += when("valid", [
        when("load", [drive("nested", "a")], [drive("nested", "b")])
    ], [
        when("store", [drive("nested", "c")], [drive("nested", "d")])
    ])

    # With a defined default every outer guard must be retained.
    body += drive("defined", "d") + siblings("defined")
    return (b"FCB1" + blob("Top") + blob("[]") + word(1) + b"\x01" + blob("Top")
            + word(len(ports)) + b"".join(ports) + word(len(body)) + body)


class ConditionalDrivesTest(unittest.TestCase):
    def test_invalid_and_defined_defaults(self):
        with tempfile.TemporaryDirectory() as tmp:
            compare(Path(tmp) / "whens", "Top", conditional_drives(),
                    sequential=True, backend="hw-graph")


if __name__ == "__main__":
    unittest.main()
