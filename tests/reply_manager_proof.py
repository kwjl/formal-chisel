"""Mutate the actual manager slot process and selected D assignments."""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
from reply_manager_proof import certificate


def local_proof(product, code):
    # Use the same generated pin, slot and index types as the graph.
    # The two bit-vector results do not depend on the trace inductions.
    slot = (product / "Slot.lean").read_text()
    ports = (product / "Ports.lean").read_text()
    (index,) = re.findall(r"^abbrev Index := (BitVec \d+)$", ports, re.MULTILINE)
    return (
        slot
        + "\nnamespace NativeSystem.ReplyPath.ManagerRTL\nopen FabricRTL\n"
        + f"abbrev Id := {index}\n"
        + code[code.index("set_option linter.") : code.index("private def silent")]
        + code[code.index("def sendD ") : code.index("end ManagerRTL")]
        + "end NativeSystem.ReplyPath.ManagerRTL\n"
    )


def check(product, temp):
    path = temp / "NativeFabric.sv"
    fabric = (product / path.name).read_text()
    path.write_text(fabric)
    assert certificate(temp) == (product / "ReplyManager.lean").read_text()
    binary = ROOT / ".tools/lean/bin/lean"
    src = temp / "Mutant.lean"
    for old, new, goal in [
        (
            "source_q <= is_c ?",
            "source_q <= !is_c ?",
            "sample",
        ),
        (
            "if (take && !clean_reply && entry == W'(t)) begin",
            "if (take && !clean_reply && !(entry == W'(t))) begin",
            "sample",
        ),
        (
            "auto_buffer_out_d_bits_source[h] = source[d];",
            "auto_buffer_out_d_bits_source[h] = source[d] ^ 4'h2;",
            "emitted",
        ),
        (
            "auto_buffer_out_d_bits_sink[h] = acquire[d] ?",
            "auto_buffer_out_d_bits_sink[h] = !acquire[d] ?",
            "emitted",
        ),
    ]:
        assert fabric.count(old) == 1, old
        path.write_text(fabric.replace(old, new))
        code = local_proof(product, certificate(temp))
        src.write_text(code)
        result = subprocess.run(
            [
                os.getenv("LEAN") or (str(binary) if binary.is_file() else "lean"),
                "-DwarningAsError=true",
                src,
            ],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        msg = result.stdout + result.stderr
        hit = re.search(r"Mutant.lean:(\d+):\d+: error: .*counterexample", msg)
        if (
            result.returncode != 1
            or msg.count("error:") != 1
            or not hit
            or re.findall(
                r"^private theorem (\w+)",
                "\n".join(code.splitlines()[: int(hit[1])]),
                re.MULTILINE,
            )[-1]
            != goal
        ):
            raise AssertionError(
                f"expected {goal} counterexample at {old}\n{msg[:1200]}"
            )
    print("PASS BOOM manager capture, slot enable, D source and sink RTL mutations")


if __name__ == "__main__":
    product = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/products/boom64"
    with tempfile.TemporaryDirectory() as folder:
        check(product, Path(folder))
