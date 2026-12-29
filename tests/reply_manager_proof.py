"""Mutate the actual manager slot process and selected D assignments."""

import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
from fabric_proof import FORMAL, manager_wiring, module_proof


def certificate(out):
    binding = json.loads((FORMAL / "modules.json").read_text())["ReplyManager"]
    return module_proof(out, "ReplyManager", binding)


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
        + code[code.index("def managerHW ") : code.index("private def silent")]
        + code[code.index("def sendD ") : code.index("end ManagerRTL")]
        + "end NativeSystem.ReplyPath.ManagerRTL\n"
    )


def check(product, temp):
    path = temp / "NativeFabric.sv"
    fabric = (product / path.name).read_text()
    path.write_text(fabric)
    config = {"N": 3, "DEPTH": 4}
    binary = ROOT / ".tools/lean/bin/lean"
    src = temp / "Routes.lean"

    def verify(rtl, bad=False):
        src.write_text(manager_wiring(rtl, config))
        result = subprocess.run([os.getenv("LEAN") or (binary if binary.is_file() else "lean"), src],
                                text=True, capture_output=True, timeout=60)
        assert result.returncode == int(bad), result.stdout + result.stderr
        if bad:
            assert "type mismatch" in result.stdout, result.stdout

    verify(fabric)
    assert certificate(temp) == (product / "ReplyManager.lean").read_text()
    # The transition and selector are translated whole, while their
    # parent array indexes and acceptance pins are part of the wiring map.
    for old, new in (
        (".chosen_entry(entry == W'(t))", ".chosen_entry(entry != W'(t))"),
        (".source(source[t])", ".source(source[0])"),
        (
            ".a_src(auto_buffer_out_a_bits_source[src])",
            ".a_src(auto_buffer_out_a_bits_source[0])",
        ),
        (".source(source[d])", ".source(source[0])"),
        (".idx(4'(d))", ".idx(4'(b))"),
        (
            ".out_sink(auto_buffer_out_d_bits_sink[h])",
            ".out_sink(auto_buffer_out_d_bits_sink[0])",
        ),
    ):
        assert fabric.count(old) == 1, old
        verify(fabric.replace(old, new), True)

    # Now check the actual functional contracts at the child boundaries.
    src = temp / "Mutant.lean"
    for old, new, goal in [
        (
            "source_q <= is_c ?",
            "source_q <= !is_c ?",
            "sample",
        ),
        (
            "chosen_entry && !continuation",
            "!chosen_entry && !continuation",
            "sample",
        ),
        (
            "if (!reset && capture)",
            "if (capture)",
            "tag_output",
        ),
        (
            "assign source = source_q;",
            "assign source = ~source_q;",
            "tag_output",
        ),
        (
            "assign out_source = source;",
            "assign out_source = source ^ 4'h2;",
            "emitted",
        ),
        (
            "assign out_sink = acquire ?",
            "assign out_sink = !acquire ?",
            "emitted",
        ),
        (
            "assign out_opcode = response;",
            "assign out_opcode = response ^ 3'b001;",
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
    print("PASS BOOM manager capture, output and D fields, six parent wiring mutations")


if __name__ == "__main__":
    product = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/products/boom64"
    with tempfile.TemporaryDirectory() as folder:
        check(product, Path(folder))
