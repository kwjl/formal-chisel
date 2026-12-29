"""Exercise fc verify-rvfi rejection and preservation of a checked certificate."""

import argparse
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FC = ROOT / "target/release/fc"


def replace_field(trace, index, column, value):
    rows = trace.splitlines()
    fields = rows[index].split()
    fields[column] = value
    rows[index] = " ".join(fields)
    return "\n".join(rows) + "\n"


def mutations(program, trace):
    # Change a single active observation at a time. Check the specific event
    # and field, so a broken compiler or missing Sail binary cannot pass.
    for index, column, field in [
        (0, 2, "pc_rdata"),
        (3, 3, "insn"),
        (6, 4, "rd_addr"),
        (8, 5, "rd_wdata"),
        (11, 6, "mem_addr"),
        (7, 7, "mem_rmask"),
        (10, 8, "mem_wmask"),
        (12, 9, "mem_rdata"),
        (5, 10, "mem_wdata"),
    ]:
        row = trace.splitlines()[index].split()
        flipped = format(int(row[column], 16) ^ 1, "x")
        expected = f"retirement {index} at {int(row[2], 16):#x}: {field} RTL="
        yield program, replace_field(trace, index, column, flipped), expected

    rows = trace.splitlines()
    yield (
        program,
        replace_field(trace, 3, 1, "2"),
        "missing or out-of-order RVFI event 3",
    )
    yield program, replace_field(trace, 0, 0, "DATA"), "row 0: expected RVFI"
    yield program, replace_field(trace, 6, 5, "xx"), "row 6: rd_wdata"
    yield program, replace_field(trace, 1, 2, "1" + "0" * 16), "row 1: pc_rdata"
    yield program, trace.rstrip() + " 0\n", "row 15: extra field"
    yield program, trace.rstrip().rsplit(" ", 1)[0], "missing RVFI field"
    yield (
        program,
        "\n".join(rows[:-1]),
        "expected 16 RTL retirements including reset, saw 15",
    )
    yield program, "", "expected 16 RTL retirements including reset, saw 0"
    yield "", trace, "invalid image or instruction count"
    yield "123\n" + program, trace, "expected a 32-bit hex word"
    yield "0000000x\n" + program, trace, "invalid hex"

    # Alter the executable only, keeping both its length and control flow.
    # Sail must fetch the new ADDI while the observed instruction stays old.
    if program.count("f8000313") != 1:
        raise AssertionError("expected the -128 immediate in Loads.hex")
    yield (
        program.replace("f8000313", "f8100313"),
        trace,
        "retirement 4 at 0x80000004: insn RTL=",
    )


def check(inputs):
    program = (inputs / "Loads.hex").read_text()
    trace = (inputs / "Loads.txt").read_text()
    previous = (inputs / "Loads.lean").read_bytes()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        cert = work / "Loads.lean"
        cmd = [
            FC,
            "verify-rvfi",
            "--program",
            "input.hex",
            "--trace",
            "input.txt",
            "--out",
            cert,
        ]

        def run(words, events):
            (work / "input.hex").write_text(words)
            (work / "input.txt").write_text(events)
            return subprocess.run(
                cmd, cwd=work, text=True, capture_output=True, check=False, timeout=60
            )

        good = run(program, trace)
        if good.returncode or cert.read_bytes() != previous:
            raise AssertionError(
                f"cannot reproduce checked Loads certificate: {good.stderr}"
            )
        for name in ("input.hex", "input.txt"):
            original = (work / name).read_bytes()
            result = subprocess.run(
                [*cmd[:-1], name],
                cwd=work,
                text=True,
                capture_output=True,
                timeout=60,
                check=False,
            )
            if (
                not result.returncode
                or "overwrite an input" not in result.stderr
                or (work / name).read_bytes() != original
            ):
                raise AssertionError(f"failed to protect {name}")
        identity = cert.stat()
        cases = list(mutations(program, trace))
        for words, events, expected in cases:
            result = run(words, events)
            if result.returncode == 0 or expected not in result.stderr:
                raise AssertionError(
                    f"expected rejection {expected!r}, got {result.stderr!r}"
                )
            current = cert.stat()
            if (
                current.st_ino != identity.st_ino
                or current.st_mtime_ns != identity.st_mtime_ns
                or cert.read_bytes() != previous
            ):
                raise AssertionError(f"changed prior certificate on {expected}")
        print(
            f"PASS {len(cases)} rejected RVFI inputs, protected inputs and certificate"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--inputs", type=Path, default=ROOT / "build/rvfi/regression/boom"
    )
    check(parser.parse_args().inputs)
