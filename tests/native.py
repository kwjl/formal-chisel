#!/usr/bin/env python3
"""Compare source-compiled BOOM modules with Chisel RTL using the icarus profile."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CIRCT = HERE.parent / ".tools/circt/bin"
AGE = "ForwardingAgeLogic"
RAS = "BoomRAS"
# Ports appear in the order used by the Icarus test bench.
PORTS = {
    AGE: [
        ("input", "clock", 1),
        ("input", "matches", 24),
        ("input", "youngest", 5),
        ("output", "found", 1),
        ("output", "found_idx", 5),
    ],
    RAS: [
        ("input", "clock", 1),
        ("input", "read_idx", 5),
        ("output", "read_addr", 40),
        ("input", "write_valid", 1),
        ("input", "write_idx", 5),
        ("input", "write_addr", 40),
    ],
}


def tool(name):
    local = CIRCT / name
    variable = name.upper().replace("-", "_")
    path = os.environ.get(variable, str(local) if local.is_file() else name)
    if not shutil.which(path):
        raise SystemExit(f"Missing {name}. Install it or set {variable}.")
    return path


def adapt(text, kind, prefix, standalone=False):
    """Extract exactly one standalone module and normalize only its port names."""
    names = kind + ("|BoomTile" if standalone else "")
    matches = list(
        re.finditer(rf"^module\s+({names})\s*\((.*?)\);.*?^endmodule\b", text, re.MULTILINE | re.DOTALL)
    )
    if len(matches) != 1:
        raise SystemExit(f"Expected one {prefix} {kind} module, found {len(matches)}")
    source = matches[0]
    if "automatic logic" in source[0]:
        raise SystemExit(f"Rebuild {prefix} {kind} with --profile icarus for Icarus compatibility")
    wrapper = prefix + ("Age" if kind == AGE else "RAS")
    module = source.group().replace(source.group(1), wrapper + "DUT", 1)
    header = source.group(2)
    signature, bindings = [], []
    for direction, name, width in PORTS[kind]:
        label = name if name == "clock" else "io_" + name
        size = f"[{width - 1}:0] " if width > 1 else ""
        signature.append(f"{direction} {size}{label}")
        port = re.search(rf"\b((?:io_)?{name})\b", header)
        if not port:
            raise SystemExit(f"{wrapper} lacks {name}")
        bindings.append(f".{port[1]}({label})")
    if re.search(r"\breset\b", header):
        bindings.append(".reset(1'b0)")
    return (
        module + f"\nmodule {wrapper}({', '.join(signature)});\n"
        f"  {wrapper}DUT dut({', '.join(bindings)});\nendmodule\n"
    )


def prove(pair, suffix, num_regs):
    """Compare outputs and next state for every two-state input and equal register state."""

    def run(name, *args, data=None):
        return subprocess.run(
            [tool(name), *args], input=data, text=True, stdout=subprocess.PIPE, check=True
        ).stdout

    oracle, native = "Oracle" + suffix, "Native" + suffix
    ir = run("circt-verilog", "--ir-hw", "-DSYNTHESIS", "--top", oracle, "--top", native, pair)
    ir = run("circt-opt", "--hw-flatten-modules=hw-inline-public", "--canonicalize", "--symbol-dce", data=ir)
    # Cut each unconditional rising-edge register at Q and D. Q becomes an
    # arbitrary input shared by both designs. Check the D inputs alongside
    # visible outputs. Require an exact state mapping by RTL name and width.
    states = []

    def transition(module):
        body = module[0]
        regs = re.compile(
            r"^ +(%[\w$.-]+) = seq\.firreg (%[\w$.-]+) clock %clock"
            r' \{name = "dut/([\w$.-]+)"\} : (i\d+)$',
            re.MULTILINE,
        )
        values = sorted(regs.findall(body), key=lambda item: item[2])
        if len(values) != num_regs or len({name for _, _, name, _ in values}) != num_regs:
            raise SystemExit(f"Expected {num_regs} distinct {suffix} registers")
        states.append([(name, ty) for _, _, name, ty in values])
        body = regs.sub("", body)
        ins = ", ".join(f"in {q} : {ty}" for q, _, _, ty in values)
        body = body.replace("in %clock : !seq.clock", ins)
        outs = ", ".join(f"out next_{name} : {ty}" for _, _, name, ty in values)
        body = body.replace(") {", f", {outs}) {{", 1)
        ds = ", ".join(d for _, d, _, _ in values)
        tys = ", ".join(ty for _, _, _, ty in values)
        return re.sub(r"hw\.output (.*) : (.*)", rf"hw.output \1, {ds} : \2, {tys}", body)

    ir, count = re.subn(r"  hw\.module @(?:Oracle|Native)\w+\(.*?\n  \}", transition, ir, flags=re.DOTALL)
    if count != 2 or "seq." in ir or states[0] != states[1]:
        raise SystemExit(f"Unexpected or mismatched {suffix} state")
    # Case equality in the RAS read decoder agrees with ordinary equality
    # for concrete bits. CIRCT's SMT lowering supports only the latter.
    ir = ir.replace("comb.icmp ceq ", "comb.icmp eq ").replace("comb.icmp cne ", "comb.icmp ne ")
    smt = run(
        "circt-opt",
        f"--construct-lec=first-module={oracle} second-module={native} insert-mode=none",
        "--convert-verif-to-smt",
        "--convert-hw-to-smt",
        "--convert-comb-to-smt",
        "--reconcile-unrealized-casts",
        "--canonicalize",
        data=ir,
    )
    query = run("circt-translate", "--export-smtlib", data=smt)
    result = run("z3", "-in", data=query).strip()
    if result != "unsat":
        raise SystemExit(f"{suffix} equivalence failed, solver returned {result}")
    print(f"PASS: {suffix} outputs and all {num_regs} next-state registers agree for all two-state inputs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument(
        "--native",
        type=Path,
        required=True,
        help="native BoomCluster.sv or directory containing the two standalone SV files",
    )
    parser.add_argument(
        "--prove", action="store_true", help="also prove both transition functions using CIRCT and Z3"
    )
    args = parser.parse_args()
    if args.prove:
        for name in ("circt-verilog", "circt-opt", "circt-translate", "z3"):
            tool(name)
    standalone = args.native.is_dir()
    if not standalone and args.native.resolve() == args.oracle.resolve():
        parser.error("Use separate files for upstream and native RTL")
    with tempfile.TemporaryDirectory(prefix="fc-native-") as tmp:
        work = Path(tmp)
        oracle = args.oracle.read_text()
        if not standalone:
            native = args.native.read_text()
        designs = []
        for kind in (AGE, RAS):
            if standalone:
                native = (args.native / f"{kind}.sv").read_text()
            pair = work / f"{kind}.sv"
            pair.write_text(adapt(oracle, kind, "Oracle") + adapt(native, kind, "Native", standalone))
            designs.append(pair)
        binary = work / "simulation"
        subprocess.run(
            [
                tool("iverilog"),
                "-g2012",
                "-DSYNTHESIS",
                "-s",
                "native_test",
                "-o",
                binary,
                *designs,
                HERE / "native.sv",
            ],
            check=True,
        )
        subprocess.run([tool("vvp"), binary], check=True)
        if args.prove:
            prove(designs[0], "Age", 2)
            prove(designs[1], "RAS", 35)


if __name__ == "__main__":
    try:
        main()
    except OSError as error:
        raise SystemExit(str(error)) from None
    except subprocess.CalledProcessError as error:
        raise SystemExit(f"{error.cmd[0]} failed with exit code {error.returncode}") from None
