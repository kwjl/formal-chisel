"""Show a valid, accepted BOOM transfer depending on power-up state.

Reproduce on both 64-hart tile exports with zeroed state except for one CSR.
The two equal-value controls distinguish an architectural power-up dependence
from a backend difference. This is a simulation regression, independent of
the Lean proof of raw pin inequality.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from native_hw import ROOT, TOOLS, UPSTREAM, elaborate_tile

# Bind the replay to the same ordered synthesis inputs as BoomFullTrace.
DIGESTS = {
    "hw": "81d0905bf543c441ffb0bcd1f654981061203744f64f91380d4c6287b338485d",
    "firrtl": "9886529ce0b42c47cdc6403e1f22a88845e01149e58917d71eedf36f90e82288",
}


def _source(folder, kind):
    files = [f.removeprefix("./") for f in (folder / "filelist.f").read_text().splitlines()]
    if not files or any(Path(f).name != f or not f.endswith((".sv", ".v")) for f in files):
        raise ValueError("invalid BOOM RTL file list")
    rtl = b"\n".join((folder / name).read_bytes() for name in files)
    if hashlib.sha256(rtl).hexdigest() != DIGESTS[kind]:
        raise ValueError(f"unexpected ordered {kind} BOOM RTL for power-up replay")
    return rtl.decode()


def _simulation_copy(rtl):
    """Give these pinned synthesis exports explicit initial state for Icarus."""
    def initialize(match):
        # Module-scope registers and ascending unpacked RAMs only. No
        # assignments to wires, local temporaries, or subsequent updates.
        body = match[1]
        init = []
        for decl in re.findall(r"^  ((?:var logic|reg|logic) [^;]+);", body, re.M):
            variable = re.fullmatch(r"(?:var logic|reg|logic) *(?:\[\d+:\d+\])? +(\w+)"
                                    r"(?:\[(\d+):(\d+)\])?", decl)
            if not variable:
                raise ValueError(f"unexpected state declaration {decl}")
            name, lo, hi = variable.groups()
            if lo is None:
                init.append(f"{name} = '0;")
            elif int(lo) <= int(hi):
                init.append(f"for (integer i = {lo}; i <= {hi}; i++) {name}[i] = '0;")
            else:
                raise ValueError(f"unexpected RAM index order {decl}")
        if not init:
            return match[0]
        return body + "initial begin\n" + "\n".join(init) + "\nend\nendmodule"

    def locals_for_icarus(match):
        # Icarus rejects automatic block variables. These clocked blocks
        # contain no delays or reentry. Re-evaluate every local initializer
        # with a blocking assignment at block entry, in declaration order.
        declarations, assignments = [], []
        for part in match[0].strip().split(";")[:-1]:
            lhs, sep, rhs = part.strip().partition("=")
            decl = lhs.removeprefix("automatic ").strip()
            if not re.fullmatch(r"logic(?: *\[\d+:\d+\])* +\w+", decl):
                raise ValueError(f"unsupported local declaration {decl}")
            declarations.append(decl + ";")
            if sep:
                assignments.append(decl.split()[-1] + " =" + rhs + ";")
        return "\n".join(declarations + assignments) + "\n"

    rtl = re.sub(r"(?ms)^(module\s+.*?^)endmodule", initialize, rtl)
    return re.sub(r"(?:automatic logic[^;]*;\s*)+", locals_for_icarus, rtl)


def _check_program(work):
    """Compile the local generic evaluator, then check both traces in Lean."""
    sdk = ROOT / ".tools/sail/lean/bin"
    lean = sdk / "lean"
    plugin = work / ("RTLReplay.dylib" if sys.platform == "darwin" else "RTLReplay.so")
    shutil.copyfile(ROOT / "formal/RTLReplay.lean", work / "RTLReplay.lean")
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_ABORT_ON_PANIC="1")
    for cmd in (
        [lean, "-DwarningAsError=true", "-o", "RTLReplay.olean", "-c", "RTLReplay.c",
         "RTLReplay.lean"],
        [sdk / "leanc", "-O3", "-DLEAN_EXPORTING", "-fPIC", "-shared", "-o", plugin,
         "RTLReplay.c"],
        [lean, "-DwarningAsError=true", f"--plugin={plugin}", work / "BoomPowerBoot.lean"],
    ):
        subprocess.run(cmd, cwd=work, env=env, check=True)


def _program(work, kind, rtl):
    raw = subprocess.check_output(
        [TOOLS / "circt-lean", "--transition", "--signature", "--replay", "BoomTile", kind, "-"],
        input=rtl.encode())
    head, ops = raw.split(b"\n", 1)
    signature = json.loads(head)
    state = signature["state"]
    if (signature["clock"] != "clock" or len(dict(state)) != len(state)
            or dict(state).get("core.csr.reg_mscratch") != 64):
        raise ValueError(f"wrong {kind} clock or scratch register")
    (work / f"{kind}.abi.json").write_bytes(head + b"\n")
    (work / f"{kind}.widths").write_text(" ".join(str(w) for _, w in state))
    (work / f"{kind}.ops").write_bytes(ops)
    return signature


def _harness(signatures):
    # The input waveform and the checks of accepted A and D beats are
    # written against an ordered ABI. Never silently reindex the ports.
    inputs = """auto_buffer_out_a_ready auto_buffer_out_b_bits_address
        auto_buffer_out_b_bits_corrupt auto_buffer_out_b_bits_data auto_buffer_out_b_bits_mask
        auto_buffer_out_b_bits_opcode auto_buffer_out_b_bits_param auto_buffer_out_b_bits_size
        auto_buffer_out_b_bits_source auto_buffer_out_b_valid auto_buffer_out_c_ready
        auto_buffer_out_d_bits_corrupt auto_buffer_out_d_bits_data auto_buffer_out_d_bits_denied
        auto_buffer_out_d_bits_opcode auto_buffer_out_d_bits_param auto_buffer_out_d_bits_sink
        auto_buffer_out_d_bits_size auto_buffer_out_d_bits_source auto_buffer_out_d_valid
        auto_buffer_out_e_ready auto_hartid_in auto_int_local_in_0_0 auto_int_local_in_1_0
        auto_int_local_in_1_1 auto_int_local_in_2_0 auto_int_local_in_3_0 auto_reset_vector_in
        reset""".split()
    ports = {k: signatures["hw"][k] for k in ("inputs", "outputs")}
    outs = [n for n, _ in ports["outputs"]]
    a = ["auto_buffer_out_a_bits_" + n for n in
         ("address", "corrupt", "data", "mask", "opcode", "param", "size", "source")]
    if ([n for n, _ in ports["inputs"]] != inputs or len(outs) != 58 or outs[:8] != a or
            outs[8] != "auto_buffer_out_a_valid" or outs[18] != "auto_buffer_out_d_ready" or
            any(ports[k] != signatures["firrtl"][k] for k in ports)):
        raise ValueError("unexpected BOOM replay interface")
    template = (ROOT / "formal/BoomPowerBoot.lean.in").read_text()
    for kind, abi in signatures.items():
        idx = abi["state"].index(["core.csr.reg_mscratch", 64])
        template = template.replace("@" + kind.upper() + "_INDEX@", str(idx))
    for k, pins in ports.items():
        template = template.replace("@" + k.upper() + "@", "#" + str([w for _, w in pins]))
    return template.replace("@PORTS@", json.dumps(ports)).replace("@DIGESTS@", json.dumps(DIGESTS))


def compare_power_boot(native, reference, proofs):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        sources = {kind: _source(folder, kind)
                   for kind, folder in (("hw", native), ("firrtl", reference))}
        signatures = {kind: _program(work, kind, rtl) for kind, rtl in sources.items()}
        (work / "BoomPowerBoot.lean").write_text(_harness(signatures))
        _check_program(work)
        print("PASS Lean independent stores at cycle 94 and both matched controls", flush=True)
        bench = Path(__file__).resolve().with_suffix(".sv")
        for kind, rtl in sources.items():
            (work / "tile.sv").write_text(_simulation_copy(rtl))
            subprocess.run(["iverilog", "-g2012", "-DSYNTHESIS", "-s", "test", "-o", "sim",
                            bench, "tile.sv"], check=True, cwd=work, timeout=180)
            for value in (0, 73):
                output = subprocess.check_output(["vvp", "sim", f"+scratch={value:x}"],
                                                 cwd=work, timeout=120, text=True)
                expected = f"STORE cycle=94 data={value:08x}"
                if expected not in output.splitlines():
                    raise AssertionError(output)
                print(f"PASS {kind} mscratch={value} {expected}", flush=True)
        proofs.mkdir(parents=True, exist_ok=True)
        for pattern in ("*.ops", "*.widths", "*.abi.json", "*.lean"):
            for f in work.glob(pattern):
                shutil.copyfile(f, proofs / f.name)


def fresh(root, proofs):
    design = root / "design"
    elaborate_tile("boom", 64, design, root, UPSTREAM, False)
    events = design / "events.fcb"
    native, reference = root / "native", root / "reference"
    native.mkdir()
    reference.mkdir()
    command = [TOOLS / "direct", events, "hw-graph", "--separate-always", "--observe-map",
               ROOT / "formal/NativeObservations.json"]
    report = json.loads(subprocess.check_output(command, cwd=native))
    if report["backend"] != "hw" or report["fallback"]:
        raise ValueError("expected native BOOM synthesis")
    subprocess.run([TOOLS / "direct", events, "release", "--separate-always"], cwd=reference, check=True)
    compare_power_boot(native, reference, proofs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path)
    parser.add_argument("--reference", type=Path)
    parser.add_argument("--proofs", type=Path, default=ROOT / "build/native-hw/power")
    args = parser.parse_args()
    if args.native and args.reference:
        compare_power_boot(args.native, args.reference, args.proofs)
    elif args.native or args.reference:
        parser.error("supply both split export directories or neither")
    else:
        with tempfile.TemporaryDirectory() as tmp:
            fresh(Path(tmp), args.proofs)
