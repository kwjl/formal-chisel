"""Replay reset, CSR reads and a full-width write on both BOOM backends."""

import argparse
from concurrent.futures import ThreadPoolExecutor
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
from boom_reset import DIGESTS, apply_reset

RELEASE_DELAY = 1  # Internal reset edge after the last external reset edge.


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
        power = """$test$plusargs("fill") ? '1 : '0"""
        for decl in re.findall(r"^  ((?:var logic|reg|logic) [^;]+);", body, re.M):
            variable = re.fullmatch(r"(?:var logic|reg|logic) *(?:\[\d+:\d+\])? +(\w+)"
                                    r"(?:\[(\d+):(\d+)\])?", decl)
            if not variable:
                raise ValueError(f"unexpected state declaration {decl}")
            name, lo, hi = variable.groups()
            if lo is None:
                init.append(f"{name} = {power};")
            elif int(lo) <= int(hi):
                init.append(f"for (integer i = {lo}; i <= {hi}; i++) {name}[i] = {power};")
                # Icarus lacks whole-array nonblocking assignments. Expand
                # the zero assignment in place, preserving edge and guard.
                body = re.sub(rf"\b{name}\s*<=\s*'\{{\s*default:\s*'0\s*\}};",
                              f"for (integer i = {lo}; i <= {hi}; i++) {name}[i] <= '0;", body)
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
    ):
        subprocess.run(cmd, cwd=work, env=env, check=True)
    cmd = [lean, "-DwarningAsError=true", f"--plugin={plugin}", work / "BoomPowerBoot.lean"]
    result = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE, text=True)
    traces = {"readM": [], "readS": [], "writeM": []}
    for line in result.stdout.splitlines():
        if line.startswith("PINS "):
            _, name, cycle, value = line.split()
            traces[name].append((int(cycle), int(value)))
        else:
            print(line)
    result.check_returncode()
    return traces


def _program(work, kind, rtl):
    raw = subprocess.check_output(
        [TOOLS / "circt-lean", "--transition", "--signature", "--replay", "BoomTile", kind, "-"],
        input=rtl.encode())
    head, ops = raw.split(b"\n", 1)
    signature = json.loads(head)
    state = signature["state"]
    if (signature["clock"] != "clock" or len(dict(state)) != len(state)
            or any(dict(state).get("core.csr.reg_" + name) != 64
                   for name in ("mscratch", "sscratch"))):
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
        for letter in ("m", "s"):
            idx = abi["state"].index([f"core.csr.reg_{letter}scratch", 64])
            template = template.replace(f"@{kind.upper()}_{letter.upper()}@", str(idx))
    template = template.replace("@RELEASE_DELAY@", str(RELEASE_DELAY))
    for k, pins in ports.items():
        template = template.replace("@" + k.upper() + "@", "#" + str([w for _, w in pins]))
    return template.replace("@PORTS@", json.dumps(ports)).replace("@DIGESTS@", json.dumps(DIGESTS))


def _check_simulation(work, kind, test, value, expected_trace):
    write = test == "writeM"
    data = 2**64 - 1 if write else 0
    last = (95 if write else 94) + RELEASE_DELAY
    cmd = ["vvp", "sim", "+" + test, f"+scratch={value:x}"]
    if write and value:
        cmd.append("+fill")
    result = subprocess.run(cmd, cwd=work, timeout=120, text=True, stdout=subprocess.PIPE)
    lines = result.stdout.splitlines()
    expected = f"STORE cycle={last} data={data:016x}"
    if result.returncode or expected not in lines:
        raise AssertionError((kind, cmd, lines[-3:]))
    trace = []
    for line in lines:
        if line.startswith("PINS "):
            _, cycle, bits = line.split()
            trace.append((int(cycle), int(bits, 16)))
    if len(trace) != last + 1 or trace != expected_trace:
        raise AssertionError((kind, cmd, "Icarus and Lean pin traces differ"))
    print(f"PASS {kind} {test} initial=0x{value:x} {expected} and all 58 pins", flush=True)


def compare_power_boot(native, reference, proofs):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        sources = {kind: _source(folder, kind)
                   for kind, folder in (("hw", native), ("firrtl", reference))}
        # Independent imports write disjoint files. Keep the peak at two
        # translators, or two simulations of the same compiled executable.
        with ThreadPoolExecutor(max_workers=2) as pool:
            jobs = {k: pool.submit(_program, work, k, rtl) for k, rtl in sources.items()}
            signatures = {k: job.result() for k, job in jobs.items()}
        (work / "BoomPowerBoot.lean").write_text(_harness(signatures))
        traces = _check_program(work)
        print("PASS Lean BOOM reset, scratch stores, write/readback and full pin traces", flush=True)
        # Reuse the same compiled evaluator, ordered ABI and decoded graphs.
        # The universal proof makes no assumptions about the boot programs.
        import check_reset_replay
        check_reset_replay.check(work, signatures, DIGESTS)
        bench = Path(__file__).resolve().with_suffix(".sv")
        outputs = signatures["hw"]["outputs"]
        pins = ", ".join("dut." + name for name, _ in outputs)
        width = sum(w for _, w in outputs)
        (work / "pins.svh").write_text(f"wire [{width-1}:0] pins = {{{pins}}};\n")
        for kind, rtl in sources.items():
            (work / "tile.sv").write_text(_simulation_copy(rtl))
            subprocess.run(["iverilog", "-g2012", "-DSYNTHESIS", "-s", "test", "-o", "sim",
                            f"-Ptest.RELEASE_DELAY={RELEASE_DELAY}", bench, "tile.sv"],
                           check=True, cwd=work, timeout=180)
            with ThreadPoolExecutor(max_workers=2) as pool:
                jobs = [pool.submit(_check_simulation, work, kind, test, value, trace)
                        for test, trace in traces.items()
                        for value in (0, 2**64 - 1 if test == "writeM" else 73)]
                for job in jobs:
                    job.result()
        proofs.mkdir(parents=True, exist_ok=True)
        for pattern in ("*.ops", "*.widths", "*.abi.json", "*.lean"):
            for f in work.glob(pattern):
                shutil.copyfile(f, proofs / f.name)


def exports(root):
    """Elaborate once, emit both split tiles and apply the common reset policy."""
    root = Path(root).resolve()
    root.mkdir(parents=True, exist_ok=True)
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
    apply_reset(native)
    apply_reset(reference)
    return native, reference


def fresh(root, proofs):
    compare_power_boot(*exports(root), proofs)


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
