"""Compare Yosys memory inference on the pinned original and reset-enabled RAM leaves.

Pass --yosys with the path to Yosys or yowasp-yosys. The report uses
yowasp-yosys==0.72.0.0.post1310. The XC7 experiment stops after memory
mapping and runs separately from the Lean proof and cold build timer.
"""

import argparse
from collections import Counter
from functools import cache
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from boom_power_boot import original_exports
import boom_reset


SCRIPT = """read_verilog -sv leaves.sv
proc
opt
memory -nomap
write_json inferred.json
synth_xilinx -family xc7 -run map_memory:map_ffram
write_json mapped.json
"""


def leaves(sources):
    # Count instances separately. Synthesis checks each distinct leaf once
    # with unconstrained input ports, without flattening or tying them off.
    modules = {name[:-3]: data for name, data in sources.items() if name.endswith(".sv")}
    memories = {name: data for name, data in modules.items() if b"Memory[0:" in data}
    counts = Counter()

    @cache
    def children(name):
        return [child.decode() for child in re.findall(rb"^  (\w+) +\w+ *\(\n", modules[name], re.M)]

    def visit(name):
        if name in memories:
            counts[name] += 1
        for child in children(name):
            if child in modules:
                visit(child)

    visit("BoomTile")
    if not memories or counts.keys() != memories.keys():
        raise ValueError("missing or unreachable memory module")
    return memories, counts


def write_cones(module):
    """Replace local net IDs by driver expressions grounded in named input bits."""
    inputs = {bit: (name, i) for name, port in module["ports"].items()
              if port["direction"] == "input" for i, bit in enumerate(port["bits"])}
    drivers = {bit: (name, port, i) for name, cell in module["cells"].items()
               for port, d in cell["port_directions"].items() if d == "output"
               for i, bit in enumerate(cell["connections"][port])}

    @cache
    def driver(name):
        cell = module["cells"][name]
        if cell["type"] not in ("$and", "$or", "$not", "$mux"):
            raise ValueError(f"unexpected write driver {cell['type']}")
        return cell["type"], cell["parameters"], {
            p: list(map(source, cell["connections"][p]))
            for p, d in cell["port_directions"].items() if d == "input"}

    def source(bit):
        if isinstance(bit, str):
            return bit
        if bit in inputs:
            return inputs[bit]
        name, port, i = drivers[bit]
        return driver(name), port, i

    return {p: list(map(source, bits)) for p, bits in module["cells"]["Memory"]["connections"].items()
            if p.startswith("WR_") or p == "RD_CLK"}


def infer(yosys, modules):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "leaves.sv").write_bytes(b"\n".join(modules[k] for k in sorted(modules)))
        (root / "memory.ys").write_text(SCRIPT)
        subprocess.run([yosys, "-q", "-s", "memory.ys"], cwd=root, check=True)
        cells = json.loads((root / "inferred.json").read_bytes())["modules"]
        mapped = json.loads((root / "mapped.json").read_bytes())["modules"]
    if cells.keys() != modules.keys() or mapped.keys() != modules.keys():
        raise ValueError("incomplete Yosys module set")
    results = {}
    for name, module in cells.items():
        memories = [n for n, c in module["cells"].items() if c["type"] == "$mem_v2"]
        if memories != ["Memory"]:
            raise ValueError(f"{name} lost inferred payload memory")
        params = module["cells"]["Memory"]["parameters"]
        if set(params["INIT"]) != {"x"} or set(params["WR_CLK_ENABLE"]) != {"1"}:
            raise ValueError(f"{name} has initialized storage or unclocked writes")
        kinds = Counter(c["type"] for c in mapped[name]["cells"].values())
        ram = {k: v for k, v in kinds.items() if k.startswith("RAM") or k == "$mem_v2"}
        if not ram:
            raise ValueError(f"{name} lacks a mapped or retained memory")
        results[name] = params, write_cones(module), ram
    return results


def compare(yosys, original, candidate):
    baseline, counts = leaves(original)
    reset, instances = leaves(candidate)
    if counts != instances:
        raise ValueError("memory hierarchy changed")
    old, new = infer(yosys, baseline), infer(yosys, reset)
    block, residual, changed = {}, [], {}
    storage = metadata = clocked = 0
    for name in sorted(old):
        params, cones, before = old[name]
        after = new[name][2]
        if new[name][:2] != (params, cones):
            raise ValueError(f"{name} memory parameters, clock or write logic changed")
        storage += counts[name] * int(params["SIZE"], 2) * int(params["WIDTH"], 2)
        metadata += counts[name] * sum(1 + int(n) for n in
            re.findall(rb"var logic \[(\d+):0\] fcValid_\d+;", reset[name]))
        clocked += "1" in params["RD_CLK_ENABLE"]
        if any(k.startswith("RAMB") for k in before):
            block[name] = before
        elif "$mem_v2" in before:
            residual.append(name)
        if before != after:
            # Changing the registered read address mux can select a
            # different distributed RAM. Block RAM must match exactly.
            if any(not k.startswith("RAM") or k.startswith("RAMB") for k in before.keys() | after.keys()):
                raise ValueError(f"{name} XC7 memory mapping changed from {before} to {after}")
            changed[name] = {"original": before, "reset": after}
    if not block or not metadata:
        raise ValueError("expected block RAM and validity metadata")
    return {"source_sha256": boom_reset.digest_split(original),
            "reset_sha256": boom_reset.digest_split(candidate),
            "definitions": len(old), "instances": sum(counts.values()),
            "payload_bits_per_tile": storage, "validity_bits_per_tile": metadata,
            "synchronous_read_definitions": clocked, "xc7_block_ram_per_definition": block,
            "xc7_distributed_definitions": len(old) - len(block) - len(residual),
            "xc7_distributed_changes": changed, "xc7_unmapped_definitions": residual}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--yosys", default="yosys" if shutil.which("yosys") else "yowasp-yosys")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    yosys = shutil.which(args.yosys)
    if not yosys:
        parser.error("install yosys or yowasp-yosys, or specify --yosys")
    yosys = Path(yosys).absolute()
    report = {"yosys": subprocess.check_output([yosys, "-V"], text=True).strip(),
              "scope": "Compare $mem_v2 parameters, clocks, write cones and XC7 memory mapping per leaf. "
                       "Counts precede whole-system optimization. No ASIC macro mapping or place and route.",
              "script": SCRIPT.splitlines()}
    with tempfile.TemporaryDirectory() as tmp:
        for kind, folder in zip(("hw", "firrtl"), original_exports(tmp), strict=True):
            original = boom_reset.read_split(folder)
            if boom_reset.digest_split(original) != boom_reset.ORIGINAL[kind]:
                raise ValueError(f"unexpected {kind} input")
            report[kind] = compare(yosys, original, boom_reset.transform_split(original))
            print(f"PASS {kind} {report[kind]['definitions']} memory definitions, "
                  f"{report[kind]['instances']} instances", flush=True)
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
