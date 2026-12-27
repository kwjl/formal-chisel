#!/usr/bin/env python3
"""Check the actual BOOM instance count and constant IDs after SystemVerilog elaboration."""
import argparse
import os
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sv", type=Path, default=Path("build/boom/BoomCluster.sv"))
parser.add_argument("--cores", type=int, default=64)
args = parser.parse_args()
local = Path(".tools/circt/bin/circt-verilog")
compiler = os.environ.get("CIRCT_VERILOG", str(local) if local.is_file() else "circt-verilog")
cmd = [compiler, "--import-only", "--top", "BoomCluster", "-DSYNTHESIS", str(args.sv)]
# Only the top's local SSA names are meaningful in the ID lookup.
top = False
values, instances = {}, {}
id_ports = set()
with subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True) as run:
    for line in run.stdout:
        if line.startswith("  moore.module "):
            top = line.startswith("  moore.module @BoomCluster(")
        if not top:
            if 'moore.instance' in line and re.search(r"io_hartid: %\w+: !moore.l10\b", line):
                id_ports.update(re.findall(r"@(CSRFile|BoomCore)\(", line))
            continue
        constant = re.match(r"\s*(%\w+) = moore.constant (-?\d+) : l10$", line)
        if constant:
            values[constant[1]] = int(constant[2]) % 1024
        if 'moore.instance' in line and '@BoomTile(' in line:
            name = re.search(r'moore.instance "harts_(\d+)\.tile"', line)
            port = re.search(r'auto_hartid_in: (%\w+): !moore.l10\b', line)
            if not name or not port or int(name[1]) in instances:
                raise SystemExit("Unexpected or duplicate tile instance")
            instances[int(name[1])] = values.get(port[1])
    if run.wait():
        raise SystemExit("SystemVerilog elaboration failed")
if instances != {i: i for i in range(args.cores)}:
    raise SystemExit(f"Expected IDs 0 through {args.cores - 1}, observed {instances}")
if id_ports != {"BoomCore", "CSRFile"}:
    raise SystemExit(f"Missing 10-bit ID ports, found {id_ports}")
print(f"PASS: elaborated {args.cores} BOOM tiles with unique IDs and checked core/CSR port widths")
