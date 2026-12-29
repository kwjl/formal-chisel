"""Boot a generated single-CVA6 product in Verilator using its exact RTL file list."""

import argparse
import json
from pathlib import Path

from adapter_boot import simulate


def boot(product):
    bus = json.loads((product / "fabric.json").read_text())
    cpu = bus.get("adapters", {}).get("CVA6", {})
    edge = bus["edges"][0]
    if (
        bus["tiles"] != ["CVA6"]
        or cpu.get("top") != "CoherentCVA6"
        or edge.get("protocol") != "axi4wt"
        or edge.get("wordBytes") != 8
        or edge.get("idBits") != 4
        or edge["hasBCE"]
        or edge["endSourceId"] != cpu["depth"]
        or edge["endSourceId"] < 2
    ):
        raise ValueError("expected one CVA6 with a nonblocking 64-bit AXI4 edge")
    simulate(product, Path(__file__).resolve().with_suffix(".sv"), "PASS CVA6 AXI4 boot")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("product", type=Path, help="output of examples/products/cva6-axi.yaml")
    boot(parser.parse_args().product)
