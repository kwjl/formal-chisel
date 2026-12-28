"""Exercise a dirty line handoff with real CPUs in two generated products."""

import argparse
import json
from pathlib import Path

from adapter_boot import simulate


def boot(product):
    bus = json.loads((product / "fabric.json").read_text())
    layouts = {("IbexTLC", "IbexTLC"): [1, 0], ("IbexTLC", "CVA6", "rocket"): [1, 2, 0]}
    if layouts.get(tuple(bus["tiles"])) != [e["sinkPort"] for e in bus["edges"][:-1]]:
        raise ValueError("expected the ibex-tlc or tlc-axi example")
    simulate(product, Path(__file__).resolve().with_suffix(".sv"), "PASS TL-C dirty handoff")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("product", type=Path)
    boot(parser.parse_args().product)
