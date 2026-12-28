"""Boot a generated Ibex + Big Rocket product in Verilator using its exact RTL file list."""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


def boot(product, *, family="Ibex"):
    bus = json.loads((product / "fabric.json").read_text())
    edges = bus["edges"][:-1]
    if (bus["tiles"] != [family, "rocket"] or "peripheral" in bus or
            [(e["source"], e["sinkPort"], e["hasBCE"]) for e in edges] !=
            [("tile0", 1, False), ("tile1", 0, True)] or edges[0].get("wordBytes") != 4):
        raise ValueError("expected Ibex and Big Rocket with portOrder [1, 0] and no peripheral")
    simulate(product, Path(__file__).resolve().with_suffix(".sv"), "PASS Ibex + Rocket boot")


def simulate(product, bench, success):
    verilator = shutil.which(os.environ.get("VERILATOR", "verilator"))
    if not verilator:
        raise FileNotFoundError("set VERILATOR to the Verilator 5 executable")
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([Path(verilator).absolute(), "--binary", "--timing", "-j", "4",
                        "-DSYNTHESIS", "--top-module", "test", "-Wno-fatal",
                        "-Wno-PINMISSING", "-Wno-TIMESCALEMOD", "--Mdir", tmp,
                        "-f", "filelist.f", bench], cwd=product, check=True)
        simulation = subprocess.run([Path(tmp) / "Vtest"], stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, cwd=tmp,
                                    timeout=60, check=False)
        if simulation.returncode or success not in simulation.stdout:
            raise AssertionError(simulation.stdout)
        print(simulation.stdout.splitlines()[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("product", type=Path, help="output of examples/products/ibex-rocket.yaml")
    boot(parser.parse_args().product)
