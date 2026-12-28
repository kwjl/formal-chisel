#!/usr/bin/env python3
"""Offline developer tool. Reproduce the Vexii native source specialization."""

import argparse
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "chipyard"))
import vexii
from lift_spinal import lift


def insert_phase(work, vex, files, args):
    main = vex / "src/main/scala/vexiiriscv/Generate.scala"
    head, tail = main.read_text().split("object GenerateTilelink extends App {")
    setup = "  val sc = SpinalConfig()"
    phase = ("  sc.phasesInserters += { phases => "
             "phases.insert(phases.size - 1, new spinal.core.internals.Port) }")
    driver = work / main.name
    driver.write_text(head + "object GenerateTilelink extends App {" +
                      tail.replace(setup, setup + "\n" + phase, 1))
    files[files.index(main)] = driver
    files.append(HERE / "Port.scala")
    # The CPU plugins require endpoints to select supported bus operations.
    # Their physical attribute checks are replaced by native VexiiPma.
    for base, size, main, exe in ((0x80000000, 0x10000000, 1, 1), (0x10000, 0x10000, 0, 1),
                                  (0x2000000, 0x10000, 0, 0), (0xc000000, 0x4000000, 0, 0)):
        args.extend(["--region", f"base={base:X},size={size:X},main={main},exe={exe}"])
    return files, args


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    dest = parser.parse_args().destination
    if dest.exists():
        parser.error("Choose a fresh path for the new source port")
    with tempfile.TemporaryDirectory() as tmp:
        vexii.generate(Path(tmp), vexii.command(), migration=insert_phase)
        lift(Path(tmp) / "port", dest)
