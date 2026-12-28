#!/usr/bin/env python3
"""Compare an edited Large BOOM generator with an independent Scala elaboration."""

import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold"))
import prepare

BOOM = Path("boom/src/main/scala/v4")
ROCKET = Path("rocket-chip/src/main/scala/rocket")
FLOAT = Path("hardfloat/hardfloat/src/main/scala")
# These intentionally change the circuit. They are test inputs only and must
# never be installed in the source trees used by the benchmark or boot tests.
EDITS = (
    (
        BOOM / "exu/core.scala",
        "io.ifu.redirect_val         := false.B",
        "io.ifu.redirect_val         := true.B",
    ),
    (
        BOOM / "exu/rob.scala",
        "will_commit(w)       := can_commit(w) &&",
        "will_commit(w)       := can_commit(w) ||",
    ),
    (
        BOOM / "lsu/lsu.scala",
        "val clear_store     = WireInit(false.B)",
        "val clear_store     = WireInit(true.B)",
    ),
    (
        BOOM / "lsu/dcache.scala",
        "mshrs.io.fence_rdy && !s1_valid.reduce",
        "mshrs.io.fence_rdy || !s1_valid.reduce",
    ),
    (
        BOOM / "ifu/fetch-target-queue.scala",
        "val first_empty = RegInit(true.B)",
        "val first_empty = RegInit(false.B)",
    ),
    (
        ROCKET / "PMP.scala",
        "cur.cfg.r := aligned && (pmp.cfg.r || ignore)",
        "cur.cfg.r := aligned && (pmp.cfg.r && ignore)",
    ),
    (ROCKET / "CSR.scala", "ECALL->       List(Y,N,N,N,N,N,N,N,N)", "ECALL->       List(N,Y,N,N,N,N,N,N,N)"),
    (FLOAT / "MulAddRecFN.scala", "rawA.sign ^ rawB.sign ^ io.op(1)", "rawA.sign ^ rawB.sign ^ io.op(0)"),
    (
        BOOM / "exu/register-read/regfile.scala",
        "use_port || port_issued(j)",
        "use_port && port_issued(j)",
    ),
    (
        BOOM / "lsu/dcache.scala",
        "io.write.bits.way_en(w) && io.write.valid",
        "io.write.bits.way_en(w) || io.write.valid",
    ),
    (FLOAT / "CompareRecFN.scala", "io.lt := ordered && ordered_lt", "io.lt := ordered || ordered_lt"),
    (
        ROCKET.parent / "tilelink/WidthWidget.scala",
        "out.e.valid := in.e.valid",
        "out.e.valid := false.B",
    ),
)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check(tmp):
    source = tmp / "sources"
    prepare.sources(source, native=True)
    events = tmp / "events.fcb"
    report = tmp / "negotiation.json"

    def native():
        events.unlink(missing_ok=True)
        subprocess.run(
            [
                prepare.GEN / "chisel",
                "--hybrid",
                source,
                ROOT / "cold/src/main/scala/Elaborate.scala",
                ROOT / "cold/meta/large.json",
                report,
                events,
            ],
            cwd=tmp,
            check=True,
        )
        config = json.loads(report.read_text())
        if config["portedClasses"] or len(set(config["generatedClasses"])) != 192:
            raise SystemExit("Unexpected generator coverage")
        return digest(events)

    # Check that each edit changes the native result before checking all the
    # changes together against the JVM. Neither side gets an old circuit file.
    previous = native()
    for path, before, after in EDITS:
        f = source / path
        code = f.read_text()
        if before not in code:
            raise SystemExit(f"Missing edit point in {path}")
        f.write_text(code.replace(before, after, 1))
        actual = native()
        if actual == previous:
            raise SystemExit(f"Edit had no effect in {path}")
        previous = actual
    events.unlink()

    # Compile only the edited classes, putting their directory first in the
    # reference class path. This test is independent of the timed cold builds.
    classes = tmp / "classes"
    classes.mkdir()
    java = (prepare.GEN / "java").read_text().strip()
    cp = (prepare.GEN / "classpath").read_text().strip()
    jars = [prepare.MAVEN / row.split()[1] for row in (prepare.HERE / "maven.lock").read_text().splitlines()]
    plugin = next(j for j in jars if j.name.startswith("chisel-plugin_"))
    subprocess.run(
        [
            java,
            "-Xmx10g",
            "-cp",
            prepare.classpath(jars),
            "scala.tools.nsc.Main",
            "-classpath",
            cp,
            f"-Xplugin:{plugin}",
            "-Ymacro-annotations",
            "-language:reflectiveCalls",
            "-language:experimental.macros",
            "-language:implicitConversions",
            "-d",
            classes,
            *dict.fromkeys(source / path for path, _, _ in EDITS),
        ],
        cwd=tmp,
        check=True,
    )
    subprocess.run(
        [java, "-cp", str(classes) + os.pathsep + cp, "cold.Elaborate", events, "--direct"],
        cwd=tmp,
        check=True,
    )
    oracle = digest(events)
    if previous != oracle:
        raise SystemExit(f"Edited Chisel events differ. Native {previous}, Scala {oracle}")
    print(f"PASS: {len(EDITS)} cumulative source edits, matching full Scala Chisel event SHA-256 {oracle}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="fc-datapath-") as tmp:
        check(Path(tmp))
