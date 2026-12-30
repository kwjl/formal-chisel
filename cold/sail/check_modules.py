"""Schedule local Sail proofs in an isolated Lean module directory."""

import os
import re
import subprocess
import sys
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path


def schedule(scratch, inputs, workers):
    # File names and imports determine readiness only. Lean itself resolves
    # every import and checks every file using the fresh LEAN_PATH from setup.
    files = {}
    for path in inputs:
        name = path.stem
        if (path.suffix != ".lean" or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name)
                or name in files or name == "GeneratedCheck" or (scratch / (name + ".olean")).exists()):
            raise ValueError(f"Invalid or duplicate Lean module {name}")
        files[name] = path

    graph = TopologicalSorter()
    for name, path in files.items():
        # Local modules use single-component import names. External libraries
        # are supplied by the toolchain and the already built Sail model.
        imports = re.findall(r"^\s*(?:public\s+)?import\s+([\w.]+)", path.read_text(), re.MULTILINE)
        graph.add(name, *(dep for dep in imports if dep in files))
    graph.prepare()

    def check(name):
        path = files[name]
        subprocess.run(
            ["lean", "--tstack=400000", "-DwarningAsError=true", f"--root={path.parent}",
             "-o", scratch / (name + ".olean"), path],
            check=True,
        )

    # Prefer newly unblocked work. For independent roots launch the long
    # generated definitions early. Do not queue unbounded work on failure.
    running, ready = {}, []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while graph:
            ready.extend(sorted(graph.get_ready(), key=lambda k: files[k].stat().st_size))
            while ready and len(running) < workers:
                name = ready.pop()
                running[pool.submit(check, name)] = name
            for job in wait(running, return_when=FIRST_COMPLETED).done:
                job.result()
                graph.done(running.pop(job))


if __name__ == "__main__":
    workers = int(os.getenv("FC_SAIL_JOBS", "3"))
    if workers < 1:
        raise ValueError("FC_SAIL_JOBS must be a positive integer")
    schedule(Path(sys.argv[1]), [Path(arg) for arg in sys.argv[2:]], workers)
