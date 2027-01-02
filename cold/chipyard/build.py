#!/usr/bin/env python3
"""Build selected standalone CPUs or opt into Scala ChipyardSystem elaboration."""

import argparse
import functools
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

import licensing
from sources import EXTERNAL, ROOT, circt_verilog, external_root

SODOR = {"sodor1": (1, 2), "sodor2": (2, 2), "sodor3": (3, 2),
         "sodor3-single": (3, 1), "sodor5": (5, 2), "sodor-ucode": (0, 1)}
COHERENT_TILES = ("boom3", "shuttle", "shuttle3", "vexii")
NATIVE = ("rocket", "boom", "ibex", "cva6", *SODOR, *COHERENT_TILES)
NATIVE_SYSTEM = SYSTEM = (*NATIVE, "mixed")


def public(names):
    return tuple(core for core in names if core not in EXTERNAL)


def configurations(args):
    allowed = SYSTEM if args.system_reference else NATIVE_SYSTEM if args.native_system else NATIVE
    if not (args.system_reference or args.native_system) and (args.harts is not None or args.include_boom64):
        raise ValueError("--harts and --include-boom64 require --native-system or --system-reference")
    jobs = []
    for core in args.cores or public(allowed):
        if core in EXTERNAL:
            external_root()
        if core not in allowed:
            option = "--native-system" if core in NATIVE_SYSTEM else "--system-reference"
            raise ValueError(f"{core} requires {option}. Available choices here are {', '.join(allowed)}")
        if args.system_reference or args.native_system:
            n = args.harts if args.harts is not None else (2 if core == "mixed" else 1)
            single = core in SODOR or (args.native_system and core in ("ibex", "cva6"))
            if not 1 <= n <= 64 or (single and n != 1) or (core == "mixed" and n < 2):
                raise ValueError(f"Invalid hart count {n} for {core}")
        else:
            n = 64 if core in ("boom", "rocket") else 1
        jobs.append((core, n))
    if args.include_boom64:
        jobs.insert(0, ("boom", 64))
    return list(dict.fromkeys(jobs))


# When proof modules already run in parallel, nested Lean elaboration
# spends more CPU and heap on the independent RTL cones. Keep asynchronous
# elaboration on the long dependency chains through Network and Reply.
_ASYNC_MODULES = frozenset(name + ".lean" for name in (
    "Slot", "Routing", "Selection", "Transaction",
    "AXILive", "Progress", "Network", "Composition", "Transfer", "GrantOrder", "Collector", "Match",
    "Probe", "Transit", "ProbeClock", "ReplyRoute", "ReplyManager", "Reply",
    "Global", "Latest", "LoadGrant",
))


def module_mode():
    value = os.getenv("FC_LEAN_MODULES", "0")
    if value not in ("0", "1"):
        raise ValueError("FC_LEAN_MODULES must be 0 or 1")
    return value == "1"


# In module mode importing all of Init also loads unrelated libraries, e.g.
# GrindInstances, into every parallel worker. All of the product modules
# already import the BitVec/SAT library directly or through another proof.
# Keep the remaining tactic, arithmetic and list imports explicit and local.
MODULE_HEADER = """module
prelude
import Init.TacticsExtra
import Init.ByCases
import Init.PropLemmas
import Init.Data.List.Range
import Init.Data.List.Nat.Range
import Init.Data.List.Count
import Init.Data.List.Pairwise
import Init.Data.Nat.Dvd
"""


def module_source(code, *, compact=True):
    """Expose generated definitions for unfolding without importing private proof data."""
    header = re.match(r"(?:(?:meta )?import [\w.]+(?:\n|$))+", code)
    if not header:
        raise ValueError("Expected a generated Lean import header")
    imports = "".join("public " + line + "\n" for line in header[0].splitlines())
    # The shared templates also target 4.19. Only the unused-simp-argument
    # lint differs between these releases. Tactic and kernel errors are fatal.
    return ((MODULE_HEADER if compact else "module\n") + imports + "@[expose] public section\n"
            "set_option linter.unusedSimpArgs false\n" + code[header.end():])


_sdk_lock = threading.Lock()


@functools.cache
def _sdk_imports(lib):
    """Resolve installed library paths once per generator invocation."""
    # Lean's CLI otherwise eagerly maps server and private data for every
    # transitive dependency. The module header uses ordinary/public imports,
    # so only the exported object and optional interpreter IR are needed.
    # Supply paths only. Lean still resolves the imports from the source and
    # loads all generated dependencies from this build's fresh LEAN_PATH.
    # Each Lean process parses this JSON independently. Keep paths
    # relative to the fixed subprocess cwd and give hints for just the
    # common import tree. Missing hints always use Lean's own resolver.
    base = lib.relative_to(ROOT) if lib.is_relative_to(ROOT) else lib
    src = lib.parents[1] / "src/lean"
    paths = {}
    todo = ["Std.Tactic.BVDecide", *re.findall(r"^import (\S+)", MODULE_HEADER, re.M)]
    try:
        while todo:
            name = todo.pop()
            if name in paths or not name.startswith(("Init.", "Std.")):
                continue
            stem = name.replace(".", "/")
            obj = base / stem
            paths[name] = [str(obj) + ".olean", str(obj) + ".ir"]
            # Look only at complete lines on the first page. Later
            # imports still work through Lean's normal module search.
            with (src / (stem + ".lean")).open("rb") as stream:
                header = stream.read(4096).rpartition(b"\n")[0].decode()
            # An ordinary module import reexports only public dependencies.
            # Let Lean locate any private dependencies needed by metaprograms
            # instead of asking every worker to parse hints for those files.
            todo.extend(re.findall(r"^public (?:meta )?import (?:all )?([.\w]+)", header, re.M))
    except (OSError, UnicodeError):
        # The binary-only distribution need not contain standard sources.
        paths.clear()
        for namespace in ("Init", "Std"):
            for obj in (lib / namespace).rglob("*.olean"):
                stem = obj.relative_to(lib).with_suffix("")
                paths[".".join(stem.parts)] = [str(base / stem) + ext for ext in (".olean", ".ir")]
    return json.dumps(paths, separators=(",", ":"))


def release_module_scratch(out, filename):
    """Retain the public object for ordinary imports in a temporary proof DAG."""
    if not module_mode() or os.getenv("LEAN") or os.getenv("LEAN_SYSROOT"):
        return
    # The pinned compiler opportunistically opens every adjacent part,
    # including server and private sections, even on an ordinary import.
    # Generated fabric modules import neither private nor meta declarations.
    # Keep this scoped to the transient DAG, never to published Lean packages.
    path = out / filename
    for suffix in (".olean.private", ".olean.server", ".ir"):
        path.with_suffix(suffix).unlink(missing_ok=True)


class _ProductDriver:
    """Bound SDK lifetime to a short sequence of checks in one fresh product."""

    # The SDK retains mapped import regions until process exit. Bound the
    # number of generated import graphs even under a continuously full queue.
    batch_size = 4
    idle_seconds = 0.005

    def __init__(self, sdk, binary):
        self.folder = binary.parent.parent
        setup = binary.parent / "imports.json"
        with _sdk_lock:
            hints = _sdk_imports(sdk / "lib/lean")
        setup.write_text('{"isModule":true,"options":{},"plugins":[],"dynlibs":[],"name":"Check",'
                         '"importArts":' + hints + '}')
        self.argv = [binary, sdk, setup, self.folder]
        self.lock = threading.Lock()
        self.idle = {}

    @staticmethod
    def _stop(worker):
        # Close stdin to terminate the checker, then reap it and close stdout.
        with worker:
            pass

    def _release(self, token):
        with self.lock:
            ready = self.idle.pop(token, None)
        if ready:
            self._stop(ready[0])

    def check(self, path, env, export):
        # Reuse a waiting process only for immediately ready work. The proof
        # scheduler temporarily shrinks its worker budget at peak memory.
        with self.lock:
            if self.idle:
                _, (worker, remaining, timer) = self.idle.popitem()
                timer.cancel()
            else:
                worker = None
        if worker is None:
            worker = subprocess.Popen(self.argv, cwd=ROOT, env=env, text=True,
                                      stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT)
            remaining = self.batch_size
        try:
            # Bind the response to this request even if Lean prints a
            # diagnostic or a #eval result before reporting completion.
            ticket = os.urandom(32).hex() + "\n"
            mode = "export" if export else "terminal"
            worker.stdin.write(f"{path.stem} {mode} {ticket}")
            worker.stdin.flush()
            output = []
            for line in worker.stdout:
                if line.endswith(ticket):
                    output.append(line[:-len(ticket)])
                    break
                output.append(line)
            else:
                log = "".join(output)
                sys.stderr.write(log)
                worker.stdin.close()
                raise subprocess.CalledProcessError(worker.wait() or 1, self.argv, output=log, stderr="")
            sys.stdout.write("".join(output))
        except BaseException:
            self._stop(worker)
            raise
        if remaining == 1:
            self._stop(worker)
            if worker.returncode:
                raise subprocess.CalledProcessError(worker.returncode, self.argv)
            return
        token = object()
        timer = threading.Timer(self.idle_seconds, self._release, (token,))
        with self.lock:
            self.idle[token] = worker, remaining - 1, timer
        timer.start()


def _checker_setup(sdk, source, folder):
    """Limit the checker's compiler imports to the parts Lean needs."""
    # This is a separate import graph from the proofs. The checker uses
    # private SDK state for import validation and worker isolation. Leave
    # the entire 'import all' closure to Lean's default resolver, including
    # the private and server sections. No generated module goes in this map.
    private = set()
    todo = [source]
    imports = re.compile(r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+all\s+([.\w]+)", re.M)
    try:
        while todo:
            for name in imports.findall(todo.pop()):
                if name not in private:
                    private.add(name)
                    path = sdk / "src/lean" / (name.replace(".", "/") + ".lean")
                    todo.append(path.read_text())
    except (OSError, UnicodeError):
        # A binary-only distribution can still run the stock compiler.
        return []
    lib = str(sdk / "lib/lean")
    paths = {}
    for namespace in ("Lean", "Init", "Std"):
        for directory, _, files in os.walk(os.path.join(lib, namespace)):
            prefix = os.path.relpath(directory, lib).replace(os.sep, ".") + "."
            for filename in files:
                if not filename.endswith(".olean"):
                    continue
                stem = filename.removesuffix(".olean")
                name = prefix + stem
                if name not in private:
                    path = os.path.join(directory, stem)
                    paths[name] = [path + ".olean", path + ".ir"]
    setup = folder / "compiler.json"
    setup.write_text(json.dumps(dict(isModule=True, options={}, plugins=[], dynlibs=[],
                                     name="ProductCheck", importArts=paths), separators=(",", ":")))
    return ["--setup=" + str(setup)]


def product_checker(out):
    """Build a fresh, public-export-only Lean driver inside the measured job."""
    sdk = ROOT / ".tools/sail/lean"
    leanc = sdk / "bin/leanc"
    if (not module_mode() or os.getenv("LEAN") or os.getenv("LEAN_SYSROOT") or
            os.getenv("FC_LEAN_ELAB_ASYNC", "auto") != "auto" or
            os.getenv("FC_LEAN_JOBS") == "1" or not leanc.is_file() or not os.access(leanc, os.X_OK)):
        return lean
    # The linker runs inside this folder, while proof subprocesses run at
    # ROOT. Both must refer to the same executable for relative output paths.
    folder = out.resolve() / "checker"
    folder.mkdir()
    source = (ROOT / "formal/ProductCheck.lean.in").read_text()
    (folder / "ProductCheck.lean").write_text(source)
    # leanc treats an empty LEAN_SYSROOT as "/" when locating clang.
    env = dict(os.environ, LEAN_SYSROOT=str(sdk), LEAN_PATH=str(folder), LEAN_ABORT_ON_PANIC="1")
    # Keep the SDK's optimized code. The single-use wrapper can skip
    # generating closed-term helpers and reset/reuse instructions.
    subprocess.run([sdk / "bin/lean", "-DwarningAsError=true", "-Dcompiler.extract_closed=false",
                    "-Dcompiler.reuse=false", *_checker_setup(sdk, source, folder),
                    "-c", "ProductCheck.c", "ProductCheck.lean"], cwd=folder, env=env, check=True)
    # The decimal formatter is hot for large LRAT traces. Compile it in
    # this same fresh product, with the pinned SDK and its runtime headers.
    subprocess.run([leanc, "-O2", "-c", ROOT / "formal/ProductLRAT.c", "-o", "ProductLRAT.o"],
                   cwd=folder, env=env, check=True)
    binary = folder / "check"
    # The heavy lifting is in the optimized SDK. Minimize the cost of
    # compiling this one-build wrapper while other modules are in flight.
    # On Darwin leanc normally links through libLake_shared, which reexports
    # Lean. Bind Lean symbols first and let the linker discard the unused
    # Lake dependency. Keep leanc's full runtime search for other platforms.
    direct = []
    if sys.platform == "darwin" and (sdk / "lib/lean/libleanshared.dylib").is_file():
        direct = ["-lleanshared", "-Xlinker", "-dead_strip_dylibs"]
    subprocess.run([leanc, "-O0", "-leanshared", "-Xlinker", "-rpath", "-Xlinker", sdk / "lib/lean",
                    "-o", binary, "ProductCheck.c", "ProductLRAT.o", *direct], cwd=folder, env=env, check=True)
    return functools.partial(lean, _public_driver=_ProductDriver(sdk, binary))


def lean(out, filename, code, *, module=False, export=True, _public_driver=None):
    modern = (module or filename == "Platform.lean") and module_mode()
    binary = ROOT / (".tools/sail/lean/bin/lean" if modern else ".tools/lean/bin/lean")
    if modern:
        # Platform is a terminal proof, checked concurrently with the
        # cache imports. Give it the same bounded elaborator and SDK
        # imports as the other modules without publishing a .olean.
        if not module:
            module, export = True, False
        code = module_source(code)
        if not (os.getenv("LEAN") or binary.is_file()):
            raise FileNotFoundError("FC_LEAN_MODULES=1 requires Lean 4.29 from cold/sail/setup.sh --lean")
    lean = os.getenv("LEAN") or (str(binary) if binary.is_file() else "lean")
    path = out.absolute() / filename
    path.write_text(code)
    command = [lean, "-DwarningAsError=true"]
    # Lean 4.19 can exhaust the worker stack adding the thousands of
    # definitions in a two-edge BOOM replay. This only adjusts stack space.
    if not modern and filename == "BoomTraceBoundary.lean":
        command.extend(["-s", "131072"])
    if filename.startswith("BoomReadBank"):
        # The CSR and free-list cones have deeply nested bit-vector proofs.
        command.extend(["-s", "524288"])
    if filename == "BoomResetTime.lean":
        # Replaying the wide CSR certificate needs a deeper kernel stack.
        command.extend(["-s", "262144"])
    if modern:
        # None of the circuit proofs recurse on generated records. Avoid
        # deriving structural sizes and their equation lemmas for those
        # (often very wide) records. Keep constructor equality and all
        # bit-vector certificate checks.
        command.extend(["-DgenSizeOf=false", "-DgenSizeOfSpec=false"])
    # Control theorem scheduling within one Lean process independently of
    # the number of proof modules running at once.
    elab_async = os.getenv("FC_LEAN_ELAB_ASYNC", "auto")
    if elab_async not in ("auto", "true", "false"):
        raise ValueError("FC_LEAN_ELAB_ASYNC must be auto, true or false")
    if elab_async == "auto" and module and os.getenv("FC_LEAN_JOBS", "9") != "1":
        elab_async = "true" if not modern and filename in _ASYNC_MODULES else "false"
    if elab_async != "auto":
        command.append("-DElab.async=" + elab_async)
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1") if modern else None
    if module:
        # Each proof graph gets a new, initially empty module path. Never
        # import compiled declarations from another system or earlier run.
        env = dict(os.environ, LEAN_PATH=str(out.resolve()), LEAN_ABORT_ON_PANIC="1")
        # Closed subterms of SAT certificates are single-use. Avoid emitting
        # helper declarations for each one. Keep kernel and tactic checks on.
        command.append("-Dcompiler.extract_closed=false")
        command.append("--root=" + str(out.resolve()))
        if export:
            command.extend(["-o", path.with_suffix(".olean")])
        if (modern and lean == str(binary) and not os.getenv("LEAN_SYSROOT")
                and path.name == filename and path.stem.isidentifier()):
            if _public_driver is not None and _public_driver.folder == path.parent.resolve():
                _public_driver.check(path, env, export)
                return
            # --setup also names the module. Use it only for flat modules
            # compiled with our pinned toolchain. Keep custom compilers and
            # their artifact lookup unchanged.
            # The first set of independent proofs starts simultaneously.
            # Serialize the directory walk, never the actual Lean workers.
            with _sdk_lock:
                artifacts = _sdk_imports(binary.parents[1] / "lib/lean")
            with tempfile.NamedTemporaryFile(mode="w", suffix=".json") as header:
                header.write('{"isModule":true,"options":{},"plugins":[],"dynlibs":[],"name":')
                header.write(json.dumps(path.stem) + ',"importArts":' + artifacts + '}')
                header.flush()
                argv = [*command, "--setup=" + header.name, path]
                subprocess.run(argv, cwd=ROOT, check=True, env=env)
            return
    subprocess.run([*command, path], cwd=ROOT, check=True, env=env)


def native(core, n, out):
    if core in ("boom", "rocket"):
        top = core.title() + "Cluster"
        design = ["--design", "examples/RocketBoundary.scala"] if core == "rocket" else []
        subprocess.run([ROOT / "target/release/fc", "cold", "--frontend", "hybrid", *design,
                        "--out", out], cwd=ROOT, check=True)
        (out / "filelist.f").write_text(top + ".sv\n")
        subprocess.run([sys.executable, "tests/boom.py", "--cores", str(n), "--tile", core,
                        "--sv", out / f"{top}.sv"], cwd=ROOT, check=True)
        return top
    if core in COHERENT_TILES:
        import native_system
        top = native_system.standalone(out, core, lean)
    elif core in SODOR:
        import sodor
        top = sodor.build(out, *SODOR[core])
        lean(out, "TrapAddress.lean", sodor.proof(out))
    elif core == "ibex":
        import ibex
        top = ibex.build(out)
        lean(out, "BootAddress.lean", ibex.proof(out))
    elif core == "cva6":
        import cva6
        top = cva6.build(out)
        lean(out, "MemoryMap.lean", cva6.proof(out))
    else:
        raise ValueError(core)
    subprocess.run([circt_verilog(), "--ir-hw", "--single-unit", f"--top={top}",
                    *(["-DSYNTHESIS"] if core in COHERENT_TILES else []),
                    "@filelist.f", "-o", os.devnull], cwd=out, check=True)
    return top


def publish(out, dest, core, n, top, mode):
    files = (out / "filelist.f").read_text().splitlines()
    if not files or any(Path(f).name != f or not (out / f).is_file() for f in files):
        raise ValueError(f"Invalid file list for {top}")
    if not mode.startswith("generator-"):
        (out / licensing.BUNDLE).write_bytes(licensing.bundle([core], extra=licensing.supplied()))
    manifest = {
        "builder": "formal-chisel/chipyard", "core": core, "harts": n, "top": top,
        "mode": mode, "rtl": files, "lean": sorted(f.name for f in out.glob("*.lean")),
        "sha256": {},
    }
    for f in sorted(out.iterdir()):
        if f.is_file():
            with f.open("rb") as data:
                manifest["sha256"][f.name] = hashlib.file_digest(data, "sha256").hexdigest()
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    old = out.parent / "old"
    if dest.exists():
        marker = dest / "manifest.json"
        if dest.is_symlink() or not marker.is_file() or json.loads(marker.read_text()).get("builder") != manifest["builder"]:
            raise ValueError(f"Refusing to replace unmanaged directory {dest}")
        dest.rename(old)
    try:
        out.rename(dest)
    except OSError:
        if old.exists():
            old.rename(dest)
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cores", nargs="+", choices=SYSTEM, help="default: public CPUs only. External cores require FC_EXTERNAL_CORES")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--native-system", action="store_true", help="JVM-free systems with the native fabric")
    modes.add_argument("--system-reference", action="store_true", help="explicitly enable Scala, JDK and SoC fabric")
    parser.add_argument("--harts", type=int, help="system hart count (default 1, mixed 2)")
    parser.add_argument("--include-boom64", action="store_true", help="also build the 64-hart BOOM system")
    parser.add_argument("--out", type=Path, default=ROOT / "build/chipyard")
    args = parser.parse_args()
    try:
        jobs = configurations(args)
    except ValueError as e:
        parser.error(str(e))
    mode = "systems" if args.system_reference else "native-systems" if args.native_system else "native"
    base = args.out.absolute() / mode
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base, prefix=".tools-") as tmp:
        if args.system_reference:
            from reference import SystemBuilder
            builder = SystemBuilder(Path(tmp), {core for core, _ in jobs})
        for core, n in jobs:
            dest = base / (f"{core}-{n}" if mode != "native" else core)
            print(f"Building {mode} {core} (harts={n})", flush=True)
            with tempfile.TemporaryDirectory(dir=base, prefix=".build-") as work:
                out = Path(work) / "new"
                out.mkdir()
                if args.system_reference:
                    top = builder.build(core, n, out)
                    from verify_system import check
                    lean(out, "HartId.lean", check(out, core, n))
                elif args.native_system:
                    import native_system
                    top = native_system.verified_build(out, core, n, SODOR, lean)
                else:
                    top = native(core, n, out)
                publish(out, dest, core, n, top, mode)
                print(f"PASS {top} -> {dest}", flush=True)


if __name__ == "__main__":
    main()
