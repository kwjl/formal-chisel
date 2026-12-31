"""Invoke the native CIRCT hardware graph to Lean translator."""

import ctypes
import functools
import subprocess

from sources import ROOT

TRANSLATOR = ROOT / ".tools/cold/circt-lean"


@functools.cache
def _translate():
    library = TRANSLATOR.with_suffix(".so")
    if not library.is_file():
        return None
    lib = ctypes.CDLL(str(library))
    # ctypes passes bytes as a NUL-terminated char * and retains the
    # immutable object through this call. Older libraries copy the span.
    fn = getattr(lib, "fc_circt_lean_z", lib.fc_circt_lean)
    fn.argtypes = [
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_char_p),
        ctypes.c_char_p,
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_int),
    ]
    fn.restype = ctypes.c_char_p
    return fn


def _contract(ports):
    return ",".join(f"{key}:{width}" for key, width in ports.items())


def extract(
    sv: str | bytes,
    top: str,
    inputs: dict[str, int],
    outputs: dict[str, int],
    name: str,
    *,
    state: dict[str, int] | None = None,
    mlir: bool = False,
    module_closure: bool = False,
    live: bool = False,
    watch_row: bool = False,
    array_registers: bool = False,
    indexed_arrays: bool = False,
    slice: bool = False,
    views=(),
    root_instances=None,
    transitions=(),
    links=None,
    topology=None,
    observe: bool = False,
    parameters: dict[str, int | str] | None = None,
    constants: bool = False,
) -> str:
    """Bind exact ports by name, in the argument order expected by the proof.

    For a one-clock transition, omit the clock from inputs and pass state
    in register order. State follows data inputs and next state follows the
    current outputs. The default purely combinational contract rejects flops.
    """
    raw = sv.encode() if isinstance(sv, str) else sv
    # Pass the exact byte length to the C ABI, including for callers
    # whose Python objects might otherwise override __len__.
    if type(raw) is not bytes:
        raise TypeError("expected str or immutable bytes for CIRCT input")
    cmd = [TRANSLATOR, "--inputs", _contract(inputs), "--outputs", _contract(outputs)]
    if state is not None:
        cmd.extend(["--transition", "--state", _contract(state)])
    if live:
        # Child outputs unused by this parent are still checked by CIRCT,
        # but do not introduce dead let-bindings into the Lean certificate.
        cmd.append("--live")
    for key, value in (parameters or {}).items():
        cmd.extend(["--parameter", f"{key}={value}"])
    if constants:
        cmd.extend(["--select-ports", ",".join(outputs)])
    if observe:
        cmd.append("--observe")
    if watch_row:
        cmd.append("--watch-row")
    if array_registers:
        cmd.append("--array-registers")
    if indexed_arrays:
        cmd.append("--indexed-arrays")
    if slice:
        cmd.append("--slice")
    for unit, (parent, instance) in (root_instances or {}).items():
        cmd.extend(["--root-instance", unit, parent, instance])
    for label, args, results, *parent in views:
        if parent and parent != [top]:
            cmd.extend(["--view-at", *parent])
        else:
            cmd.append("--view")
        cmd.extend([label, _contract(args), _contract(results)])
    for label, args, results, parent, registers, projection in transitions:
        cmd.extend(["--transition-at", parent, label, _contract(args), _contract(results),
                    _contract(registers), projection])
    if topology is not None:
        cmd.extend(["--topology", topology])
    if links is not None:
        label, instances, pins = links
        records = [f"@{name}={unit}" for name, unit in instances.items()]
        records.extend(f"{sink}={source}:{width}" for sink, source, width in pins)
        if not pins or any("\n" in line for line in records):
            raise ValueError("invalid wiring contract")
        contract = "\n".join(records).encode()
        cmd.extend(["--links", label, str(len(contract))])
        raw = contract + raw
    if mlir:
        cmd.append("--mlir")
    if module_closure:
        cmd.append("--module-closure")
    cmd.extend([top, name, "-"])
    if b"\0" in raw or any("\0" in str(arg) for arg in cmd):
        raise ValueError("unexpected NUL in source, declaration or interface")
    fn = _translate()
    if fn is not None:
        args = [str(arg).encode() for arg in cmd]
        argv = (ctypes.c_char_p * len(args))(*args)
        failed = ctypes.c_int()
        text = fn(len(args), argv, raw, len(raw), ctypes.byref(failed)).decode()
        if failed.value:
            raise ValueError(f"CIRCT cannot translate {top}: {text}")
        return text
    try:
        proc = subprocess.run(
            cmd,
            input=raw,
            capture_output=True,
            check=False,
            timeout=30,
        )
    except FileNotFoundError as err:
        raise ValueError(
            "missing circt-lean tool, rebuild with make direct-tools"
        ) from err
    if proc.returncode:
        raise ValueError(f"CIRCT cannot translate {top}: {proc.stderr.decode(errors='replace')}")
    return proc.stdout.decode()
