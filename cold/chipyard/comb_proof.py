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
    fn = ctypes.CDLL(str(library)).fc_circt_lean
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
    sv: str,
    top: str,
    inputs: dict[str, int],
    outputs: dict[str, int],
    name: str,
    *,
    state: dict[str, int] | None = None,
    mlir: bool = False,
    watch_row: bool = False,
    array_registers: bool = False,
    indexed_arrays: bool = False,
    slice: bool = False,
    views=(),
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
    cmd = [TRANSLATOR, "--inputs", _contract(inputs), "--outputs", _contract(outputs)]
    if state is not None:
        cmd.extend(["--transition", "--state", _contract(state)])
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
    for label, args, results, *parent in views:
        if parent and parent != [top]:
            cmd.extend(["--view-at", *parent])
        else:
            cmd.append("--view")
        cmd.extend([label, _contract(args), _contract(results)])
    if topology is not None:
        cmd.extend(["--topology", topology])
    if links is not None:
        label, instances, pins = links
        records = [f"@{name}={unit}" for name, unit in instances.items()]
        records.extend(f"{sink}={source}:{width}" for sink, source, width in pins)
        if not pins or any("\n" in line for line in records):
            raise ValueError("invalid wiring contract")
        contract = "\n".join(records)
        cmd.extend(["--links", label, str(len(contract.encode()))])
        sv = contract + sv
    if mlir:
        cmd.append("--mlir")
    cmd.extend([top, name, "-"])
    fn = _translate()
    if fn is not None:
        args = [str(arg).encode() for arg in cmd]
        if any(b"\0" in arg for arg in args):
            raise ValueError("unexpected NUL in declaration or interface")
        argv = (ctypes.c_char_p * len(args))(*args)
        failed = ctypes.c_int()
        raw = sv.encode()
        text = fn(len(args), argv, raw, len(raw), ctypes.byref(failed)).decode()
        if failed.value:
            raise ValueError(f"CIRCT cannot translate {top}: {text}")
        return text
    try:
        proc = subprocess.run(
            cmd,
            input=sv,
            text=True,
            capture_output=True,
            check=False,
            timeout=30,
        )
    except FileNotFoundError as err:
        raise ValueError(
            "missing circt-lean tool, rebuild with make direct-tools"
        ) from err
    if proc.returncode:
        raise ValueError(f"CIRCT cannot translate {top}: {proc.stderr}")
    return proc.stdout
