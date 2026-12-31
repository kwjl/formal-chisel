"""Check every output and next state of both imported BoomTiles at reset."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


# Bind payload exceptions to the complete ordered physical register ABI.
# A renamed register, new memory or changed validity bit requires review.
ABI = {
    "hw": ("ce3b0588c4aae4a66684f3748bb2c8ff7bd3f7b03748f49317d9de38c264f530", 99, 329),
    "firrtl": ("0c54f38f837265a1c38851c79c3d6bec78e63c735a46889ffd74e0aa2abe5e1e", 96, 326),
}


def _memory_fields(kind, state):
    digest, memory_count, valid_count = ABI[kind]
    if hashlib.sha256(json.dumps(state, separators=(",", ":")).encode()).hexdigest() != digest:
        raise ValueError(f"unexpected physical {kind} register ABI")
    # Depending on the CIRCT lowering, a RAM is either the packed original
    # array (Memory) or a clocked memory (mem). Require a matching lane map.
    payload, valid = {}, []
    prefixes = set()
    for index, (name, _) in enumerate(state):
        parent, _, field = name.rpartition(".")
        if field in ("Memory", "mem"):
            if parent in payload:
                raise ValueError(f"duplicate physical payload at {parent}")
            payload[parent] = index
        if re.fullmatch(r"fcValid_[0-9]+", field):
            prefixes.add(parent)
            valid.append(index)
    if len(payload) != memory_count or len(valid) != valid_count or payload.keys() != prefixes:
        raise ValueError(f"unmatched memory or validity state in {kind}")
    return list(payload.values()), valid


def _harness(signatures, digests):
    ports = {k: signatures["hw"][k] for k in ("inputs", "outputs")}
    if (len(ports["outputs"]) != 58 or len(ports["inputs"]) != 29
            or ports["inputs"].count(["reset", 1]) != 1
            or any(ports[k] != signatures["firrtl"][k] for k in ports)):
        raise ValueError("wrong BOOM reset interface")
    indices = {}
    text = (ROOT / "formal/BoomResetReplay.lean.in").read_text()
    for kind in ("hw", "firrtl"):
        state = signatures[kind]["state"]
        if signatures[kind]["clock"] != "clock" or len(state) != len(dict(state)):
            raise ValueError(f"invalid register list for {kind}")
        start = state.index(["fcStart", 1])
        scratch = state.index(["core.csr.reg_mscratch", 64])
        payload, valid = _memory_fields(kind, state)
        indices[kind] = {"registers": len(state), "fcStart": start, "mscratch": scratch,
                         "payloads": len(payload), "validity": len(valid)}
        text = text.replace("@" + kind.upper() + "_PAYLOAD@", str(payload))
        text = text.replace("@" + kind.upper() + "_VALID@", str(valid))
        text = text.replace("@" + kind.upper() + "_START@", str(start))
        text = text.replace("@" + kind.upper() + "_SCRATCH@", str(scratch))
        text = text.replace("@" + kind.upper() + "_REGS@", str(len(state)))
    for k, pins in ports.items():
        text = text.replace("@" + k.upper() + "@", "#" + str([w for _, w in pins]))
    return (text.replace("@RESET@", str(ports["inputs"].index(["reset", 1])))
            .replace("@DIGESTS@", json.dumps(digests, sort_keys=True))
            .replace("@PORTS@", json.dumps(ports))
            .replace("@INDICES@", json.dumps(indices)))


def check(work, signatures, digests):
    """Use the same fresh replay files as the boot regression."""
    work = work.resolve()
    sdk = ROOT / ".tools/sail/lean/bin"
    lean = sdk / "lean"
    suffix = ".dylib" if sys.platform == "darwin" else ".so"
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_ABORT_ON_PANIC="1")
    harness = work / "BoomResetReplay.lean"
    harness.write_text(_harness(signatures, digests))
    plugins = []
    for name in ("RTLReplay", "RTLReset"):
        source = ROOT / "formal" / (name + ".lean")
        plugin = work / (name + suffix)
        # The integrated boot test just built RTLReplay in this temp directory.
        if name == "RTLReplay" and plugin.exists():
            if (work / source.name).read_bytes() != source.read_bytes():
                raise ValueError("different Lean evaluator for reset and boot")
        else:
            shutil.copyfile(source, work / source.name)
            subprocess.run([lean, "-DwarningAsError=true", "-o", name + ".olean",
                            "-c", name + ".c", source.name], cwd=work, env=env, check=True)
            subprocess.run([sdk / "leanc", "-O3", "-DLEAN_EXPORTING", "-fPIC", "-shared",
                            "-o", plugin, name + ".c", *plugins], cwd=work, env=env, check=True)
        plugins.append(plugin)
    subprocess.run([lean, "-DwarningAsError=true", *(f"--plugin={p}" for p in plugins),
                    harness], cwd=work, env=env, check=True)
    print("PASS Lean reset, 58 outputs and all non-payload next states",
          {k: len(s["state"]) - ABI[k][1] for k, s in signatures.items()}, flush=True)


def main():
    sys.path.insert(0, str(ROOT / "cold/chipyard"))
    from boom_power_boot import DIGESTS, _program
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, required=True, help="ordered native tile SV file")
    parser.add_argument("--reference", type=Path, required=True, help="ordered FIRRTL tile SV file")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        signatures = {}
        for kind, path in (("hw", args.native), ("firrtl", args.reference)):
            rtl = path.read_bytes()
            if hashlib.sha256(rtl).hexdigest() != DIGESTS[kind]:
                raise ValueError(f"unexpected {kind} BoomTile RTL")
            signatures[kind] = _program(work, kind, rtl.decode())
        check(work, signatures, DIGESTS)


if __name__ == "__main__":
    main()
