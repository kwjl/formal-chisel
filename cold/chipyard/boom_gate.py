"""Kernel proof strategies for the pinned, deterministic BOOM transition miters."""

import re
from pathlib import Path

from boom_reset import LOGICAL

_ROOT = Path(__file__).resolve().parents[2]

# These names select proof algorithms, never facts about the two circuits.
# Gate reconstruction can be expensive. Keep its use explicit and fail closed
# on any unsuccessful reconstruction rather than retrying with bv_decide.
_WHOLE = {"4", "5", "6", "8", "Front6", "Front7", "Fetch5", "Core6", "Core23"}
_LANES = {
    "7", "11", "Deep8", "Deep14", "Deep26", "Deep27", "Deep28", "Deep29", "Deep30", "Deep31",
    "Bpd8", "Bpd9", "Bpd29", "Bpd30", "Core27",
}
_SHIFTS = {"0", "9", "10", "Core9", "Deep1"}
_SWEEP = {
    "1", "2", "3", "Cache0", "Cache23", "Core0", "Core1", "Core2", "Core3", "Core4", "Core29",
    "Deep13", "Deep15", "Deep16", "Deep21", "Deep25", "Fetch1", "Front2", "Front3", "Front4",
    "Front8", "Front9", "Front14", "Front15", "Front16", "Front17", "Front19", "Front20",
    "Front21",
}
_JOINT = {"Deep3", "Deep4", "Deep5", "Deep6"}
_INDEXED = {"Cache13", "Deep17"}
_RESOLVE = {
    "Core7", "Core10", "Core11", "Core12", "Core14", "Core16", "Core18", "Core21", "Core22",
    "Core26", "Deep2", "Deep11", "Deep12", "Deep19", "Deep22", "Fetch0", "Fetch3", "Fetch8",
    "Front0", "Front1", "Front5", "Front11", "Front12", "Front18",
}
_SUPPORT = {"Deep0", "Deep23", "Deep24"}
_REUSE = {"Core17", "Core25", "Deep7", "Deep18", "Deep20", "Fetch2", "Front10", "Front13"}


def enabled(mapping, digests):
    return "commands" in mapping and digests == LOGICAL


def compile_prover(out, lean):
    for name in ("GateProof.lean", "GateSweep.lean", "GateMul.lean",
                 "GateResolve.lean", "GateSupport.lean", "GateReuse.lean"):
        lean(out, name, (_ROOT / "formal" / name).read_text(), module=True)


def prove(code, tactic="gate_check"):
    """Change proof commands only. Leave the imported pair and equality intact."""
    body, count = re.subn(r"^(  (?:all_goals )?)bv_decide\b[^\n]*",
                          rf"\g<1>{tactic}", code, flags=re.M)
    if not count:
        raise ValueError("missing BOOM gate proof obligation")
    if tactic != "gate_check":
        body = body.replace("maxHeartbeats 32000000", "maxHeartbeats 100000000")
    if tactic in ("gate_sweep", "gate_joint", "gate_index"):
        module = "GateSweep"
    elif tactic == "gate_mul":
        module = "GateMul"
    elif tactic == "gate_resolve":
        module = "GateResolve"
    elif tactic == "gate_support":
        module = "GateSupport"
    elif tactic == "gate_reuse":
        module = "GateReuse"
    else:
        module = "GateProof"
    return f"import {module}\n" + body


def outputs(code):
    return prove(code).replace("maxRecDepth 16000", "maxRecDepth 180000").replace(
        "maxHeartbeats 8000000", "maxHeartbeats 100000000")


def strategies():
    return {
        **dict.fromkeys(_WHOLE, "gate_check"),
        **dict.fromkeys(_LANES, "gate_lanes"),
        **dict.fromkeys(_SHIFTS, "gate_shift"),
        **dict.fromkeys(_SWEEP, "gate_sweep"),
        **dict.fromkeys(_JOINT, "gate_joint"),
        **dict.fromkeys(_INDEXED, "gate_index"),
        **dict.fromkeys(_RESOLVE, "gate_resolve"),
        **dict.fromkeys(_SUPPORT, "gate_support"),
        **dict.fromkeys(_REUSE, "gate_reuse"),
        "Core28": "gate_mul",
    }


def kernel_roots():
    # The BIM and TAGE updates use a separate word simplifier before gate replay.
    return [f"BoomReadBank{k}.equal" for k in sorted({*strategies(), "Bpd0", "Bpd10"})]


def apply(banks):
    pending = strategies()
    result = []
    for name, fields, pins, code in banks:
        tactic = pending.pop(name.removeprefix("BoomReadBank"), None)
        result.append((name, fields, pins, prove(code, tactic) if tactic else code))
    if pending:
        raise ValueError(f"missing BOOM gate banks {sorted(pending)}")
    return result
