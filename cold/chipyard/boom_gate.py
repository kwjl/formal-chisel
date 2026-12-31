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


def enabled(mapping, digests):
    return "commands" in mapping and digests == LOGICAL


def compile_prover(out, lean):
    lean(out, "GateProof.lean", (_ROOT / "formal/GateProof.lean").read_text(), module=True)


def prove(code, tactic="gate_check"):
    """Change proof commands only. Leave the imported pair and equality intact."""
    body, count = re.subn(r"^(  (?:all_goals )?)bv_decide\b[^\n]*",
                          rf"\g<1>{tactic}", code, flags=re.M)
    if not count:
        raise ValueError("missing BOOM gate proof obligation")
    if tactic != "gate_check":
        body = body.replace("maxHeartbeats 32000000", "maxHeartbeats 100000000")
    return "import GateProof\n" + body


def outputs(code):
    return prove(code).replace("maxRecDepth 16000", "maxRecDepth 180000").replace(
        "maxHeartbeats 8000000", "maxHeartbeats 100000000")


def apply(banks):
    strategies = {**dict.fromkeys(_WHOLE, "gate_check"), **dict.fromkeys(_LANES, "gate_lanes"),
                  **dict.fromkeys(_SHIFTS, "gate_shift")}
    result = []
    for name, fields, pins, code in banks:
        tactic = strategies.pop(name.removeprefix("BoomReadBank"), None)
        result.append((name, fields, pins, prove(code, tactic) if tactic else code))
    if strategies:
        raise ValueError(f"missing BOOM gate banks {sorted(strategies)}")
    return result
