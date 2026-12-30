"""Induction over both emitted BOOM ROBs at the shared command boundary.

Use the complete transitive sequential support of Rob.io_empty. No register
other than the explicitly listed support may be read by any imported update.
The external command pins are paired by exact name and width. The extra
native replay port is discharged by a separate whole-tile CIRCT slice.
"""

import hashlib
import json
from pathlib import Path

from boom_equiv import Transition, _VAR
from comb_proof import extract
from hw_equiv import _translate


_REPLAY = "io_csr_replay_valid"
_INDEX = "io_csr_replay_bits_uop_rob_idx"
_EMPTY = "io_empty"
_TEMPLATE = Path(__file__).resolve().parents[2] / "formal/BoomRobTrace.lean.in"

# High to low. The low 13 bits are synchronously reset, the next four
# capture the exception control, and the top three delay that control.
_CONTROL = ["REG_1", "REG_3", "block_commit_REG_2", "REG", "REG_2",
            "block_commit_REG", "block_commit_REG_1",
            "rob_head", "rob_tail", "rob_state", "r_partial_row"]


def _entries(kind, bank):
    prefix = f"rob_{kind}" + (f"_{bank}" if bank else "")
    return [f"{prefix}_{row}" for row in range(32)]


_BANKS = {
    "ctl": _CONTROL,
    "val": [n for i in range(3) for n in _entries("val", i)],
    "exc": [n for i in range(3) for n in _entries("exception", i)],
    **{f"b{i}": _entries("bsy", i) for i in range(3)},
}


def _support(model):
    if model.signature["clock"] != "clock" or dict(model.signature["outputs"]).get(_EMPTY) != 1:
        raise ValueError("unexpected ROB clock or empty observer")
    fields = {}
    while True:
        _, _, pins = model.cone([_EMPTY, *fields])
        prev = len(fields)
        fields.update((n, w) for kind, n, w in pins.values() if kind == "state")
        if len(fields) == prev:
            break
    expected = {n: 1 for bank in _BANKS.values() for n in bank}
    expected.update(rob_head=5, rob_tail=5, rob_state=2)
    if fields != expected:
        raise ValueError("ROB empty transitive state support changed")
    return fields, {n: w for kind, n, w in pins.values() if kind == "inputs"}


def _layout(native, ref):
    fields, inputs = _support(native)
    _, reference = _support(ref)
    if (inputs.pop(_REPLAY, None) != 1 or inputs.get(_INDEX) != 7 or
            inputs.get("reset") != 1 or _INDEX in reference or inputs != reference | {_INDEX: 7}):
        raise ValueError("ROB command ports differ outside the native CSR replay port")
    # Packing is shared across all banks and both backends. The unconstrained
    # replay index may change on every edge, even though replay is disabled.
    coords = {_REPLAY: "replay"}

    def pack(word, names, widths):
        lo = 0
        for name in reversed(names):
            if name in coords:
                raise ValueError(f"ambiguous ROB coordinate {name}")
            width = widths[name]
            coords[name] = f"(BitVec.extractLsb' {lo} {width} {word})"
            lo += width
        return lo

    commands = ["reset"] + sorted(set(inputs) - {"reset"})
    width = pack("u", commands, inputs)
    if len(commands) != 43 or width != 121:
        raise ValueError("unexpected ROB command width")
    for key, names in _BANKS.items():
        pack("q." + key, names, fields)
    return coords, [(name, inputs[name]) for name in commands]


def _definition(model, label, bank, coords):
    fields = _BANKS.get(bank, [_EMPTY])
    terms, roots, pins = model.cone(fields)
    wires = {var: coords[name] for var, (_, name, _) in pins.items()}
    replay = any(name == _REPLAY for _, name, _ in pins.values())
    if replay != (label == "hw" and bank == "exc"):
        raise ValueError("unexpected ROB replay dependency")
    if bank == "empty" and any(k != "state" for k, _, _ in pins.values()):
        raise ValueError("combinational command bypasses ROB state")

    def apply(expr):
        return _VAR.sub(lambda m: wires.get(m[0], m[0]), expr)

    params = "" if bank == "empty" else " (u : Command)"
    if replay:
        params += " (replay : BitVec 1)"
    name = label + bank + ("Raw" if replay else "")
    code = f"noncomputable def {name} (q : State){params} :=\n"
    code += "".join(f"  let {var} := {apply(term)}\n" for var, term in terms)
    code += "  (" + " ++ ".join(map(apply, roots)) + ")\n"
    return code


def _bank_proof(bank):
    # For invalid entries the raw bits may disagree. Only compare them
    # under the newly calculated valid bit at the same row and bank.
    deps = ["hw" + bank, "mask"]
    valid = ""
    if bank == "exc":
        deps.append("hwval")
        valid = "hwval q u &&& "
    if bank.startswith("b"):
        deps.append("hwval")
        lo = 64 - 32 * int(bank[1])
        valid = f"(BitVec.extractLsb' {lo} 32 (hwval q u)) &&& "
    if bank == "exc":
        deps.append("hwexcRaw")
    return f"""
theorem {bank}eq (q : State) (u : Command) : hw{bank} q u = ref{bank} q u := by
  cases q
  dsimp only [hw{bank}, ref{bank}{', hwexcRaw' if bank == 'exc' else ''}]
  @check@

theorem {bank}mask (q : State) (u : Command) :
    {valid}hw{bank} q u = {valid}hw{bank} (mask q) u := by
  cases q
  dsimp only [{', '.join(deps)}]
  @check@
"""


def _pins(rtl, name, native, *, views=()):
    inputs = {"core.rob.io_empty": 1, "reset": 1}
    outputs = {"auto_trace_source_out_custom_rob_empty": 1, "core.rob.reset": 1}
    if native:
        inputs.update({"core.unique_exe_unit_0.io_csr_resp_valid": 1,
                       "core.csr.io_rw_addr": 12, "core.csr.io_rw_cmd": 3})
        outputs["core.rob.io_csr_replay_valid"] = 1
    return extract(rtl, "BoomTile", inputs, outputs, name + "Pins", slice=True, views=views)


def _read(folder, name):
    sig, text, digest = _translate(folder, "Rob", name, layout=True)
    # Use exactly the same ordered hardware for the hierarchical pin proof.
    files = (folder / "filelist.f").read_text().splitlines()
    rtl = b"\n".join((folder / file).read_bytes() for file in files)
    if hashlib.sha256(rtl).hexdigest() != digest:
        raise ValueError("ROB proof input changed during translation")
    # The standalone module discovers the exact interface. Import the real
    # equations through the instantiated hierarchy, including the output
    # connection and the actual reset path. Unlisted dependencies fail the
    # CIRCT slice rather than becoming new inputs.
    fields, commands = _support(Transition(sig, text, name))
    inputs = {key if key == "reset" else "core.rob." + key: w for key, w in commands.items()}
    inputs.update({"core.rob." + key: w for key, w in fields.items()})
    outputs = {"auto_trace_source_out_custom_rob_empty": 1}
    outputs.update({"core.rob." + key + ".next": w for key, w in fields.items()})
    views = [(name, inputs, outputs)]
    code = _pins(rtl, name, name == "hw", views=views)
    links, sep, transition = code.partition(f"def {name} ")
    if not sep:
        raise ValueError("missing hierarchical ROB equations")

    # A slice presents both commands and current state as iN. Restore the
    # transition ABI's qN names for the suffix and validate the entire ABI.
    def rename(match):
        key = match[0]
        if key[0] == "i" and int(key[1:]) >= len(commands):
            return "q" + str(int(key[1:]) - len(commands))
        return key

    abi = {"inputs": list(commands.items()), "state": list(fields.items()),
           "outputs": [(_EMPTY, 1)], "clock": sig["clock"]}
    model = Transition(abi, _VAR.sub(rename, sep + transition), name)
    if _support(model) != (fields, commands):
        raise ValueError("standalone and hierarchical ROB supports differ")
    return model, links, digest


def _proof(native, ref, pins, digests):
    coords, commands = _layout(native, ref)
    # Avoid compiling wide imported equations to executable Lean code.
    # Explicit noncomputable declarations still require all kernel checks.
    pins = pins.replace("def hwPins ", "noncomputable def hwPins ").replace(
        "def refPins ", "noncomputable def refPins ")
    logic = [f"-- Ordered SV input SHA256 {json.dumps(digests)}",
             f"-- State fields, high to low {json.dumps(_BANKS)}",
             f"-- Command fields, high to low {json.dumps(commands)}", pins]
    for key in [*_BANKS, "empty"]:
        logic.append(_definition(native, "hw", key, coords))
        logic.append(_definition(ref, "ref", key, coords))
    return (_TEMPLATE.read_text().replace("@logic@", "\n".join(logic))
            .replace("@banks@", "".join(map(_bank_proof, _BANKS)))
            .replace("@check@", "bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst"))


def prove(native, reference, out, lean):
    hw, pins, h = _read(native, "hw")
    ref, links, r = _read(reference, "ref")
    code = _proof(hw, ref, pins + links, {"hw": h, "reference": r})
    lean(out, "BoomRobTrace.lean", code, module=True, export=False)
    print("PASS ROB empty and 299-field observable state after three reset edges, "
          "arbitrary-length paired ROB command traces", flush=True)
    return out / "BoomRobTrace.lean"
