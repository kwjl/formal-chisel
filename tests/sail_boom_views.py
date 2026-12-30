"""Lower the BOOM operand, checkpoint, issue and allocation cuts together."""

import re

import sail_boom_operands
import sail_checkpoint
import sail_freelist
import sail_issue


def boom_views(product, out):
    from comb_proof import extract

    # Every cut is in the same immutable BoomTile with no observation
    # harness. Share one CIRCT import, but never share cut values. Repeated
    # names within a group request the native replica equivalence check.
    groups = {
        "BoomOperandViews": (sail_boom_operands, 4000000, True),
        "CheckpointViews": (sail_checkpoint, 4000000, True),
        "IssueViews": (sail_issue, 12000000, False),
        "FreeListViews": (sail_freelist, 8000000, False),
    }
    owner, paths = {}, []
    for namespace, (source, _, _) in groups.items():
        for view in source.paths():
            if owner.setdefault(view[0], namespace) != namespace:
                raise ValueError(f"conflicting BOOM view {view[0]}")
            paths.append(view)
    (name, args, results, top), *peers = paths
    rtl = (product / "BoomTile.sv").read_bytes()
    code = extract(rtl, top, args, results, name, slice=True, views=peers)
    # The translator emits one top-level definition per unique label.
    # Only partition at those boundaries. Check names, order and count.
    prefix, *blocks = re.split(r"(?=^def )", code, flags=re.MULTILINE)
    sources = {ns: [] for ns in groups}
    if prefix:
        raise ValueError("unexpected prefix before BOOM views")
    for (label, ns), block in zip(owner.items(), blocks, strict=True):
        if not block.startswith(f"def {label} "):
            raise ValueError(f"unexpected declaration for BOOM view {label}")
        sources[ns].append(block)

    sail_boom_operands.reject_crossed(product)
    for ns, (_, limit, proof_only) in groups.items():
        mode = "noncomputable section\n" if proof_only else "set_option compiler.extract_closed false\n"
        (out / f"{ns}.lean").write_text(
            "import Std.Tactic.BVDecide\n" + mode + f"namespace {ns}\n"
            f"set_option maxRecDepth 30000\nset_option maxHeartbeats {limit}\n"
            + "".join(sources[ns]) + f"end {ns}\n"
        )
