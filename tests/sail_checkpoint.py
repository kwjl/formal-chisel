"""Translate all BOOM rename checkpoint banks and the branch tag allocator."""


def _bank(tag):
    requests = {
        f"io_ren_br_tags_{j}_{key}": width
        for j in (1, 2, 3)
        for key, width in (("valid", 1), ("bits", 4))
    }
    requests.update(
        {
            f"io_remap_reqs_{j}_{key}": width
            for j in range(3)
            for key, width in (("valid", 1), ("ldst", 6), ("pdst", 7))
        }
    )
    live = {f"map_table_{r}": 7 for r in range(32)}
    bank = {f"br_snapshots_{tag}_{r}": 7 for r in range(32)}
    return f"capture{tag}", requests | live | bank, {pin + ".next": 7 for pin in bank}


def _allocator():
    inputs = {"reset": 1, "branch_mask": 16}
    inputs.update(
        {f"io_{key}_{i}": 1 for key in ("is_branch", "will_fire") for i in range(3)}
    )
    inputs.update(
        {
            "io_brupdate_b1_resolve_mask": 16,
            "io_brupdate_b2_uop_br_mask": 16,
            "io_brupdate_b2_mispredict": 1,
            "io_flush_pipeline": 1,
        }
    )
    outputs = {
        f"io_{key}_{i}": width
        for key, width in (("br_tag", 4), ("br_mask", 16), ("is_full", 1))
        for i in range(3)
    }
    outputs["branch_mask.next"] = 16
    return "allocatorHW", inputs, outputs, "BranchMaskGenerationLogic"


def _route(j):
    root = "rename_stage."
    latch = root + "r_uop" + (f"_{j}" if j else "") + "_"
    decode = f"decode_{j}.io_deq_uop_"
    bank = root + f"maptable.io_ren_br_tags_{j + 1}_"
    inputs = {
        f"dec_brmask_logic.io_br_tag_{j}": 4,
        decode + "br_type": 4,
        decode + "is_sfb": 1,
        root + "io_kill": 1,
        root + "io_dis_ready": 1,
        root + f"io_dis_fire_{j}": 1,
    }
    fields = {latch + k: w for k, w in (("br_tag", 4), ("br_type", 4), ("is_sfb", 1))}
    outputs = {k + ".next": w for k, w in fields.items()} | {
        bank + "valid": 1,
        bank + "bits": 4,
    }
    valid = root + "r_valid" + (f"_{j}" if j else "")
    fields[valid] = 1
    inputs["reset"] = 1
    inputs[root + f"io_dec_fire_{j}"] = 1
    outputs[valid + ".next"] = 1
    return "transferHW", inputs | fields, outputs, "BoomCore"


def paths():
    for tag in range(16):
        yield (*_bank(tag), "RenameMapTable")
    yield _allocator()
    for lane in range(3):
        yield _route(lane)
