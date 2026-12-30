"""Register and port boundaries for the BOOM integer free list."""


def paths():
    def triple(prefix):
        return {f"{prefix}_{i}_{key}": bits for i in range(3)
                for key, bits in (("valid", 1), ("bits", 7))}

    requests = {"reset": 1} | {f"io_reqs_{i}": 1 for i in range(3)}
    control = {"io_brupdate_b2_uop_br_tag": 4, "io_brupdate_b2_mispredict": 1, "io_rollback": 1}
    tags = {f"io_ren_br_tags_{i}_{key}": bits for i in range(1, 4)
            for key, bits in (("valid", 1), ("bits", 4))}
    inputs = requests | control | tags | triple("io_dealloc") | triple("io_despec")
    state = ({"free_list": 100, "spec_alloc_list": 100}
             | {f"br_alloc_lists_{i}": 100 for i in range(16)}
             | {key + suffix: bits for suffix in ("", "_1", "_2")
                for key, bits in (("r_valid", 1), ("r_sel", 7))}
             | triple("com_deallocs_REG"))
    outputs = (triple("io_alloc_pregs") | {"io_debug_freelist": 100}
               | {f"{pin}.next": width for pin, width in state.items()})
    yield "transition", inputs | state, outputs, "RenameFreeList"
