"""Request two DCache transition slices from the common CIRCT translator."""


def atom_counter_views(product, out):
    from comb_proof import extract

    code = "import Std.Tactic.BVDecide\nnamespace AtomCounterViews\n"
    for core in ("Boom", "Rocket"):
        rtl = (product / (core + "Tile.sv")).read_text()
        if core == "Boom":
            unit = "BoomNonBlockingDCache"
            state = {"lrsc_count": 7, "lrsc_addr": 34}
            regs = {"s2_req_0_addr": 40, "s2_valid_REG": 1}
            signals = ("s2_sc", "s2_lr", "_GEN_6", "_mshrs_io_req_0_valid_T_10",
                       "s2_hit_0", "_s2_hit_T", "s2_nack_0")
        else:
            unit = "Rocket_DCache"
            state = {"lrscCount": 7, "lrscAddr": 34}
            regs = {"s2_req_addr": 40, "cached_grant_wait": 1, "s1_probe": 1}
            signals = ("s2_sc", "s2_valid_masked", "s2_valid_hit_pre_data_ecc_and_waw",
                       "s2_lr", "s2_valid_cached_miss", "s2_hit")
        # Observation ports retain the named internal wires through lowering.
        # The register drivers and SC decision come from the generated tile.
        taps = {"tap" + s: 1 for s in signals}
        rtl += "\nmodule Observe(input clock, output " + ", ".join(taps) + ", failed);\n"
        rtl += f"  {unit} dc(.clock(clock));\n"
        rtl += "".join(f"  assign tap{s} = dc.{s};\n" for s in signals)
        rtl += "  assign failed = dc.s2_sc_fail;\nendmodule\n"
        inputs = {"dc." + k: v for k, v in (state | {"reset": 1} | regs).items()} | taps
        outputs = {"dc." + k + ".next": v for k, v in state.items()} | {"failed": 1}
        code += extract(rtl, "Observe", inputs, outputs, core.lower(), slice=True)
    out.write_text(code + "end AtomCounterViews\n")
