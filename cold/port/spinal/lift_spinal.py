"""Reconstruct loops and replace the specialized Spinal PMA with native Chisel."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from loops import indent, loops


def lift(source, out):
    out.mkdir(exist_ok=True, parents=True)
    for path in source.glob("*.nch"):
        if path.stem in ("Bundles", "RegFileMem", "RegFileMem_1", "RamAsyncMwMux", "RamAsyncMwXor"):
            continue
        if path.name == "Main.nch":
            manifest = path.read_text().replace("top VexiiRiscvTilelink",
                "top VexiiTile\ninclude VexiiTile\nscala VexiiPma()")
            (out / path.name).write_text(manifest.replace("include RamAsyncMwMux\ninclude RamAsyncMwXor\n", ""))
            continue
        lines = path.read_text().splitlines()
        i = 2
        while lines[i].strip().startswith(("input ", "output ")):
            i += 1
        body = [line.strip() for line in lines[i:-1]]
        if path.name == "VexiiRiscv.nch":
            # The manager's ranges are known only when linking the tile.
            body.insert(0, "val pma = Module(VexiiPma)")
            body.extend(("pma.clock := clk", "pma.reset := reset"))
            for port, prefix, addr in (
                ("fetch", "FetchL1Plugin_logic_ctrl_pmaPort", "FetchL1Plugin_pmaBuilder"),
                ("cached", "LsuPlugin_logic_onPma_cached", "LsuPlugin_pmaBuilder_l1"),
                ("uncached", "LsuPlugin_logic_onPma_io", "LsuPlugin_pmaBuilder_io"),
            ):
                body.append(f"pma.io.{port} := {addr}_addressBits")
                for field in ["io", "fault"]:
                    dst = f"{prefix}_rsp_{field} := "
                    j, = [k for k, line in enumerate(body) if line.startswith(dst) and not line.endswith("DontCare")]
                    body[j] = dst + f"pma.io.{port}_{field}"
        with (out / path.name).open("w") as f:
            f.write("\n".join(lines[:i])+"\n")
            f.writelines(indent(loops([(None, line) for line in body])))
            f.write("}\n")


if __name__ == "__main__":
    lift(Path(sys.argv[1]), Path(sys.argv[2]))
