"""Bind AXI scheduler proofs and the complete linked transition via CIRCT."""

import json

from comb_proof import extract
from fabric_proof import FORMAL, module_proof


def specializations(out):
    bus = out / "fabric.json"
    if not bus.is_file():
        # Standalone component checks use the declared default geometry.
        return [(4, 4, 0)]
    configs = set()
    for desc in json.loads(bus.read_text())["adapters"].values():
        mode = desc.get("protocol")
        if mode not in ("axi4", "axi4wt"):
            continue
        depth, bits = desc["depth"], desc["idBits"]
        if (
            type(depth) is not int
            or depth not in (2, 4, 8, 16)
            or type(bits) is not int
            or not 1 <= bits <= 8
        ):
            raise ValueError("invalid AXI bridge specialization")
        configs.add((depth, bits, int(mode == "axi4wt")))
    if not configs:
        raise ValueError("linked AXI bridge has no AXI adapter")
    return sorted(configs)


def queue_widths(bits):
    return (("ar", bits + 78), ("aw", bits + 84), ("w", 73))


def fields(prefix, **ports):
    return {prefix + name: width for name, width in ports.items()}


# A fixed, named interface for the entire linked transition. CIRCT verifies
# widths and exact membership before it orders both graphs by these names.
def contract(depth, bits):
    ptr = depth.bit_length() - 1
    ins = {"reset": 1, "exclusive_ok": 1}
    outs = {"atomic": 6}
    for ch in ("ar", "aw"):
        prefix = "io_axi_" + ch
        ins.update(
            fields(prefix, valid=1, id=bits, addr=64, len=8, size=3, burst=2, lock=1)
        )
        outs[prefix + "ready"] = 1
    ins.update(
        io_axi_awatop=6,
        io_axi_wvalid=1,
        io_axi_wdata=64,
        io_axi_wstrb=8,
        io_axi_wlast=1,
        io_axi_rready=1,
        io_axi_bready=1,
    )
    outs.update(
        io_axi_wready=1,
        io_axi_rvalid=1,
        io_axi_rid=bits,
        io_axi_rdata=64,
        io_axi_rresp=2,
        io_axi_rlast=1,
        io_axi_bvalid=1,
        io_axi_bid=bits,
        io_axi_bresp=2,
    )
    tl = "auto_buffer_out_"
    ins[tl + "a_ready"] = 1
    outs[tl + "a_valid"] = 1
    ins[tl + "d_valid"] = 1
    outs[tl + "d_ready"] = 1
    a = fields(
        tl + "a_bits_",
        opcode=3,
        param=3,
        size=4,
        source=4,
        address=32,
        mask=16,
        data=128,
        corrupt=1,
    )
    outs.update(a)
    ins.update(
        fields(
            tl + "d_bits_",
            opcode=3,
            param=2,
            size=4,
            source=4,
            sink=4,
            denied=1,
            data=128,
            corrupt=1,
        )
    )
    state = {
        "scheduler.a_valid": 1,
        "scheduler.prefer_write": 1,
        "beats.read_index": 8,
        "beats.write_index": 8,
        "sources.reserved": depth,
        "sources." + tl + "a_bits_source": 4,
        "atomic": 6,
    }
    for field in ("opcode", "size", "address", "mask", "data"):
        pin = tl + "a_bits_" + field
        state[pin] = a[pin]
    for q, width in queue_widths(bits):
        state.update(fields(q + ".", rd=ptr, wr=ptr, count=ptr + 1, data=width * depth))
    for q in ("r", "b"):
        state.update(
            fields(
                q + "_",
                count=ptr + 1,
                head=ptr,
                tail=ptr,
                id=bits * depth,
                done=depth,
                last=depth,
                status=2 * depth,
            )
        )
    state.update(
        reads=ptr + 1,
        writes=ptr + 1,
        accumulated=2,
        r_data=64 * depth,
        r_high=64 * depth,
        r_pair=depth,
        r_atomic=depth,
        high_beat=1,
        is_write=depth,
        upper=depth,
        is_amo=depth,
        is_exclusive=depth,
        read_slot=ptr * depth,
        destination=ptr * depth,
        expected_size=3 * depth,
    )
    return ins, outs, state


def equivalence(out):
    live = (out / "NativeAXI4TL.sv").read_text()
    reference = (FORMAL / "BridgeReference.sv").read_text()
    proofs = []
    queues = set()
    for depth, bits, wt in specializations(out):
        queues.update((depth, width) for _, width in queue_widths(bits))
        ins, outs, state = contract(depth, bits)
        params = {"DEPTH": depth, "ID_BITS": bits, "WT": wt}
        name = f"bridge_{depth}_{bits}_{wt}"
        for fn, src in ((name, live), (name + "Ref", reference)):
            proofs.append(
                "noncomputable "
                + extract(
                    src,
                    "NativeAXI4TL",
                    ins,
                    outs,
                    fn,
                    state=state,
                    array_registers=True,
                    indexed_arrays=True,
                    parameters=params,
                )
            )
        proofs.append(f"theorem {name}_equivalent : {name} = {name}Ref := by rfl")
    # Independent of the frozen reference. The SV array is declared
    # [0:DEPTH-1], so CIRCT indexes its least-significant element first.
    for depth, width in sorted(queues):
        ptr = depth.bit_length() - 1
        name = f"head_{depth}_{width}"
        proofs.append(
            extract(
                live,
                "NativeAXI4TLQueue",
                {"data": depth * width, "rd": ptr, "wr": ptr},
                {"head": width},
                name,
                slice=True,
                array_registers=True,
                indexed_arrays=True,
                parameters={"DEPTH": depth, "WIDTH": width},
            )
        )
        proofs.append(
            f"theorem {name}_correct : {name} = "
            f"fun ram rd _wr => ram ({depth - 1}#{ptr} - rd) := by rfl"
        )
    return "\n".join(proofs)


def bridge_module(out, name):
    # AtomicBridge supplies separate decoder theorems. Full systems also
    # schedule Bridge, which checks the complete parent exactly once.
    binding = json.loads((FORMAL / "modules.json").read_text())[name]
    return module_proof(out, name, binding)


def certificate(out):
    code, theorem = bridge_module(out, "Bridge").split("@depths@")
    code = code.replace("@equivalence@", equivalence(out))
    for depth in (2, 4, 8, 16):
        code += (
            theorem.replace("@depth@", str(depth))
            .replace("@ptr@", str(depth.bit_length() - 1))
            .replace("@width@", str(depth.bit_length()))
        )
    return code + "\nend NativeSystem.BridgeRTL\n"
