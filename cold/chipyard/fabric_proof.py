"""Extract manager transition cones from the emitted SystemVerilog.

A context is indexed by t and a reservation by h. Project one arbitrary
instance of each generate loop. Array reads from *other* slots, arbitration
results, and reductions are cut inputs. A one-bit mask projection is valid
for bitwise assignments only. CIRCT resolves the SV sizing and priority of
the resulting combinational cones before comb_proof translates them to Lean.
"""

import concurrent.futures
import hashlib
import json
import re
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

from comb_proof import extract

FORMAL = Path(__file__).resolve().parents[2] / "formal"


def one(pattern, sv):
    (s,) = re.findall(pattern, sv, re.DOTALL | re.MULTILINE)
    return s


def wire(sv, name):
    return one(r"^  (wire (?:\[[^\n]+?\] )?" + name + r"\s*=\s*[^;]+;)", sv)


def equation(sv, lhs):
    return one(r"^ +assign " + re.escape(lhs) + r"\s*=\s*([^;]+);", sv)


def process(sv, label):
    block = sv.split("begin : " + label + "\n")
    if len(block) != 2:
        raise ValueError("missing or duplicate generate block " + label)
    return one(
        r"^      always @\(posedge clock\) (begin\n.*?^      end)$",
        block[1].split("\n    end\n", 1)[0],
    )


def cone(name, inputs, outputs, body):
    """Emit a concrete two-state circuit. No data from the RTL becomes Lean syntax."""
    top = "Check" + name
    ports = [
        f"{direction} logic [{w - 1}:0] {k}"
        for direction, fields in (("input", inputs), ("output", outputs))
        for k, w in fields.items()
    ]
    sv = "module " + top + "(\n" + ",\n".join(ports) + "\n);\n" + body + "\nendmodule\n"
    return extract(sv, top, inputs, outputs, name)


def next_state(code, fields, ignore=(), *, watch="0"):
    """Nonblocking RHSs read Q, and later assignments have priority over earlier ones."""
    assigned = set()

    def write(m):
        key, index, rhs = m.groups()
        assigned.add(key)
        if key in ignore:
            return ";"
        if key not in fields:
            raise ValueError(f"unhandled fabric register {key}")
        # Atomics access sector zero. Dirty responses can update any sector.
        if index:
            if key not in ("payload_q", "mask_q") or index not in ("0", "beat_q"):
                raise ValueError(f"unhandled fabric index {index}")
            if index == "beat_q" or watch != "0":
                return f"if ({index} == {watch}) n_{key} = {rhs};"
        return f"n_{key} = {rhs};"

    body = re.sub(r"\b(\w+)(?:\[(\w+)\])?\s*<=\s*([^;]+);", write, code)
    if "<=" in body or assigned != fields.keys() | set(ignore):
        raise ValueError("incomplete fabric register projection")
    defaults = "\n".join(f"n_{k} = {k};" for k in fields)
    return "always_comb begin\n" + defaults + "\n" + body + "\nend\n"


def replace(code, pairs):
    for src, dest in pairs:
        if src not in code:
            raise ValueError(f"unsupported fabric cut at {src}")
        code = code.replace(src, dest)
    return code


def bits(names):
    return dict.fromkeys(names.split(), 1)


def declarations(sv):
    return (
        "\n".join(
            one(r"^  (localparam \[\d+:0\] " + k + r"=[^;]+;)", sv)
            for k in ("FREE", "PUT", "LR")
        )
        + "\n"
    )


def monitor(sv):
    regs = {"reservations_q": 1, "reserved_addr_q": 32, "reserved_size_q": 4}
    inputs = {
        **regs,
        **bits("reset take continuation clean_reply own is_c"),
        "op": 3,
        "at": 6,
        "addr": 32,
        "sz": 4,
        **bits("resp_valid matching_response resp_error resp_own"),
        "resp_op": 6,
        "resp_addr": 32,
        "resp_size": 4,
        "reservations_src": 1,
        "reserved_addr_src": 32,
        "reserved_size_src": 4,
    }
    body = declarations(sv) + "\n".join(
        wire(sv, k)
        for k in ("grant", "store", "sc_pass", "sc_fail", "mutate", "new_request")
    )
    body += "\n" + next_state(process(sv, "monitors"), regs)
    body = replace(
        body,
        [
            (f"{name}[src]", name + "_src")
            for name in ("reservations", "reserved_addr", "reserved_size")
        ]
        + [
            ("aw[h]", "own"),
            ("hart[r] == H'(h)", "resp_own"),
            ("atomic_op[r]", "resp_op"),
            ("base[r]", "resp_addr"),
            ("size[r]", "resp_size"),
        ],
    )
    body += "assign pass_out = sc_pass;\nassign mutate_out = mutate;\n"
    return cone(
        "monitorHW",
        inputs,
        {"n_" + k: w for k, w in regs.items()} | bits("pass_out mutate_out"),
        body,
    )


def admission(sv):
    inputs = {
        "phase": 4,
        "evict": 1,
        "base_addr": 32,
        "candidate": 32,
        "release_addr": 32,
        **bits(
            "same_hart same_source incoming_atomic busy_atomic a_valid c_valid a_cont c_cont room any_free other_a other_c"
        ),
        "c_op": 3,
    }
    a = equation(sv, "conflict[t]")
    c = equation(sv, "c_conflict[t]")
    elig_a = equation(sv, "a_eligible[h]")
    elig_c = equation(sv, "c_eligible[h]")
    stalled = equation(sv, "stalled_by_c[t][u]")
    body = (
        declarations(sv)
        + f"""
  wire a_block = {a};
  wire c_block = {c};
  assign allow_a = {elig_a};
  assign allow_c = {elig_c};
  assign drain = {stalled};
"""
    )
    body = replace(
        body,
        [
            ("state[t]", "phase"),
            ("eviction[t]", "evict"),
            ("base[t]", "base_addr"),
            ("line[t] == line[u]", "candidate[31:6] == base_addr[31:6]"),
            ("state[u]", "phase"),
            ("eviction[u]", "evict"),
            ("line[t]", "base_addr[31:6]"),
            ("hart[t] == H'(h)", "same_hart"),
            ("source[t] == auto_buffer_out_a_bits_source[h]", "same_source"),
            ("cpu_atomic[h] != 0", "incoming_atomic"),
            ("atomic_op[t] != 0", "busy_atomic"),
            ("|conflict", "(a_block || other_a)"),
            ("|c_conflict", "(c_block || other_c)"),
            ("|a_collect[h]", "a_cont"),
            ("|c_collect[h]", "c_cont"),
            ("|free_slots[DEPTH-2:0]", "room"),
            ("|free_slots", "any_free"),
            ("auto_buffer_out_a_valid[h]", "a_valid"),
            ("auto_buffer_out_c_valid[h]", "c_valid"),
            ("auto_buffer_out_c_bits_opcode[h]", "c_op"),
        ],
    )
    return cone("admissionHW", inputs, bits("allow_a allow_c drain"), body)


REGS = {
    "state_q": 4,
    "base_q": 32,
    "eviction_q": 1,
    "write_op_q": 1,
    "atomic_op_q": 6,
    "beat_q": 2,
    "last_q": 2,
    "size_q": 4,
    "response_q": 3,
    **bits("denied_q exclusive_q voluntary_q acquire_q acked_q probes_q invalidates_q"),
    "payload_q": 128,
    "mask_q": 16,
}
INPUTS = {
    **bits(
        "reset take is_c clean_reply continuation chosen_entry valid ready mem_sel "
        "resp_valid resp_match resp_error ack selected d_accept probe_hit snooped "
        "cw stalled probes_pending inv_pending sc_pass corrupt targets aw WT"
    ),
    "op": 3,
    "at": 6,
    "sz": 4,
    "addr": 32,
    "data": 128,
    "enables": 16,
    "modified": 128,
}


def slot(sv):
    # Keep one arbitrary target bit of each mask and expose both reductions
    # separately. Zero reductions imply the watched bit is clear.
    block = replace(
        process(sv, "contexts"),
        [
            ("|probes_q", "probes_pending"),
            ("|invalidates_q", "inv_pending"),
            ("|stalled_by_c[t]", "stalled"),
            ("c_ack && matching_probe && b_slot[src] == W'(t)", "probe_hit"),
            ("m == W'(t)", "mem_sel"),
            ("entry == W'(t)", "chosen_entry"),
            ("matching_response && r == W'(t)", "(resp_match && state_q == WAIT_MEM)"),
            ("d_fire[port]", "d_accept"),
            ("'0", "1'b0"),
        ],
    )
    body = declarations(sv) + "\n".join(
        wire(sv, k)
        for k in (
            "grant",
            "store",
            "sc_fail",
            "mutate",
            "invalid_atomic",
            "invalid",
            "end_beat",
        )
    )
    body += "\n" + next_state(block, REGS, ("source_q", "hart_q"), watch="lane")
    return cone(
        "slotHW",
        REGS | INPUTS | {"lane": 2},
        {"n_" + k: w for k, w in REGS.items()},
        body,
    )


def transitions(sv):
    def field(k):
        return "atomic" if k == "at" else k

    def structure(t, fields):
        return f"structure {t} where\n" + "".join(
            f"  {field(k)} : BitVec {w}\n" for k, w in fields.items()
        )

    # A generated product projection keeps the SSA port order and field names in sync.
    args = (
        " ".join("s." + k for k in REGS)
        + "\n    "
        + " ".join("p." + field(k) for k in INPUTS)
    )
    fields = ", ".join(
        "v" + ".2" * i + (".1" if i + 1 < len(REGS) else "") for i in range(len(REGS))
    )
    bank_args = args.replace("s.payload_q", "old.1").replace("s.mask_q", "old.2")
    return (
        slot(sv)
        + structure("Slot", REGS)
        + structure("Pins", INPUTS)
        + f"\ndef tick (s : Slot) (p : Pins) : Slot :=\n  let v := slotHW {args} 0\n  ⟨{fields}⟩\n"
        + "\ndef bank (s : Slot) (p : Pins) (k : BitVec 2) (old : BitVec 128 × BitVec 16) :=\n"
        + f"  let v := slotHW {bank_args} k\n  v"
        + ".2" * (len(REGS) - 2)
        + "\n"
    )


def result_block(sv):
    return one(
        r"^      (if \(resp_valid && matching_response && !write_op\[r\]\)\s+"
        r"result\[\{r,beat\[r\]\}\] <= [^;]+;)",
        sv,
    )


def sector(sv):
    inputs = {
        "old": 128,
        "resp_data": 128,
        **bits("reset resp_valid matching_response wr"),
        "payload": 128,
        "mask": 16,
        "base_addr": 32,
        "beat_num": 2,
        "reply": 3,
        **bits("error active exclusive"),
    }
    outputs = {
        "saved": 128,
        "data": 128,
        "strobe": 16,
        "addr": 32,
        "returned": 128,
        "exokay": 1,
    }
    # Project the result RAM at the addressed response slot/beat. The
    # D-side read is the same element before the clock edge.
    body = "always_comb begin\n saved = old;\n if (!reset) begin\n"
    body += (
        result_block(sv).replace("result[{r,beat[r]}] <=", "saved =") + "\n end\nend\n"
    )
    for output, lhs in zip(
        list(outputs)[1:],
        (
            "wdata",
            "wmask",
            "address",
            "auto_buffer_out_d_bits_data[h]",
            "cpu_exokay[h]",
        ),
    ):
        body += f"assign {output} = {equation(sv, lhs)};\n"
    body = replace(
        body,
        [
            ("write_op[r]", "wr"),
            ("payload[{m,beat[m]}]", "payload"),
            ("mask[{m,beat[m]}]", "mask"),
            ("write_op[m]", "wr"),
            ("base[m]", "base_addr"),
            ("beat[m]", "beat_num"),
            ("response[d]", "reply"),
            ("denied[d]", "error"),
            ("d_active[h]", "active"),
            ("exclusive[d]", "exclusive"),
            ("result[{d,beat[d]}]", "old"),
        ],
    )
    return cone("sectorHW", inputs, outputs, body)


def wiring_digest(sv):
    """Pin the reviewed scalarization map, port widths, indexed muxes and writers.

    Refuse to apply the extraction to a different wiring skeleton. Exclude
    the transitions, arbiter guards, ALU and directory checked semantically.
    """
    # Pin the parent instance wiring. The child modules are translated whole.
    sv = sv.split("\nmodule NativeWinners #(", 1)[0]
    fragments = [
        process(sv, "contexts"),
        process(sv, "monitors"),
        result_block(sv),
        one(r"^      (if \([^\n]+\) begin\n        known\[.*?^      end)$", sv),
        one(r"^  (function automatic \[127:0\] modify\(.*?^  endfunction)", sv),
    ]
    fragments += [
        wire(sv, k)
        for k in (
            "idx",
            "hit",
            "targets",
            "sc_pass",
            "sc_fail",
            "mutate",
            "modified",
            "invalid_atomic",
            "end_beat",
        )
    ]
    for name in (
        "valid",
        "free_slots[t]",
        "issuable[t]",
        "b_req[t]",
        "i_req[t]",
        "d_req[t]",
        "snooped[h]",
        "conflict[t]",
        "c_conflict[t]",
        "a_eligible[h]",
        "c_eligible[h]",
        "stalled_by_c[t][u]",
        "auto_buffer_out_d_bits_data[h]",
        "cpu_exokay[h]",
        "wmask",
        "wdata",
        "address",
    ):
        fragments.append(one(r"^ +(assign " + re.escape(name) + r"\s*=\s*[^;]+;)", sv))

    fragments.extend(
        wire(sv, name)
        for name in (
            "m",
            "continuation",
            "entry",
        )
    )
    fragments.extend(
        [
            process(sv, "ports"),
            one(
                r"^  (function automatic \[W-1:0\] select_slot\(.*?^  endfunction)", sv
            ),
            one(r"^  (function automatic \[W-1:0\] rotate\(.*?^  endfunction)", sv),
            one(r"^      (mem_busy <= [^;]+;\n      cursor <= [^;]+;)", sv),
            one(
                r"^      (if \(valid\) begin\n        chosen <= [^;]+;.*?^      end)$",
                sv,
            ),
        ]
    )
    for name in ("delivering", "selected", "ack"):
        fragments.append(one(r"^      (wire " + name + r" = [^;]+;)", sv))
    # Preserve ignored tag writes as part of the wiring contract.
    kept = re.findall(r"\b(?:hart_q|source_q)\s*<=\s*[^;]+;", fragments[0])
    skeleton = replace(
        sv, [(fragment, f"<cone{i}>") for i, fragment in enumerate(fragments)]
    )
    return hashlib.sha256(
        " ".join((skeleton + " ".join(kept)).split()).encode()
    ).hexdigest()


def certificates(out):
    """Reconstruct the Lean modules from the linked primitives."""
    import atomic_proof
    import axi_proof
    import bridge_proof
    import directory_proof
    import port_proof

    def proof(code):
        return "import Std\nnamespace NativeSystem\n" + code + "\nend NativeSystem\n"

    def manager(name, code):
        template = (FORMAL / (name + ".lean.in")).read_text()
        return proof(template.replace("@definitions@", code))

    sv = re.sub(r"//[^\n]*", "", (out / "NativeFabric.sv").read_text())
    if (
        wiring_digest(sv)
        != "62893f7517c58488a230e3222b854f6eb615ce89f04ff974cd12ba697844ec81"
    ):
        raise ValueError("Unsupported NativeFabric wiring or indexed projection")
    bus = json.loads((out / "fabric.json").read_text())
    n = len(bus["tiles"])
    depth = bus["transactions"]

    def specialize(name):
        return (
            (FORMAL / (name + ".lean.in"))
            .read_text()
            .replace("@ptr@", str(depth.bit_length() - 1))
            .replace("@depth@", str(depth))
            .replace("@h@", str(max(1, (n - 1).bit_length())))
            .replace("@n@", str(n))
        )

    proofs = {
        name + ".lean": specialize(name)
        for name in (
            "Composition",
            "Selection",
            "Transfer",
            "Routing",
            "Progress",
            "Network",
            "GrantOrder",
            "Live",
            "AXILive",
        )
    }
    # Each large cone group launches several independent CIRCT imports.
    # Overlap those with the single-cone projections and the AXI parser.
    with ThreadPoolExecutor(max_workers=4) as pool:
        jobs = {}
        if (out / "NativeAXI4TL.sv").is_file():
            jobs["Bridge.lean"] = pool.submit(bridge_proof.certificate, out)
        jobs["Ports.lean"] = pool.submit(port_proof.certificate, out)
        directory = pool.submit(directory_proof.certificate, out)
        atomic = pool.submit(atomic_proof.certificate, out)
        jobs["Ingress.lean"] = pool.submit(ingress_obligation, out)
        proofs.update(
            {
                "Slot.lean": manager("Slot", transitions(sv)),
                "Transaction.lean": manager("Transaction", sector(sv)).replace(
                    "import Std", "import Slot", 1
                ),
                "Fabric.lean": manager("Fabric", admission(sv)).replace(
                    "import Std", "import Slot", 1
                ),
                "Memory.lean": proof(axi_proof.certificate(out)),
                "Monitor.lean": manager("Monitor", monitor(sv)),
                "Directory.lean": proof(directory.result()),
                "Atomic.lean": proof(atomic.result()),
            }
        )
        proofs.update({name: job.result() for name, job in jobs.items()})
    return proofs


def module_proof(out, name, binding, mixed=False, *, params=None):
    """Bind a complete source module and check the observed typed interface."""
    params = params or {}

    def widths(ports):
        return {pin: params[w] if isinstance(w, str) else w for pin, w in ports.items()}

    top = binding.get("mixed_top", binding["top"]) if mixed else binding["top"]
    logic = extract(
        (out / binding["file"]).read_text(), top, widths(binding["inputs"]),
        widths(binding["outputs"]), binding.get("function", "dut"),
        state=widths(binding["state"]) if "state" in binding else None,
        observe=binding.get("observe", False), constants=binding.get("constants", False),
        parameters=widths(binding.get("parameters", {})),
    )
    template = (FORMAL / binding["template"]).read_text()
    for key, value in params.items():
        template = template.replace(f"@{key}@", str(value))
    return (template.replace("@namespace@", name).replace("@result@", binding.get("result", ""))
            .replace("@logic@", logic))


def ingress_obligation(out):
    n = len(json.loads((out / "fabric.json").read_text())["tiles"])
    params = dict(n=n, h=max(1, (n - 1).bit_length()), width=n + 2)
    return module_proof(out, "Ingress", json.loads((FORMAL / "modules.json").read_text())["Ingress"],
                        params=params)


def cache_obligation(out):
    """Obtain only the negotiated geometry here. CIRCT validates the hardware."""
    bus = json.loads((out / "fabric.json").read_text())
    rows = bus["cacheLines"]
    ram = bus["regions"][0]
    base, mask = ram["base"], ram["mask"]
    if type(rows) is not int or not 16 <= rows <= 4096 or rows & (rows - 1):
        raise ValueError("invalid cache geometry")
    if not (type(base) is int and type(mask) is int and 0 <= base <= 0xFFFFFFFF
            and 0 < mask < 0xFFFFFFFF and not (base & mask or mask & (mask + 1))):
        raise ValueError("invalid RAM geometry")
    w = rows.bit_length() - 1
    params = dict(width=w, tag=28 - w, bits=156 - w, mask=mask, base=base)
    return module_proof(out, "Cache", json.loads((FORMAL / "modules.json").read_text())["Cache"],
                        params=params)


def cache_certificates(out, *, extracted=None):
    """Report independent cones as they finish, from one snapshot of the linked RTL."""
    import wiring_proof

    bus = json.loads((out / "fabric.json").read_text())
    n = len(bus["tiles"])
    depth = bus["transactions"]
    jobs = {"Cache.lean": cache_obligation, "Wiring.lean": wiring_proof.certificate}
    if "boom" in bus["tiles"]:
        import buffers_proof
        import data_proof
        import hazard_proof
        import load_proof
        import permission_proof
        import probe_proof
        import refill_proof
        import replay_proof
        import reply_manager_proof
        import reply_proof
        import tag_proof
        jobs.update({
            "ReplyManager.lean": reply_manager_proof.certificate,
            "Permission.lean": permission_proof.certificate,
            "Data.lean": data_proof.certificate,
            "Replay.lean": replay_proof.certificate,
            "Refill.lean": refill_proof.certificate,
            "Load.lean": load_proof.certificate,
            "LoadMiss.lean": load_proof.miss,
            "LoadLSU.lean": load_proof.lsu,
            "Buffers.lean": buffers_proof.certificate,
            "BufferGraph.lean": buffers_proof.graph,
            "Grants.lean": buffers_proof.grants,
        })
    # Parsing the shared BOOM tile is CPU-bound. Independent interpreters
    # let the large regex projections run concurrently. Both executors
    # work from the same fresh, immutable RTL snapshot.
    executor = ThreadPoolExecutor
    if "boom" in bus["tiles"]:
        executor = getattr(concurrent.futures, "InterpreterPoolExecutor", executor)
    with executor(max_workers=min(6, len(jobs))) as pool:
        results = {pool.submit(f, out): name for name, f in jobs.items()}
        proofs = {}
        bindings = json.loads((FORMAL / "modules.json").read_text())
        mixed = {"boom", "rocket"}.issubset(bus["tiles"])
        for name, binding in bindings.items():
            if binding.get("tile") in bus["tiles"]:
                results[pool.submit(module_proof, out, name, binding, mixed)] = name + ".lean"
        if "boom" in bus["tiles"]:
            proofs["RVFI.lean"] = (FORMAL / "RVFI.lean").read_text()
            if extracted:
                extracted("RVFI.lean", proofs["RVFI.lean"])
            results[pool.submit(hazard_proof.modules, out)] = None
            results[pool.submit(probe_proof.modules, out)] = None
            results[pool.submit(tag_proof.modules, out)] = None
            results[pool.submit(reply_proof.modules, out)] = None
            for name in ("Flights.lean", "Transit.lean", "ProbeClock.lean", "Global.lean", "Visibility.lean",
                         "Snoop.lean", "Collector.lean", "Match.lean", "Latest.lean", "CoreLoad.lean", "LoadGrant.lean",
                         "Private.lean", "Eviction.lean"):
                proofs[name] = (FORMAL / (name + ".in")).read_text()
        for job in as_completed(results):
            name = results[job]
            group = job.result() if name is None else {name: job.result()}
            if extracted:
                for key, code in group.items():
                    extracted(key, code)
            proofs.update(group)
    return proofs | {
        name + ".lean": (FORMAL / (name + ".lean.in"))
        .read_text()
        .replace("@ptr@", str(depth.bit_length() - 1))
        .replace("@h@", str(max(1, (n - 1).bit_length())))
        .replace("@n@", str(n))
        for name in ("CacheLink", "CacheLive", "Isolation", "Coherence")
    }
