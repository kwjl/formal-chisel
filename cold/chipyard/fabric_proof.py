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
    sv = sv.split("\nmodule NativeWinners #(", 1)[0]
    return (
        "\n".join(
            one(r"^  (localparam \[\d+:0\] " + k + r"=[^;]+;)", sv)
            for k in ("FREE", "PUT", "LR")
        )
        + "\n"
    )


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
    body += "\n" + next_state(block, REGS, ("hart_q",), watch="lane")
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
            ("auto_buffer_out_d_bits_opcode[h]", "reply"),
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
        result_block(sv),
    ]
    fragments += [
        wire(sv, k)
        for k in (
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
    # Preserve the ignored hart write. The source tag and D fields
    # are wired before NativeWinners, so this digest pins their instance
    # arguments and guards even for products without BOOM reply proofs.
    kept = re.findall(r"\bhart_q\s*<=\s*[^;]+;", fragments[0])
    skeleton = replace(
        sv, [(fragment, f"<cone{i}>") for i, fragment in enumerate(fragments)]
    )
    return hashlib.sha256(
        " ".join((skeleton + " ".join(kept)).split()).encode()
    ).hexdigest()


def check_wiring(source):
    sv = re.sub(r"//[^\n]*", "", source)
    if wiring_digest(sv) != "999fea5a3aab803982b6d359743dae3437ea4f84ff04d363803340a9a6f42f64":
        raise ValueError("Unsupported NativeFabric wiring or indexed projection")
    return sv


def certificates(out):
    """Reconstruct the Lean modules from the linked primitives."""
    import atomic_proof
    import axi_proof
    import bridge_proof
    import port_proof

    bindings = json.loads((FORMAL / "modules.json").read_text())

    def proof(code, base="Std.Tactic.BVDecide"):
        return f"import {base}\nnamespace NativeSystem\n" + code + "\nend NativeSystem\n"

    def manager(name, code):
        template = (FORMAL / (name + ".lean.in")).read_text()
        return proof(template.replace("@definitions@", code),
                     "Std.Tactic.BVDecide" if name == "Slot" else "Slot")

    sv = check_wiring((out / "NativeFabric.sv").read_text())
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
    # Overlap those with the single-cone projections and AXI transition translation.
    with ThreadPoolExecutor(max_workers=4) as pool:
        jobs = {}
        if (out / "NativeAXI4TL.sv").is_file():
            jobs["Bridge.lean"] = pool.submit(bridge_proof.certificate, out)
        jobs["Ports.lean"] = pool.submit(port_proof.certificate, out)
        jobs["MemoryRTL.lean"] = pool.submit(axi_proof.refinement, out)
        directory = pool.submit(directory_obligation, out)
        atomic = pool.submit(atomic_proof.certificate, out)
        jobs["Ingress.lean"] = pool.submit(ingress_obligation, out)
        proofs.update(
            {
                "Slot.lean": manager("Slot", transitions(sv)),
                "Transaction.lean": manager("Transaction", sector(sv)),
                "Fabric.lean": proof(module_proof(out, "Admission", bindings["Admission"]), "Slot"),
                "Memory.lean": proof(axi_proof.certificate(out)),
                "Monitor.lean": proof(module_proof(out, "Monitor", bindings["Monitor"])),
                "Directory.lean": proof(directory.result()),
                "Atomic.lean": proof(atomic.result()),
            }
        )
        proofs.update({name: job.result() for name, job in jobs.items()})
    return proofs


def view_groups(binding, mixed, params):
    # A group has one lowered parent and independent cut sets. Do not
    # duplicate the 13 MiB BOOM import for each reservation station.
    groups = {}
    names = set()
    for view in binding.get("views", [binding]):
        count = view.get("repeat", 1)
        if type(count) is not int or not 1 <= count <= 1024 or (count > 1 and not view.get("slice")):
            raise ValueError("invalid hardware replica count")
        top = view.get("mixed_top", view["top"]) if mixed else view["top"]
        function = view.get("function", "dut")
        if function in names:
            raise ValueError(f"duplicate view {function}")
        names.add(function)
        if count > 1 and not any("{i}" in k for k in view["outputs"]):
            raise ValueError("replicas must select distinct outputs")
        for i in range(count):
            def widths(ports):
                resolved = {k.replace("{i}", str(i)): params[w] if isinstance(w, str) else w
                            for k, w in ports.items()}
                if len(resolved) != len(ports):
                    raise ValueError("duplicate hardware pin after replica expansion")
                return resolved

            args = function, widths(view["inputs"]), widths(view["outputs"])
            opts = dict(
                state=widths(view["state"]) if "state" in view else None,
                watch_row=view.get("watchRow", False),
                array_registers=view.get("arrayRegisters", False),
                indexed_arrays=view.get("indexedArrays", False),
                slice=view.get("slice", False),
                observe=view.get("observe", False), constants=view.get("constants", False),
                parameters=widths(view.get("parameters", {})),
            )
            if opts["slice"]:
                key = top, json.dumps(opts, sort_keys=True)
            else:
                key = top, len(groups)
            groups.setdefault(key, (opts, []))[1].append(args)

    return groups


def render_proof(name, binding, params, logic):
    template = (FORMAL / binding["template"]).read_text()
    if template.count("@logic@") != 1 or not logic.strip():
        raise ValueError(f"expected exactly one nonempty RTL binding for {name}")
    for key, value in params.items():
        template = template.replace(f"@{key}@", str(value))
    return (template.replace("@namespace@", name).replace("@result@", binding.get("result", ""))
            .replace("@logic@", logic))


def module_batch(out, bindings, mixed=False, *, params=None):
    """Lower identical parents once within a single immutable RTL snapshot."""
    params = params or {}
    files = {binding["file"] for binding in bindings.values()}
    if len(files) != 1:
        raise ValueError("a translation batch must have one source file")
    sv = (out / files.pop()).read_text()
    harnesses = dict.fromkeys(b["harness"] for b in bindings.values() if "harness" in b)
    for path in harnesses:
        harness = (FORMAL / path).resolve()
        if not harness.is_relative_to(FORMAL) or harness.suffix != ".sv":
            raise ValueError("expected a verification harness in formal/")
        sv += "\n" + harness.read_text()

    batches = {}
    declarations = {name: [] for name in bindings}
    for name, binding in bindings.items():
        for (top, key), (opts, ports) in view_groups(binding, mixed, params).items():
            group = declarations[name]
            index = len(group)
            group.append(None)
            # Only slices of the same lowered design can share a translation.
            batch = (top, key, None if opts["slice"] else name)
            batches.setdefault(batch, (opts, []))[1].append((group, index, ports))

    for (top, _, _), (opts, spans) in batches.items():
        (fn, inputs, outputs), *peers = [p for _, _, ports in spans for p in ports]
        code = extract(sv, top, inputs, outputs, fn, views=peers, **opts)
        if len(spans) == 1:
            group, index, _ = spans[0]
            group[index] = code
            continue
        # Frame the translator's definitions without interpreting their bodies.
        # Replicas within one contract have already been compared by circt-lean.
        blocks = re.split(r"(?=^def )", code, flags=re.MULTILINE)
        labels = [list(dict.fromkeys(p[0] for p in ports)) for _, _, ports in spans]
        expected = [fn for names in labels for fn in names]
        if (blocks[0] or len(expected) != len(blocks) - 1 or
                any(not part.startswith(f"def {fn} ") for part, fn in zip(blocks[1:], expected))):
            raise ValueError("unexpected declaration sequence in shared translation")
        first = 1
        for (group, index, _), names in zip(spans, labels, strict=True):
            group[index] = "".join(blocks[first:first + len(names)])
            first += len(names)
    return {name: render_proof(name, binding, params, "\n".join(declarations[name]))
            for name, binding in bindings.items()}


def module_proof(out, name, binding, mixed=False, *, params=None):
    """Bind a complete source module and check the observed typed interface."""
    return module_batch(out, {name: binding}, mixed, params=params)[name]


def private_batch(out, bindings, mixed):
    import probe_proof

    result = module_batch(out, bindings, mixed)
    branches = probe_proof.split_modules(result.pop("ProbeBase"))
    return {name + ".lean": code for name, code in result.items()} | branches


def directory_obligation(out):
    n = len(json.loads((out / "fabric.json").read_text())["tiles"])
    if not 1 <= n <= 64:
        raise ValueError("unsupported directory geometry")
    h = max(1, (n - 1).bit_length())
    binding = json.loads((FORMAL / "modules.json").read_text())["Directory"]
    return module_proof(out, "Directory", binding, params=dict(n=n, h=h, ownerBits=h * 64))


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
        import hazard_proof
        import load_proof
        import permission_proof
        import tag_proof
        jobs.update({
            "Permission.lean": permission_proof.certificate,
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
        # Start the largest hierarchical slice before short leaf projections.
        results = {}
        bindings = json.loads((FORMAL / "modules.json").read_text())
        mixed = {"boom", "rocket"}.issubset(bus["tiles"])
        if "boom" in bus["tiles"]:
            results[pool.submit(tag_proof.modules, out)] = None
            private = {k: bindings.pop(k) for k in
                       ("ProbeBase", "Refill", "Data", "Replay", "ReplyBits", "ReplyA")}
            results[pool.submit(private_batch, out, private, mixed)] = None
        results.update({pool.submit(f, out): name for name, f in jobs.items()})
        proofs = {}
        for name, binding in bindings.items():
            if binding.get("tile") in bus["tiles"]:
                results[pool.submit(module_proof, out, name, binding, mixed)] = name + ".lean"
        if "boom" in bus["tiles"]:
            proofs["RVFI.lean"] = (FORMAL / "RVFI.lean").read_text()
            if extracted:
                extracted("RVFI.lean", proofs["RVFI.lean"])
            results[pool.submit(hazard_proof.modules, out)] = None
            for name in ("ReplyRoute.lean", "ReplyOrder.lean", "Reply.lean", "Flights.lean", "Transit.lean", "ProbeClock.lean", "Global.lean", "Visibility.lean",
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
