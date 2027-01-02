"""Bind the linked RTL and explicit observation cuts to typed Lean modules."""

import json
import re
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

from comb_proof import extract

FORMAL = Path(__file__).resolve().parents[2] / "formal"


def native_boom(out):
    """Select the port contract from the linked tile, including in proof snapshots.

    The native graph retains the annotated TLWidthWidget hierarchy. Selecting
    a contract never exempts its interface or its logic from translation.
    """
    with (out / "BoomTile.sv").open("rb") as source:
        import mmap
        with mmap.mmap(source.fileno(), 0, access=mmap.ACCESS_READ) as rtl:
            return rtl.find(b"\nmodule TLWidthWidget16(") >= 0


def manager_wiring(source, parameters):
    """Compare the two elaborated parents, including every generate iteration.

    This is a structural regression theorem. The independently translated
    transitions below establish functional properties of the children.
    """
    golden = (FORMAL / "FabricReference.sv").read_text()
    return extract(source + "\n" + golden, "NativeFabric", {}, {}, "manager_routes",
                   topology="FabricReference", parameters=parameters)


def port_obligation(out):
    depth = json.loads((out / "fabric.json").read_text())["transactions"]
    if type(depth) is not int or depth not in (4, 8, 16):
        raise ValueError("unexpected manager scheduler depth")
    binding = json.loads((FORMAL / "modules.json").read_text())["Ports"]
    return module_proof(out, "Ports", binding, params={"depth": depth, "ptr": depth.bit_length() - 1})


def certificates(out):
    """Reconstruct the Lean modules from the linked primitives."""
    import atomic_proof
    import axi_proof
    import bridge_proof

    bindings = json.loads((FORMAL / "modules.json").read_text())

    def proof(code, base="Std.Tactic.BVDecide"):
        return f"import {base}\nnamespace NativeSystem\n" + code + "\nend NativeSystem\n"

    def manager(name):
        return proof(module_proof(out, name, bindings[name]),
                     "Std.Tactic.BVDecide" if name == "Slot" else "Slot")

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
        jobs["Ports.lean"] = pool.submit(port_obligation, out)
        jobs["MemoryRTL.lean"] = pool.submit(axi_proof.refinement, out)
        directory = pool.submit(directory_obligation, out)
        atomic = pool.submit(atomic_proof.certificate, out)
        jobs["Ingress.lean"] = pool.submit(ingress_obligation, out)
        proofs.update(
            {
                "Slot.lean": manager("Slot"),
                "Transaction.lean": manager("Transaction"),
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


def native_memory_views(binding):
    """Retain the native metadata pins and both writeback valid outputs."""
    views = []
    for view in binding["views"]:
        fn = view.get("function")
        if fn == "metaRAM":
            inputs = view["inputs"] | {"io_read_bits_way_en": 8, "io_read_bits_tag": 20,
                                       "io_write_bits_tag": 20}
            view = dict(view, function="metaRAMNative", inputs=inputs)
        elif fn == "readHW":
            # The release build shares one named wire for these two pins.
            # Capture both outputs and independently translate their driver.
            inputs = {("wb.io_data_req_valid" if k == "wb.io_data_req_valid_0" else k): width
                      for k, width in view["inputs"].items()}
            inputs.update({"wb.io_meta_read_valid": 1, "metaReadArb.io_in_5_ready": 1})
            views.append({"top": view["top"], "function": "readPairHW", "slice": True,
                          "inputs": {"wb.state": 3, "wb.data_req_cnt": 3},
                          "outputs": {"wb.io_data_req_valid": 1, "wb.io_meta_read_valid": 1}})
            view = dict(view, function="readHWNative", inputs=inputs)
        views.append(view)
    return dict(binding, views=views)


def render_proof(name, binding, params, logic):
    template = (FORMAL / binding["template"]).read_text()
    functions = {view.get("function") for view in binding.get("views", [])}
    if "priorityNative" in functions:
        logic += """
noncomputable def priorityStep (m : BitVec 24) (tail : BitVec 5)
    (found : BitVec 1) (idx : BitVec 5) := priorityNative m tail 0 found idx

theorem priority_reset_independent (m : BitVec 24) (tail : BitVec 5)
    (rst found : BitVec 1) (idx : BitVec 5) :
    priorityNative m tail rst found idx = priorityStep m tail found idx := by rfl
"""
        template = template.replace("[priorityHW,priorityStep,", "[priorityHW,priorityStep,priorityNative,")
    if "metaRAMNative" in functions:
        logic += (FORMAL / "NativeMeta.lean.in").read_text() + "\n"
    if "readHWNative" in functions:
        logic += (FORMAL / "NativeRead.lean.in").read_text()
    if "queueRegsHW" in functions:
        logic += (FORMAL / "NativeReplay.lean.in").read_text()
    template = (template.replace("@meta_simp@", ", metaRAMNative" if "metaRAMNative" in functions or binding.get("native_tags") else "")
                .replace("@meta_view@", " metaRAMNative" if "metaRAMNative" in functions else "")
                .replace("@queue_regs@", ", queueRegsHW" if "queueRegsHW" in functions else "")
                .replace("@read_view@", " readHWNative" if "readHWNative" in functions else ""))
    if binding["template"] == "Xbar.lean.in":
        # The native hierarchy retains the one-bit I-cache D source. Prove
        # the zero source along with the rest of the routing invariant.
        full = "auto_anon_in_1_d_bits_source" in binding["outputs"]
        template = (template.replace("@ic_source@", "ic_d_source, " if full else "")
                    .replace("@ic_rule@", "ic_d_source = 0 ∧\n    " if full else ""))
    if binding["template"] == "IntegerALU.lean.in":
        full = "clock" in binding["inputs"]
        template = template.replace("@timing@", " 0 0" if full else "")
        if full:
            # Prove independence of both timing inputs on all three outputs
            # before specializing the common arithmetic interface.
            logic += """
theorem timing_independent (dw clk rst : BitVec 1) (fn : BitVec 5) (rhs lhs : BitVec 64) :
    dut dw fn rhs lhs clk rst = dut dw fn rhs lhs 0 0 := by rfl
"""
    if template.count("@logic@") != 1 or not logic.strip():
        raise ValueError(f"expected exactly one nonempty RTL binding for {name}")
    # Keep the complete CIRCT expression available for reduction and
    # proof checking. Only skip executable code generation for explicitly
    # named proof views, after the batch has been split into modules.
    for view in binding.get("views", [binding]):
        proof_only = view.get("proof_only", False)
        if type(proof_only) is not bool:
            raise ValueError(f"expected boolean proof_only in {name}")
        if proof_only:
            fn = view.get("function", "dut")
            logic, count = re.subn(rf"^def {re.escape(fn)} ", r"noncomputable \g<0>",
                                   logic, flags=re.MULTILINE)
            if count != 1:
                raise ValueError(f"expected one proof-only declaration for {name}.{fn}")
    for key, value in params.items():
        template = template.replace(f"@{key}@", str(value))
    return (template.replace("@namespace@", name).replace("@result@", binding.get("result", ""))
            .replace("@logic@", logic))


def batch_proofs(out, bindings, mixed=False, *, params=None, pool=None, shared_roots=(),
                 probe_roots=(), transition_roots=(), raw_views=(), root_instances=None):
    """Lower identical parents once within a single immutable RTL snapshot."""
    params = params or {}
    files = {binding["file"] for binding in bindings.values()}
    # Both exports use the same observation harness and argument order.
    # The native backend names the preserved scalar edges explicitly.
    taps = set()
    native = files == {"BoomTile.sv"} and native_boom(out)
    if native:
        bindings = {k: native_memory_views(v) if k in ("Permission", "Data") else v
                    for k, v in bindings.items()}
        spec = json.loads((FORMAL / "NativeObservations.json").read_text())
        taps = {k.removeprefix("fc_") for group in spec.values() for k in group}
        def adjust(view):
            if view.get("function") == "priorityStep":
                return dict(view, function="priorityNative", inputs=view["inputs"] | {"reset": 1})
            if view["top"] == "BranchKillableQueue" and view.get("function") == "queueHW":
                # The optimized build exposes a packed select tree. In the
                # native graph, bind the physical validity registers, then
                # prove the 16-way selector (including its alias) in Lean.
                inputs = dict(view["inputs"])
                if inputs.pop("_GEN") != 16:
                    raise ValueError("unexpected replay queue width")
                inputs.update({f"valids_{i}": 1 for i in range(15)})
                return dict(view, function="queueRegsHW", inputs=inputs)
            if view["top"] not in ("MSHRProbe", "GrantHoldProbe", "TagLSU", "PrivateDCacheProbe"):
                return view
            def rename(pins):
                return {("dut.fc_" + k[4:] if k.startswith("dut.") and k[4:] in taps else k): w
                        for k, w in pins.items()}
            return dict(view, inputs=rename(view["inputs"]), outputs=rename(view["outputs"]))
        bindings = {k: dict(v, native_tags=k == "TagBits", views=[adjust(view) for view in v["views"]]) if "views" in v else v
                    for k, v in bindings.items()}
    if len(files) != 1:
        raise ValueError("a translation batch must have one source file")
    # Workers pass the same immutable, NUL-terminated bytes to CIRCT.
    # Avoid encoding the entire tile independently on every thread.
    sources = [(out / files.pop()).read_bytes()]
    harnesses = {}
    for binding in bindings.values():
        paths = binding.get("harness", [])
        for path in [paths] if isinstance(paths, str) else paths:
            harnesses[path] = None
    for path in harnesses:
        harness = (FORMAL / path).resolve()
        if not harness.is_relative_to(FORMAL) or harness.suffix != ".sv":
            raise ValueError("expected a verification harness in formal/")
        if taps and path in ("TagObserve.sv", "ReplayObserve.sv"):
            text = re.sub(r"\bdut\.(\w+)", lambda m: "dut.fc_" + m[1] if m[1] in taps else m[0],
                          harness.read_text())
            if path == "ReplayObserve.sv":
                text = text.replace("output store, output hit);", "output store, output hit, output ready);")
                text = text.replace("  assign done =", "  assign ready = dut.fc_io_req_sec_rdy_0;\n  assign done =")
            sources.append(text.encode())
        else:
            sources.append(harness.read_bytes())
    sv = b"\n".join(sources)
    del sources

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

    if shared_roots or probe_roots or transition_roots:
        # Compatible entry points may share one import. Keep roots with
        # hierarchical observation ports separate, since adding a top can
        # change where a hierarchical reference is lowered. Never combine
        # unrelated uses of the same Lean name.
        if not set(shared_roots).isdisjoint(probe_roots):
            raise ValueError("a probe and its observed design need separate roots")
        merged, labels = {}, {}
        first_transition = None
        for batch, (opts, spans) in batches.items():
            top, key, _ = batch
            # Complete clocked tops share a lowering pipeline, with the
            # state and memory observation checked separately at each top.
            if (top in transition_roots and not opts["slice"] and opts["state"] is not None
                    and not any(opts[k] for k in ("parameters", "array_registers", "constants", "observe"))
                    and not (opts["indexed_arrays"] and opts["watch_row"])):
                first_transition = first_transition or batch
                target = merged.setdefault(first_transition, (opts, []))[1]
                mode = "watch" if opts["watch_row"] else "indexed" if opts["indexed_arrays"] else "plain"
                for group, i, ports in spans:
                    target.append((group, i, [(*p, top, opts["state"], mode) for p in ports]))
                continue
            probe = top in probe_roots
            if not opts["slice"] or (not probe and top not in shared_roots):
                merged[batch] = opts, spans
                continue
            names = {p[0] for _, _, ports in spans for p in ports}
            dest = next((g for g in labels if (g[0] in probe_roots) == probe
                         and g[1] == key and names.isdisjoint(labels[g])), batch)
            labels.setdefault(dest, set()).update(names)
            target = merged.setdefault(dest, (opts, []))[1]
            for group, i, ports in spans:
                target.append((group, i, [(*p, top) for p in ports]))
        batches = merged

    def lower(top, opts, spans):
        (fn, inputs, outputs, *_), *peers = [p for _, _, ports in spans for p in ports]
        extra = {"views": peers} if opts["slice"] else {"transitions": peers}
        if opts["slice"] and root_instances:
            roots = {top, *(p[3] for p in peers if len(p) > 3)}
            # Reuse a DUT only when this batch also observes its wrapper.
            # Standalone translations retain the original root contract.
            extra["root_instances"] = {k: v for k, v in root_instances.items()
                                       if k in roots and v[0] in roots}
        code = extract(sv, top, inputs, outputs, fn, module_closure=native, **extra, **opts)
        if len(spans) == 1:
            return [code]
        # Split only at the translator's checked declaration boundaries.
        blocks = re.split(r"(?=^def )", code, flags=re.MULTILINE)
        labels = [list(dict.fromkeys(p[0] for p in ports)) for _, _, ports in spans]
        expected = [fn for names in labels for fn in names]
        if (blocks[0] or len(expected) != len(blocks) - 1 or
                any(not part.startswith(f"def {fn} ") for part, fn in zip(blocks[1:], expected))):
            raise ValueError("unexpected declaration sequence in shared translation")
        first = 1
        parts = []
        for names in labels:
            parts.append("".join(blocks[first:first + len(names)]))
            first += len(names)
        return parts

    def translated():
        if pool is None:
            for (top, _, _), (opts, spans) in batches.items():
                yield spans, lower(top, opts, spans)
        else:
            pending = {pool.submit(lower, top, opts, spans): spans
                       for (top, _, _), (opts, spans) in batches.items()}
            for job in as_completed(pending):
                yield pending[job], job.result()

    # A large LSU import must not stall an unrelated cache proof. Assemble
    # on this thread in declaration order, regardless of completion order.
    for spans, parts in translated():
        for (group, index, _), code in zip(spans, parts, strict=True):
            group[index] = code
        for name in list(declarations):
            if None not in declarations[name]:
                logic = "\n".join(declarations.pop(name))
                yield name, logic if name in raw_views else render_proof(name, bindings[name], params, logic)
    if declarations:
        raise ValueError("missing typed hardware views")


def module_batch(out, bindings, mixed=False, *, params=None):
    return dict(batch_proofs(out, bindings, mixed, params=params))


def module_proof(out, name, binding, mixed=False, *, params=None):
    """Bind a complete source module and check the observed typed interface."""
    if name in ("BoomALU", "Xbar") and native_boom(out):
        if name == "BoomALU":
            binding = dict(binding, inputs=binding["inputs"] | {"clock": 1, "reset": 1},
                           outputs=binding["outputs"] | {"io_adder_out": 64, "io_cmp_out": 1},
                           result=".1")
        else:
            binding = dict(binding, outputs=binding["outputs"] | {"auto_anon_in_1_d_bits_source": 1})
    return module_batch(out, {name: binding}, mixed, params=params)[name]


def private_batch(out, bindings, mixed, extracted=None, *, buffer_links=None):
    import probe_proof
    import tag_proof

    proofs = {}
    if buffer_links is not None:
        import buffers_proof
        bindings = bindings | {"Buffers": {"file": "BoomTile.sv", "views": [buffers_proof.corrupt_view()]}}
    shared = {"BoomNonBlockingDCache", "BoomMSHRFile",
              "BranchKillableQueue", "BranchKillableQueue_1"}
    # CIRCT can elaborate these observation wrappers as independent tops
    # of one compilation unit. Keep bare DUTs out of that unit so Slang
    # never routes a probe through an unrelated top-level instance.
    # TagLSU is much larger than the cache probes. Sharing it serializes
    # Load, Permission and HazardBits behind unrelated LSU lowering.
    probes = {"MSHRProbe", "PrivateDCacheProbe", "GrantHoldProbe"}
    root_instances = {}
    if buffer_links is not None:
        # The native tile exposes a read-only observation on each DUT.
        # Elaborate each wrapper once. Separate DUT views still bind the
        # original module inputs, never the wrapper's disconnected pins.
        root_instances = {"BoomNonBlockingDCache": ("PrivateDCacheProbe", "dut"),
                          "BoomMSHRFile": ("GrantHoldProbe", "dut")}
        shared.update(probes)
        probes = set()
    transitions = {"DataBankProbe", "L1MetadataArray", "ForwardingAgeLogic", "LoadReplyRam"}
    raw = ("Buffers",) if buffer_links is not None else ()
    dcache = None
    with ThreadPoolExecutor(max_workers=4) as pool:
        for name, code in batch_proofs(out, bindings, mixed, pool=pool, shared_roots=shared,
                                       probe_roots=probes, transition_roots=transitions,
                                       raw_views=raw, root_instances=root_instances):
            if name in raw:
                # Waiting here would hold up unrelated ready Lean modules.
                dcache = code
                continue
            if name == "ProbeBase":
                group = probe_proof.split_modules(code)
            elif name == "TagBits":
                group = tag_proof.split_modules(code)
            else:
                group = {name + ".lean": code}
            for key, source in group.items():
                if extracted:
                    extracted(key, source)
                proofs[key] = source
    if buffer_links is not None:
        if not dcache:
            raise ValueError("missing DCache corrupt-bit view")
        key = "Buffers.lean"
        proofs[key] = buffers_proof.joined_certificate(buffer_links.result(), dcache)
        if extracted:
            extracted(key, proofs[key])
    return proofs


def directory_obligation(out):
    n = len(json.loads((out / "fabric.json").read_text())["tiles"])
    if not 1 <= n <= 64:
        raise ValueError("unsupported directory geometry")
    h = max(1, (n - 1).bit_length())
    binding = json.loads((FORMAL / "modules.json").read_text())["Directory"]
    return module_proof(out, "Directory", binding, params=dict(n=n, h=h, ownerBits=h * 64))


def ingress_obligation(out):
    from build import module_mode

    n = len(json.loads((out / "fabric.json").read_text())["tiles"])
    # Lean 4.19 can elaborate a reset simplification that the kernel
    # rejects on a three-hart arbiter. Use the original bit-vector proof
    # there. The module SDK can reduce the same reset cone directly.
    reduction = "first\n  | simp <;> decide\n  | " if module_mode() else ""
    params = dict(n=n, h=max(1, (n - 1).bit_length()), width=n + 2, reset_reduction=reduction)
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


def cache_certificates(out, *, extracted=None, shared_only=False, private_tile=None):
    """Report independent cones as they finish, from one snapshot of the linked RTL."""
    import wiring_proof

    bus = json.loads((out / "fabric.json").read_text())
    n = len(bus["tiles"])
    depth = bus["transactions"]
    bindings = json.loads((FORMAL / "modules.json").read_text())
    mixed = {"boom", "rocket"}.issubset(bus["tiles"])
    # Reset-enabled systems still check wrapper connectivity against
    # the final linked header. Only tile internals use the normal branch.
    tile = out if private_tile is None else private_tile
    jobs = {"Cache.lean": cache_obligation, "Wiring.lean": wiring_proof.certificate}
    proofs = {}
    # These sources are independent of graph translation. Submit them
    # immediately so imports alone determine when Lean may start them.
    for name in ("CacheLink", "CacheLive", "Isolation", "Coherence"):
        proofs[name + ".lean"] = (
            (FORMAL / (name + ".lean.in")).read_text()
            .replace("@ptr@", str(depth.bit_length() - 1))
            .replace("@h@", str(max(1, (n - 1).bit_length())))
            .replace("@n@", str(n))
        )
    if not shared_only and "boom" in bus["tiles"]:
        import buffers_proof

        jobs.update({
            "Buffers.lean": buffers_proof.certificate,
            "BufferGraph.lean": buffers_proof.graph,
            "Grants.lean": buffers_proof.grants,
        })
        proofs["RVFI.lean"] = (FORMAL / "RVFI.lean").read_text()
        for name in ("Hazard", "ReplyRoute", "ReplyOrder", "Reply", "Flights", "Transit",
                     "ProbeClock", "Global", "Visibility", "Snoop", "Collector", "Match",
                     "Latest", "CoreLoad", "LoadGrant", "Private", "Eviction"):
            proofs[name + ".lean"] = (FORMAL / (name + ".lean.in")).read_text()
    if extracted:
        for name, code in proofs.items():
            extracted(name, code)
    # The native imports release the GIL and share immutable SV bytes.
    # Keep the private worker separate from the jobs it awaits.
    with ThreadPoolExecutor(max_workers=4) as pool:
        results = {}
        if not shared_only and "boom" in bus["tiles"]:
            keys = ("LoadLSU", "Load", "ProbeBase", "Data", "Permission", "HazardBits",
                    "TagBits", "Replay", "LoadMiss", "Refill", "ReplyBits", "ReplyA")
            private = {k: bindings.pop(k) for k in keys}
            # Native Buffers uses the very same complete DCache import as
            # the private data, reply and refill views. Run only the
            # independent frontend and wiring imports on the other worker.
            buffer_links = None
            if native_boom(tile):
                del jobs["Buffers.lean"]
                buffer_links = pool.submit(buffers_proof.native_links, tile)
            results[pool.submit(private_batch, tile, private, mixed, extracted,
                                buffer_links=buffer_links)] = None
        for name, f in jobs.items():
            source = tile if name in ("Buffers.lean", "BufferGraph.lean") else out
            results[pool.submit(f, source)] = name
        for name, binding in bindings.items():
            if not shared_only and binding.get("tile") in bus["tiles"]:
                source = tile if binding["file"] == "BoomTile.sv" else out
                results[pool.submit(module_proof, source, name, binding, mixed)] = name + ".lean"
        for job in as_completed(results):
            name = results[job]
            if name is None:
                proofs.update(job.result())
            else:
                proofs[name] = job.result()
                if extracted:
                    extracted(name, proofs[name])
    return proofs
