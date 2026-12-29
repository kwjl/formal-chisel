---
name: formal-chisel-private-core
description: Integrate, build or check proprietary, NDA, licensed and internal CPU IP in Formal Chisel, including mixed public/private SoCs, private Chisel and .fcgen generators, vendor RTL, encrypted IP and black-box interfaces. Use when any source, spec, patch, result or interface has restricted disclosure.
---

# Proprietary core integration

Work only within the user's authorized environment and disclosure scope. Protect the entire combined product when any component is private. Include specifications, logs, proofs, performance numbers, waveforms and metadata. System `.fcgen` files can contain full Scala sources. Module archives retain implementation details. `product.json` records the spec.

## Establish what can be processed

- Use the user's existing approval, supplied delivery type, intended top and available local job. Distinguish permission to run a build from permission to reveal source, diagnostics or results. Avoid reading private contents into chat, web queries, cloud tools or delegated contexts outside that scope. Use an anonymous fixture when only public development is permitted.
- Use a provisioned, trusted machine and a dedicated private workspace outside the public checkout. For local-only jobs, use an approved isolated host. Process arguments may contain paths, names and parameter values. The helper controls log and output placement. Host access, networking, storage synchronization and retention remain under the operator's control.
- Avoid public source registries, repository caches, remote CI, shell tracing and automatic uploads for this work. Even ignored directories may be synchronized. Do not place private artifacts in skill files or commit them to the public repository. If the workspace or required license is missing, keep working on the allowed interface or synthetic test and identify what is blocked.

## Run the appropriate job

From the Formal Chisel checkout use the [local runner](scripts/run_private.py) with a prepared `FC_PRIVATE_ROOT` and `job.json`. Run a preconfigured job without printing the environment or reading its inputs into the conversation. Use [job formats and controls](references/jobs.md) to create or troubleshoot a job in an approved environment.

```sh
python3 -I .agents/skills/formal-chisel-private-core/scripts/run_private.py
```

If the skill is installed separately, use the script relative to this SKILL.md. Never provision tools or obtain private inputs by a public downloader as part of the private job.

| Input | Action and evidence |
| --- | --- |
| Authorized Scala source | List only the required files. Compile once, then bind one or more specs. Check independent width contracts and the effect of changed parameters. The frontend implements a Scala subset. |
| Trusted `.fcgen` | Reuse directly with new specs. A checksum identifies corruption. Establish provenance separately. |
| Mixed system | Register local RTL or a compiled Chisel CPU through `cpuAdapters` on an upstream job. Choose the word, coherent TileLink-C or nonblocking 64-bit AXI4 contract in `cold/chipyard/CPU_ADAPTERS.md`. Add coherent Rocket/BOOM harts, a supported fabric or an MMIO peripheral as needed. |
| Plain self-contained SV or Verilog | Import the complete ordered RTL with its real wrapper top. The runner checks elaboration and linking only. Test behavior separately. |
| Encrypted IP, licensed netlist or interface-only delivery | Use the vendor-approved local tool and model when authorized. Preserve the opaque boundary. Use only permitted interface information for a stub. Keep implementation checks pending until the delivered IP is linked and exercised. |

## Verify the boundary and report precisely

For an adapter, check reset polarity and vector, hart identity, interrupt routing, widths, transaction IDs, byte enables, ordering, stalls, errors and coherence against the approved contract. Test reset to first fetch, memory traffic and interrupt acknowledgement with the real model when available. Treat black-box behavior as explicit assumptions in wrapper proofs.

For TileLink-C, check the negotiated probe source, all five channels,
dirty writeback and GrantAck. For AXI4, verify the ID width, queue depth,
response ordering and W-before-AW behavior. The shared RAM must echo
AXI IDs. Check `interconnect.transactions` separately from `axiDepths`.
Plain AXI4 receives no probes. Use `axi4wt` only for a supplier-approved
write-through interface implementing snoops and atomics. Verify stale
refill suppression, peer stores, AMOs and LR/SC before claiming SMP support.

When comparing builds, keep raw timing and process data within the approved workspace. Track cold wall time (100×), total CPU seconds (10×) and peak aggregate RSS (10×) against the same Scala workload. Separate archive reuse. If a matched reference is unavailable, give absolute measurements only. The public BOOM comparison does not establish private core performance.

For generated products, distinguish Lean 4 interface, address, identifier and cache checks from CPU behavior or ISA equivalence. Give only the approved summary. If the job fails, keep the raw log private, diagnose locally within scope or reproduce with a synthetic example. Keep earlier successful products separate from a failed batch. Follow the workspace's retention rules.
