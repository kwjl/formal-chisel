# Lean 4 checks for the nonblocking Chipyard fabric

A generated system using `NativeFabric` publishes **23 checked Lean sources**.
One covers the platform, 17 cover the manager and memory path, and five
cover the shared cache and its connections. Products linking
`NativeAXI4TL.sv` add **Bridge.lean** for 24. The proofs cover the
two-state RTL projections of the configured system. Safety holds across
stalls. Progress depends on the client and memory contracts below.

## Follow a read through the fabric

Start with [Coherence.lean.in](Coherence.lean.in) or the specialized
`Coherence.lean` in a product. Each 64-byte line has four 128-bit sectors.

* **Ownership.** `drained_before` proves that leaving SNOOP requires a
  response for each initially set probe or write-through invalidation bit.
  This needs no fairness. Given a previous grant, the corresponding
  directory target bit and a fresh well-formed acquire by another client,
  `handoff` proves under fairness that the old owner responds before the
  last D transfer. The manager observes GrantAck before the slot becomes
  free. The theorem allows the acknowledgement to overlap delivery.
* **Data.** `read_from_A` starts at the accepted A request for a noncorrupt
  Get or 64-byte AcquireBlock. For any requested sector in tracked RAM,
  it finds a later memory-path handshake and then a D handshake for that
  beat. If D is not denied, the data equals the serialized RAM image at
  **that sector's issue edge**. `first_reply` and `end_to_end` cover
  local hits, two-beat AXI misses, response collisions, buffering and D
  stalls. Each sector has its own issue time.
* **Writes.** The reference image starts arbitrary and merges enabled
  bytes on each accepted RAM store. `write_from_C` follows any accepted
  dirty beat, including a continuation, from the manager's C input through
  the indexed payload array to a full-sector store at the correct address.
  `last_write` proves that a full
  sector store determines that sector at any later edge with no intervening
  store to it. This gives the value seen by a later successful read under
  those conditions. The client must supply the correct dirty bytes.
  The continuation case assumes the corresponding collecting context.
* **Dirty handoff.** `dirty_handoff` combines the C and A results for
  distinct slots on the same line. When the reader remains in SNOOP
  through acceptance of the dirty beat, the store must precede the read.
  If there is no intervening store to that sector and D succeeds, D
  returns the bytes from C. The proof covers hits and misses.
* **Progress.** `retires` in [Live](Live.lean.in) shows that from any cycle
  each manager slot eventually reaches FREE. The proof rules out a
  permanent wait in each phase, drains the finite set of snoop bits and
  shows that a conflicting release can finish independently of the snoop.
  There is no cycle bound or guarantee of admission for a request that
  never becomes continuously eligible.

## Generate and replay

With native tools and public archives provisioned, run from the repo root.
The target compiles a generator once and elaborates five product specs.
The two-hart CVA6 example includes the optional AXI bridge.

```sh
make protocol-products
cat build/products/cva6_smp/fabric.json
cat build/products/cva6_smp/Coherence.lean
```

To recheck the published proofs, start at the repo root with Lean 4.19.0
on PATH. The script compares the expected modules and source hashes with
the manifest, then writes compiled modules in dependency order to an empty
directory. Re-elaborate the spec to repeat RTL extraction and link checks.

```sh
cd build/products/cva6_smp
python3 - <<'PYTHON'
import hashlib, json, os, subprocess, tempfile
from pathlib import Path

manifest = json.loads(Path("manifest.json").read_text())
modules = """Platform Slot Directory Monitor Atomic Memory Fabric Transaction
             Composition Transfer Ingress Ports Selection Routing Progress AXILive
             Network Live Cache CacheLink CacheLive Isolation Coherence""".split()
if "NativeAXI4TL.sv" in Path("filelist.f").read_text().splitlines():
    modules.append("Bridge")
files = [name + ".lean" for name in modules]
if sorted(files) != sorted(manifest["lean"]):
    raise SystemExit("Unexpected proof set")
with tempfile.TemporaryDirectory() as work:
    for name in files:
        src = Path(name)
        if hashlib.sha256(src.read_bytes()).hexdigest() != manifest["sha256"][name]:
            raise SystemExit(f"Changed proof {name}")
        subprocess.run(
            ["lean", "-DwarningAsError=true", "--root=" + str(Path.cwd()),
             "-o", Path(work) / src.with_suffix(".olean"), src.resolve()],
            env=dict(os.environ, LEAN_PATH=work), check=True,
        )
PYTHON
```

See [generator usage](../cold/chipyard/GENERATORS.md) and the
[CPU contract](../cold/chipyard/CPU_ADAPTERS.md) for other configurations.

## Where the claims come from

| Modules | Checked behavior |
| --- | --- |
| [Platform](../cold/chipyard/native_system.py) | Checks negotiated hart IDs, address and source ranges, cache geometry, transaction capacity, tag widths and snoop routes against the linked system. |
| [Ingress](Ingress.lean.in), [Routing](Routing.lean.in) | The A/C turn bit and per-channel priority masks select one eligible client. `served` proves a continuously eligible bit wins even under contention. `entry` and `shared` derive slot admission and pairwise constraints from the winner, free and collecting masks and conflict reductions. |
| [Ports](Ports.lean.in), [Selection](Selection.lean.in) | Rotating B, invalidation, D and memory selectors hold stalled grants. `issue_phase` and `d_phase` establish selected slot eligibility across stalls, including D from COMPLETE through DELIVER. `progress` accounts for multibeat delivery and the memory bypass. |
| [Slot](Slot.lean.in), [Fabric](Fabric.lean.in), [Directory](Directory.lean.in) | Slot transitions, snoop clearing and line exclusion. Two live A transactions cannot own one line. A same-line C writeback can overlap A only during collection or snoop. Directory lookup retains the prior grant target across arbitrary collisions until another grant for that line. |
| [Progress](Progress.lean.in), [Network](Network.lean.in), [Live](Live.lean.in) | Phase and beat progress, `scheduled` and `exclusion` over connected slot projections, and conditional retirement. The manager derives memory readiness from the AXI path. |
| [Memory](AXI.lean.in), [AXILive](AXILive.lean.in) | ID ownership, payload stability, AR/AW/W ring order, byte strobes and read assembly. A completed ID retires through the held rotating arbiter despite local-hit collisions. Under AXI fairness, `returns` proves eventual tagged response for each accepted command. |
| [Cache](Cache.lean.in), [CacheLink](CacheLink.lean.in), [CacheLive](CacheLive.lean.in) | Reset, hit, store invalidation, aliasing and refill behavior for an arbitrary row. Every hit agrees with the byte image given valid refills. The linked response and memory transitions establish refill validity and `read_returns` under the response and fairness contracts. |
| [Isolation](Isolation.lean.in), [Coherence](Coherence.lean.in) | `noninterference` excludes reuse of the pending tag or line through the return edge. `isolated` derives the cache response contract from manager exclusion, wiring and slave behavior. The final proofs connect A, the shared cache, AXI and D. |
| [Transfer](Transfer.lean.in) | Checks collection and issue of a watched dirty sector, the progress of each requested read beat and the conditions for retiring grants. These checks can run in parallel with AXI verification. |
| [Monitor](Monitor.lean.in), [Transaction](Transaction.lean.in) | `sc_history` connects the comparator to an unbroken successful LR at the same address and size, including competing mutations and response priority. Captured transaction fields survive stalls. A successful AMO read issues a write and a denied read goes to completion. |
| [Atomic](Atomic.lean), [Composition](Composition.lean.in) | Masked W/D ALU semantics, tagged read capture, exclusive read-modify-write window and AXI write beats. `sc_from_history` and `no_store` rule out memory issue after a failed SC. AXI adapter products also check atomic authorization, alignment, strobes and reply data/status. |
| [Bridge](Bridge.lean.in), when linked | AXI-to-TL read/write choice, source reservation and command FIFO cursor rules for depths 2, 4, 8 and 16. A direction wins within two eligible opportunities. `burst_service` proves the current queue head eventually pops given stable burst length and recurring opportunities. |

The atomic claims cover naturally aligned 32- or 64-bit operations in
tracked RAM. A fresh conflicting dirty release is blocked after the AMO
read. Clean ProbeAck can still proceed without a free slot. The
[directed regression](../tests/fabric_nb.sv) exercises that conflict
through the last D handshake. The proofs make no rollback claim for
failed writes or faulty devices.

## RTL extraction and trust boundary

1. [The driver](../cold/chipyard/native_system.py) starts fabric proofs
   alongside tile elaboration using the ordered clients, selected RTL
   primitives and negotiated depth. The emitted `NativePlatform.sv` and
   `fabric.json` join the proof graph after lowering. Before publication
   the driver checks the linked inputs against the snapshots and requires
   each relevant RTL file exactly once. Lean uses a fresh module directory
   on every build. The product contains source certificates and hashes.
2. [Manager extraction](../cold/chipyard/fabric_proof.py) projects a slot,
   a snoop bit, a reservation and a result sector. It preserves old-state
   reads and last-assignment priority. The [ingress](../cold/chipyard/scheduler_proof.py),
   [port](../cold/chipyard/port_proof.py), [directory](../cold/chipyard/directory_proof.py),
   [atomic](../cold/chipyard/atomic_proof.py) and optional
   [bridge](../cold/chipyard/bridge_proof.py) extractors use the actual
   winner logic and register updates. `circt-verilog --ir-hw` lowers
   the combinational projections. The [importer](../cold/chipyard/comb_proof.py)
   translates supported HW/comb operations to Lean bit vectors.
3. [Cache extraction](../cold/chipyard/cache_proof.py) checks the emitted
   SRAM wrapper, asynchronous lookup and clocked writers. It projects one
   arbitrary column of the packed valid bits, retains the write index and
   data, and shares old state when lookup and watched rows alias. ROM and
   device data remain inputs. The [AXI reader](../cold/chipyard/axi_proof.py)
   directly parses the restricted clocked RTL of `NativeMemory.sv` and
   `NativeResponses.sv`, including indexed arrays and ordered assignments.
4. Lean checks bit-vector facts with `bv_decide` and uses induction and
   descending ranks for histories and unbounded executions. The trusted
   base includes the extractors, CIRCT, wrapper checks and Lean's native
   certificate checking. A digest pins the reviewed manager wiring outside
   the extracted logic. It detects changes and cannot establish the
   semantics of omitted wiring.

## Assumptions and limits

* **Connections.** `Routed`, `Ports.Wiring`, `Network`, `Coupled`,
  `Cache.Link`, `WritePath` and `DataPath` state the remaining signal correspondences.
  They include the winning request and eligibility reductions, collecting
  and owner comparisons, phase and mask sharing, probe/ack decoding,
  stall detection, tag and address routing, result-cell updates and
  ready/valid links. Directory history and its target-bit connection are
  premises of `handoff`. Lean derives slot legality and pairwise exclusion
  from these connections. The complete top-level netlist has no formal
  equivalence proof to these records.
* **Client progress.** On a reset-free suffix, held B, invalidation and D
  transfers eventually see ready, waiting grants receive E, and pending
  probe replies or collection beats eventually present a persistent
  eligible bid whose win supplies the required event. After probes and
  invalidations drain, new same-line C traffic must eventually cease if
  snooping persists. The bridge separately requires recurring downstream
  openings, source and response credits and available input beats.
* **Memory.** A continuously valid AR, AW or W eventually sees ready.
  Accepted reads receive a matching final R beat and completed AW/W pairs
  receive a matching B. For data correctness `Slave` requires two legal
  successful R beats for a successful read with bytes from the image at
  issue. All writers must share this domain and honor byte strobes.
* **Boundary.** Clients must obey TL-C permissions, alignment, probes,
  beat order and GrantAck. A write-through client must finish invalidation
  before acknowledging it. These are interface obligations for public and
  proprietary CPUs. The proofs do not verify private caches, vendor CPU
  logic, arbitrary bridge payloads, four-state behavior, RVWMO, ISA
  execution or whole-SoC equivalence.

Run `make verify-fabric-proofs` for translation, mutation, scheduling and
digest checks. [Ingress mutations](../tests/scheduler_proof.py) include
forcing either A/C turn permanently, which breaks progress even with
one-hot winners. `make verify-protocol-adapters` also builds products and
runs RTL protocol regressions. `make boot-protocol-adapters` runs dirty
handoffs and contended SMP tests.
