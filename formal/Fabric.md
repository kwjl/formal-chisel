# Lean 4 checks for the nonblocking Chipyard fabric

A system using `NativeFabric` publishes **24 checked Lean sources**.
One covers the platform, 17 cover the manager and memory path, and six
cover the shared cache and its connections. Large BOOM v4 adds 12 for
the private DCache and TileLink path, giving **36 for BOOM-64**. Linking
`NativeAXI4TL.sv` adds `Bridge.lean` independently. Lean checks two-state
projections of the configured RTL. These include safety through stalls
and conditional progress under the client and memory contracts below.

## Follow a read through the fabric

Start with [Coherence.lean.in](Coherence.lean.in) or the specialized
`Coherence.lean` in a product. Each 64-byte line has four 128-bit sectors.

* **Ownership.** `drained_before` proves that leaving SNOOP requires a
  response for each initially set probe or write-through invalidation bit.
  This needs no fairness. Given the last directory installation for a line
  and a fresh well-formed acquire by another client, `prior` and `targets`
  derive the old owner's target bit from arbitration and directory updates.
  Under fairness, `handoff` proves that owner responds before the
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
  those conditions. This part of the argument starts at the manager pins.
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

## Follow a BOOM v4 dirty probe

Start with [Eviction.dirty_revoke](Eviction.lean.in). Choose an arbitrary
successful toN lookup with one matching modified way. The theorem computes
the next two probe states from the tag row. At entry to writeback it takes
an idle, well-formed writeback engine, a legal arbiter state and arbitrary
data RAM. For an active, reset-free probe reaching a valid metadata write
with the arbiter ready, and no intervening valid installation of this tag,
Lean proves all of the following.

1. The controller keeps the lookup's address and source. Exactly four
   handshakes have occurred at the **DCache C port**. Stalled valid cycles
   do not add a beat. For each count 0 through 3 the proof finds an actual
   handshake before the metadata write, with ProbeAckData, size 6, TtoN,
   the original source and the line address.
2. Each beat equals the selected way and sector in the SRAM immediately
   after its accepted read edge. The proof follows the address, two-cycle
   synchronous read, writeback storage and C mux. It allows concurrent
   stores and refills, so the four reads can observe different cycles.
3. The accepted metadata write clears every matching way. With
   [Private.miss_until_install](Private.lean.in), the block stays absent
   and the ordinary hit, store and hit response remain suppressed through
   any number of updates without a matching installation. The separate
   `revoke_history` proof also handles multiple matching tags.

The independent [Grants.replay_safe](Grants.lean.in) theorem covers the
replay path that bypasses ordinary lookup. It takes the manager's actual
grant parameter through reset and both D buffers. During replay a dequeued
store needs a hit and exclusive permission. Exclusive permission must have
been retained, gained on grant completion, or taken from matching exclusive
metadata on primary allocation. The induction watches every possible slot
in the 15-entry replay queue and its output register, including branch kills.
Source selection and kill masks can suppress arbitrary transfers.

These are local results. The manager proof starts with the C beat accepted
at the manager. Proving that every private response reaches that input in
the same global history still requires linking all outstanding transactions
through the crossbar, both buffer stages and the other harts.

## Generate and replay

With native tools and public archives provisioned, run from the repo root.
The target compiles a generator once and elaborates five product specs.
The two-hart CVA6 example includes the optional AXI bridge.

```sh
make protocol-products
make verify-private-cache
cat build/products/cva6_smp/fabric.json
cat build/products/boom64/Eviction.lean
```

To recheck the published proofs, start at the repo root with Lean 4.19.0
on PATH. The script compares the expected modules and source hashes with
the manifest, then writes compiled modules in dependency order to an empty
directory. Re-elaborate the spec to repeat RTL extraction and link checks.

```sh
cd build/products/boom64
python3 - <<'PYTHON'
import hashlib, json, os, subprocess, tempfile
from pathlib import Path

manifest = json.loads(Path("manifest.json").read_text())
modules = """Platform Slot Directory Monitor Atomic Memory Fabric Transaction
             Composition Transfer Ingress Ports Selection Routing Progress AXILive
             Network Live Cache CacheLink Wiring CacheLive Isolation Coherence""".split()
if "boom" in json.loads(Path("fabric.json").read_text())["tiles"]:
    modules.extend("""Buffers Xbar Permission Data Replay ProbeBase ProbeUnit
                      Probe Writeback Private Eviction Grants""".split())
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
| [Wiring](Wiring.lean.in) | Constructs the reset and subsequent cache, response and AXI transitions from the named connections. `connected` proves `Cache.Link` by reduction. `tile_routes` checks the BOOM instances against their negotiated slots. |
| [Buffers](Buffers.lean.in), [Xbar](../cold/chipyard/buffers_proof.py) | Payload packing and FIFO conservation for the emitted TLBuffers, order across two buffers with a transparent intermediate map, source selection, A arbitration and burst lock, B/C/D/E routing. |
| [Permission](Permission.lean.in), [Private](Private.lean.in) | Four MSHR writers, 64-set reset sweep, eight-way masked tag updates, probe capture and invalidation, ordinary lookup and access gating. |
| [ProbeBase, ProbeUnit, Probe, Writeback](Probe.lean.in) | The resolved combinational connections, state machines, C arbitration, dirty response count and provenance of each buffered sector. |
| [Data](Data.lean.in), [Eviction](Eviction.lean.in) | Eight 256-row banks of 128 bits, aligned store merge, forwarding, refill priority and writeback data from SRAM through C handshakes to invalidation. |
| [Replay](Replay.lean.in), [Grants](Grants.lean.in) | Reset induction over queue occupancy and MSHR permission changes, manager B and D constants, and authority to replay a store. |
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
   primitives and negotiated depth. The emitted `NativePlatform.sv`,
   `NativeSystem.sv`, `fabric.json` and any Large BOOM v4 `BoomTile.sv`
   join the proof graph after lowering. Before publication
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
4. [Wrapper extraction](../cold/chipyard/wiring_proof.py) resolves the
   named instances, the manager wildcard, clock and reset, pause gate,
   response mux, 23 AXI pins and 42 TL-C pins per BOOM instance. Unsupported
   drivers and pin shapes stop generation. The extractor emits a Lean
   function in dependency order. The proof checks the resulting internal
   drives for arbitrary register and external input values, then clocks the
   connected system. A `System` pairs that execution with a manager circuit
   indexed by its exact AXI trace. `read_from_A`, `write_from_C` and
   `dirty_handoff` derive the command, result and cache links internally.
5. The [buffer](../cold/chipyard/buffers_proof.py),
   [metadata](../cold/chipyard/permission_proof.py),
   [probe](../cold/chipyard/probe_proof.py),
   [RAM](../cold/chipyard/data_proof.py) and
   [replay](../cold/chipyard/replay_proof.py) extractors specialize the
   BOOM v4 module definitions once for all harts sharing the tile. They
   check replicated pin maps, SRAM shapes and writer priority before
   projecting the logic. The controller proofs use the computed feedback
   signals in their clock functions.
6. Lean checks bit-vector facts with `bv_decide` and uses induction and
   descending ranks for histories and unbounded executions. The trusted
   base includes the extractors, CIRCT, wrapper checks and Lean's native
   certificate checking. A digest pins the reviewed manager wiring outside
   the extracted logic. It detects changes and cannot establish the
   semantics of omitted wiring.

## Assumptions and limits

* **Manager.** The [Circuit](Network.lean.in) relation still specifies
  register clocks, input selection and reductions, including `Routed`,
  `PortNets`, `BusNets`, directory connections and pending-mask reductions.
  From these equations Lean derives the per-client `Ports.Wiring`, owner
  handoff, tag and address routing and pairwise exclusion. `Coupled` now
  requires only aligned request traffic. Equivalence of every SystemVerilog
  driver to this relation remains open.
* **Private data.** The local BOOM v4 proof permits arbitrary external
  LSU operands and refill writes. It uses a one-hot dirty hit, no intervening
  same-tag installation, and a completed metadata handshake. It does not
  show that every request reaches this point, that all installations carry
  current data and permission, or that every replay belongs to the current
  ownership epoch. The inner D path drops denied and corrupt indications.
  Successful transfers are required. A global single-writer and latest-data
  theorem over all concurrent private caches remains open.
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
  proprietary CPUs beyond the transitions checked here. The private proofs
  are specific to Large BOOM v4. Other CPUs, arbitrary bridge payloads,
  four-state behavior, RVWMO, ISA execution and whole-SoC equivalence
  are outside the claims.

Run `make verify-private-cache` for BOOM-64 and mutations of the linked
wrapper, D grant, FIFO, crossbar, MSHR, data RAM, permission and probe logic.
The [wiring regression](../tests/wiring_proof.py) requires Lean to reject
well-typed changes including a swapped memory response, shifted payload,
wrong source partition and changed grant permission. It separately checks
rejection of unsupported RTL by the extractor.

Run `make verify-fabric-proofs` for translation, mutation, scheduling and
digest checks. [Ingress mutations](../tests/scheduler_proof.py) include
forcing either A/C turn permanently, which breaks progress even with
one-hot winners. `make verify-protocol-adapters` also builds products and
runs RTL protocol regressions. `make boot-protocol-adapters` runs dirty
handoffs and contended SMP tests.
