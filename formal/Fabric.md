# Lean 4 checks for the nonblocking Chipyard fabric

A system using `NativeFabric` starts with **26 checked Lean sources**.
One covers the platform, 19 cover the manager and memory path, and six
cover the shared cache and its connections. Large BOOM v4 adds 39 for
the private DCache and TileLink path, plus the shared retirement contract
and a [whole-module ALU proof](Sail.md), giving **67 for BOOM-64**.
Big Rocket adds its own ALU proof. Each family contributes once. Linking
`NativeAXI4TL.sv` adds `Bridge.lean` independently. Lean checks two-state
projections of the configured RTL. These include safety through stalls
and conditional progress under the client and memory contracts below.

## Direct hardware translation

The [module contracts](modules.json) select the linked SystemVerilog file,
module, parameter values, ports, registers and Lean template. The
[translator](../cold/direct/README.md) imports SystemVerilog through
Slang into CIRCT and walks typed operations and child instances. It
rejects unsupported dependencies. The following checks use that path.

* [Slot](Slot.lean.in) and [Transaction](Transaction.lean.in) use
  [observation modules](ManagerObserve.sv) that connect instances of
  the same RTL primitives as [NativeFabric](../cold/chipyard/NativeFabric.sv).
  `NativeSlotControl` computes the ordered updates and the write enables.
  Each `NativeTargetUpdate` handles one probe and invalidation bit. Each
  `NativeWordUpdate` handles one payload and mask lane. The Lean functions
  quantify over the selected target and lane. Cross-slot reductions and
  returning data enter at explicit ports. No Python pass rewrites
  nonblocking assignments or infers the priority of overlapping writes.
* [Ports](Ports.lean.in) uses the instantiated round-robin selector,
  entry picker, B/I/D channel state, issue cursor, handshakes, probe match,
  request classification, phase and response checks. The [scheduler
  regression](../tests/port_proof.py) checks depths 4, 8 and 16 and
  requires semantic counterexamples for fourteen mutations.
* [Ingress](Ingress.lean.in) models the instantiated `NativeIngress`
  hierarchy and its three priority registers. `Router.source_pin` connects
  the selected index to the same `NativeWinners` logic used for the
  [directory](Directory.lean.in). The manager graph comparison covers
  the parent instance and each generated slot. [Grant parameters](Grants.lean.in) come from the
  configured manager output buses. Every lane must be the same constant.
* [Cache](Cache.lean.in) checks the actual line and valid-bit updates
  for an arbitrary watched row. `read_index` connects the physical
  lookup address to the negotiated geometry. Boot ROM data is arbitrary.
* [Responses](Responses.lean.in) translates the entire local-hit and AXI
  reply merger, including its 16-entry sector table. `response_step`
  proves that the functional interface used in `tagged_refill` and
  `collision` agrees with the typed hardware on all eight outputs, all
  scalar state and each arbitrary next-state table row.
* [BufferGraph](BufferGraph.lean.in) compares both emitted TLBuffer
  hierarchies against the abstract FIFO step on all five channels,
  including all ten memories. [Xbar](Xbar.lean.in) translates the
  complete tile crossbar. [Buffers](Buffers.lean.in) checks 238 pins
  at the surrounding BOOM tile, including the LSU, private DCache,
  clock, reset and interrupt routes. The importer requires all eleven
  immediate child instances to have the declared types.
* [Permission](Permission.lean.in) connects the emitted metadata array
  to typed slices of the three arbiters. `ram_ready` proves the write
  port's readiness depends only on the reset counter. `tag_readback`
  relates the clocked result to the selected row. Unobserved rows remain
  unconstrained. [HazardBits](HazardBits.lean.in) traces the MSHR
  transition, probe admission and pipeline gates. [Hazard](Hazard.lean.in)
  composes them across four concurrent lanes.
* The optional [AXI bridge](Bridge.lean.in) translates the live scheduler,
  burst counters, source tags and queue cursors at depths 2, 4, 8 and 16.
  [AtomicBridge](AtomicBridge.lean.in) checks first-beat commands and
  matched D responses against the [atomic contracts](Atomic.lean).
  [Read-only taps](BridgeObserve.sv) expose the scheduler cuts.
  For each distinct linked configuration Lean compares the complete
  transition, including reorder arrays, to a frozen [bridge](BridgeReference.sv).
  Separate FIFO head theorems check the physical read at each used width.
  A common bug in both versions could still satisfy transition equality.
* [MemoryRTL](MemoryRTL.lean.in) checks the full linked AXI queue at its
  configured depth. `AXI.Memory.memory_step` equates the 18 channel outputs
  and 24 state elements with the [model](Memory.lean.in) used by the safety
  and liveness proofs. Its row index is universally quantified. This covers
  the whole table, including the reversal of ascending RTL array indices.
* [Directory](Directory.lean.in) relates current targets and an arbitrary
  next row of the 64-entry tag and owner table to the grant history model.
  [Monitor](Monitor.lean.in) checks every request decision and the
  registered LR/SC reservation. [AtomicRTL](AtomicRTL.lean.in) imports
  the word and doubleword datapath. Request conflicts, admission, drain
  and [D-channel source capture](ReplyManager.lean.in) also use linked
  RTL modules.
* [Load](Load.lean.in), [LoadMiss](LoadMiss.lean.in) and
  [LoadLSU](LoadLSU.lean.in) use the private DCache, MSHR, reply RAM,
  LSU and age selector graphs. The writeback lemma first quantifies over
  any expanded store word. The selected store provides the instance used
  by the load proof. Lean checks the outer tile identities on the emitted
  [BOOM parent](../cold/chipyard/buffers_proof.py).
* [Replay](Replay.lean.in), [refill](Refill.lean.in), [data](Data.lean.in),
  [probe](Probe.lean.in) and [tag sampling](Tag.lean.in) use typed views
  of the BOOM hierarchy. The slice follows dependencies across instances
  to declared inputs or named cuts. A register's current value and next
  value are distinct. Replicated views sharing a Lean name must produce
  identical functions after positional renaming. The parent is immutable
  while each view is built. A selected cut is a proof input. Establishing
  its driver requires another view, a wiring check or a stated assumption.
* [A requests](ReplyA.lean.in) and [D/E transactions](ReplyBits.lean.in)
  share these imports. `ReplyPath.links` checks the parent A and D fields,
  E return path, four MSHR identifiers and each lane's grant pins.
  The arbitration and sink capture theorems check the corresponding
  transitions. The proof treats the unobserved inputs as arbitrary.

Python assembles declarations, black-box boundaries, the expected pin
contract and proof dependencies. CIRCT resolves the drivers in the
nonblocking wrapper. Lean checks the translated functions and pin maps.
The [extraction boundary](#assumptions-and-limits) includes Slang, CIRCT,
the translator and the accuracy of those contracts. Legacy blocking and
standalone integrations retain their original Python checks.

## Global ownership across concurrent Large BOOM v4 harts

[Global.coherence](Global.lean.in) proves **at most one effective owner**
of any physical cache line at any cycle. The manager grants exclusive
permission even for reads. The theorem quantifies over any two harts on
one manager trace. Each hart has its own four MSHRs, eight ways, probe
controller and buffered traffic. It requires the clock, transaction and
sample connections listed [below](#assumptions-and-limits). It does not
require fairness, a serial workload or a bound on stalls.

An ownership claim is any of the following.

* A matching, valid tag with the S1 probe interlock open for its set.
* A matching MSHR in phases 3 through 13, including refill, replay and a
  stalled metadata writer. A request still waiting for permission may
  compete without owning the line.
* A grant with at least one accepted manager D beat and a continuously
  occupied slot through the watched cycle. This includes partial grants
  and beats still in the buffers.

The proof works backwards from any such claim.

1. [Flights](Flights.lean.in) uses the reset sweep and metadata arbiter
   to find an actual installation for each live way, with no subsequent
   gap in validity. A busy MSHR got a completed grant or promoted a local
   tag hit. The latter case recurses on an earlier usable tag. Competing
   writers may update the set at any cycle.
2. [GrantOrder](GrantOrder.lean.in) identifies a transaction by its slot
   and admission cycle. A later successful acquisition of that line forces
   the first to retire with a final D transfer and an E acknowledgement.
   `crossing` shows that a D transfer to a different hart requires a
   response from the old owner in between. The proof tolerates intervening
   transactions, directory collisions and slot reuse.
3. [Transit](Transit.lean.in) traces each observed output through both
   TLBuffers. `Links.outstanding` uses E and the MSHR finish logic to
   exclude another acquisition while a received grant is still in use.
   `Links.sampled` places the matching probe lookup after admission and
   before the manager accepts the C reply.
4. [ProbeClock](ProbeClock.lean.in) and [Hazard](Hazard.lean.in) derive
   the same-set interlock from the MSHR, LSU and probe transitions. Given
   a successful probe sample and a later open S1, the controller must
   have completed the probe. No competing writer could have installed
   the line in that window. All matching ways are absent at completion.
   A local hit promotion cannot straddle the successful sample.
5. `Links.latest` finds a D grant to the claimant and proves every later
   D grant for the line through the watched cycle went to that same hart.
   Ordering the witnesses of two claimants gives `coherence`.

`exclusive_install` rules out simultaneous valid same-line installations
by distinct harts. `competing` excludes an installation or active MSHR on
a different hart while one holds a claim. If a stale tag remains there,
the S1 interlock suppresses the ordinary LSU load response, store
acknowledgement, S3 write and new primary request. `Links.recalled`
also covers the gap before a new grant. After the old hart answers the
other hart's probe it cannot reclaim the line while that transaction
stays live, even if D never arrives.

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

[Visibility.handoff](Visibility.lean.in) connects a **particular dirty
sector** across private caches. Starting with `Eviction.Sent` and a
matching C reception, it orders the old SRAM read, private C send, manager
C receipt, RAM store, read and D transfer. For a successful transfer with
no intervening same-sector store, a matching D reception and a selected
refill commit, the new private SRAM contains the original sector.
[Refill](Refill.lean.in) checks all four ordered GrantData beats through
the receive counter and line buffer, allowing gaps. It follows the
selected refill through arbitration against other lanes and the S3 store.
The statement is conditional on the matching transfers and commit. It
does not infer them from ownership or guarantee a refill will occur.

## How transaction identity and tag timing are checked

[Global.Links](Global.lean.in) contains a line alignment condition and three
clock and wire relations. Earlier versions required a matched reply and
successful tag sample at these boundaries. The new proofs reconstruct
them over arbitrary finite prefixes of a reset-started execution.

* **B and C.** [Snoop.step](Snoop.lean.in) clocks the prober, writeback
  unit and C arbiter together. One accepted B creates one pending answer.
  A dirty probe transfers that obligation to the writeback unit. Only its
  first C beat discharges it. A voluntary eviction cannot pay for a probe.
  [Collector.first](Collector.lean.in) checks the manager's collecting
  slot, owner and remaining beats so a continuation cannot be counted
  twice. [ProbeMatch.Path.sampled](Match.lean.in) follows the pending
  header and the reply through two FIFOs each way, including retries and
  stalls. It locates a successful lookup of that line with the requested
  cap, strictly between acquisition and accepted recall. This argument
  uses no per-probe identifier.
* **A, D and E.** [Manager.source](ReplyManager.lean.in) follows the
  actual source register from a fresh admission through slot selection.
  [Path.request](Reply.lean.in) identifies the earlier MSHR issue,
  its line and the period in which the lane stays allocated.
  [ReplyRoute](ReplyRoute.lean.in) proves FIFO order and nonduplication.
  The proof attaches the enqueue cycle to a packet to distinguish equal
  payloads, without changing the RTL. It reconciles per-source counts with
  the receiver counter. [Path.matching](Reply.lean.in) uses the captured
  sink, E arbitration and uniqueness of a final D to exclude stale
  acknowledgements after slot reuse. The manager burst condition and
  remaining port assumptions are listed below.
* **Synchronous tag RAM.** [Tag.Clock](Tag.lean.in) checks arbitration,
  enable, address, LSU kill, metadata writes and the two pipeline edges.
  Its `hit` theorem recovers the earlier usable tag behind a promotion.
  Its `sample` theorem follows a successful probe back to the RAM read
  and proves the absence of a conflicting update during the sample.
  [TagLoad](TagLoad.lean.in) connects the fast port to this RAM's ready
  and returned row. A normal response uses the matching valid ways.
  A replay uses the MSHR mask.

## What a BOOM load returns

Start with [LoadGrant.every](LoadGrant.lean.in) for the connected
projection or [CoreLoad.every](CoreLoad.lean.in) for the local pipeline.
Every asserted integer or floating-point LSU writeback in the projection
has one of three origins. The theorem observes integer data after the
register edge and floating-point data on the combinational path. It
does not require a hit, predict a winning port or bound the execution
length. A fired writeback can still be speculative.

| Origin | What Lean establishes |
| --- | --- |
| Fast DCache, including replay | The accepted request carries the returned load queue index. For aligned reads the value equals the byte, halfword, word or doubleword selected and extended from the actual way mux and bypass path. The mux equation covers arbitrary masks. A one-hot selection permits a single latest-writer statement. |
| Long-latency DCache | The fast port was idle and the slow port ready. The queue entry traces back through stalls and branch kills to one of four MSHR drains or MMIO. The data and load queue index travel together. A device read traces back through request acceptance, source 5 Get and D capture. The device determines the returned data. |
| Store forwarding | The chosen slot is eligible and at least as young as every matching slot under the 24-entry age masks, even if a younger match lacks data. The aligned result decodes the chosen store's replicated data. |

[LoadGrant.drain](LoadGrant.lean.in) shows that a draining lane completed
a matched acquisition and retained its line. `last` tracks each of the
four line-buffer sectors from an arbitrary reset image. Each covered
sector has a real most recent D write. `origin` identifies the corresponding
manager result mux, source, sink and both FIFO transfers, without
supplying the line-buffer contents as a completed burst.

[Latest.Newest](Latest.lean.in) separates the history into a prefix,
a write and a suffix with no later matching write. If no write occurred,
it names the initial value. `Latest.load` covers arbitrary physical SRAM
writes, S3 priority over refill, the chosen 64-bit half and the three
time-ordered store bypasses. `after_fill` strengthens the conclusion to
the latest **same-address** store during a residency interval. Its
`resident` predicate requires that the addressed store and the selected
physical cell coincide, and that no refill replaces the watched cell.
`remote_load` composes this result with [Visibility.handoff](Visibility.lean.in)
for a successful dirty transfer, ordered refill and subsequent hit.

These are local last-writer and transaction results. A single retirement
trace relating every queue entry, replacement, partial store and remote
handoff to the architectural memory order remains open.

## Generate and replay

With native tools and public archives provisioned, run from the repo root.
The target compiles the generator, emits BOOM-64 and tests the private cache.

```sh
make verify-private-cache
cat build/products/boom64/fabric.json
cat build/products/boom64/Global.lean
cat build/products/boom64/LoadGrant.lean
```

For the optional AXI bridge, first configure the
[external CVA6 inputs](../LICENSING.md). Then `make protocol-products`
uses one archive for five products, including the two-hart CVA6 example.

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
modules = """Platform Slot Directory Monitor Atomic Memory MemoryRTL Fabric Transaction
             Composition Transfer Ingress Ports Selection Routing Progress AXILive
             Network GrantOrder Live Cache CacheLink Wiring CacheLive Isolation Coherence""".split()
tiles = json.loads(Path("fabric.json").read_text())["tiles"]
if "rocket" in tiles:
    modules.append("RocketALU")
if "boom" in tiles:
    modules.extend("""RVFI BoomALU Buffers BufferGraph Xbar Permission Data Replay ProbeBase ProbeUnit
                      Probe Writeback Private Eviction Grants HazardBits Hazard
                      Flights Transit Refill ProbeClock Visibility TagBits Tag Load
                      TagLoad LoadMiss LoadLSU Snoop Collector Match ReplyBits
                      ReplyRoute ReplyOrder ReplyA ReplyManager Reply Global
                      Latest CoreLoad LoadGrant""".split())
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
    if "Global" in modules:
        audit = Path(work) / "Audit.lean"
        names = ["AXI.Memory.memory_step", "Directory.directory_step",
                 "FabricRTL.reservation_outputs", "FabricRTL.decision_fields",
                 "AXI.Responses.response_step", "Cache.read_index", "Ingress.pins", "FabricRTL.Router.source_pin",
                 "Buffers.packed_edge", "Buffers.buffer3_step", "Buffers.buffer4_step",
                 "Grants.broadcast", "Permission.tag_readback", "Global.coherence", "Global.exclusive_install", "Global.competing",
                 "Global.Links.latest", "Global.Links.recalled", "FabricRTL.GrantOrder.crossing",
                 "Hazard.revoke", "Visibility.handoff", "Refill.committed",
                 "ProbeMatch.Path.sampled", "ReplyPath.links", "ReplyPath.Manager.source",
                 "ReplyPath.Path.request", "ReplyPath.Path.matching", "Tag.Clock.sample",
                 "Tag.Clock.hit", "TagLoad.history", "LoadMiss.DeviceTrace.uncached",
                 "LoadLSU.clocked", "LoadLSU.to_core", "Latest.load", "Latest.remote_load",
                 "CoreLoad.every", "LoadGrant.drain", "LoadGrant.every"]
        audit.write_text("import LoadGrant\nimport BoomALU\nimport BufferGraph\nimport MemoryRTL\n"
                         "#print axioms BoomALU.scalar\n#print axioms RVFI.load_result\n" +
                         "".join(f"#print axioms NativeSystem.{n}\n" for n in names))
        subprocess.run(["lean", audit], env=dict(os.environ, LEAN_PATH=work), check=True)
PYTHON
```

On BOOM-64 these 40 declarations report only `propext`,
`Classical.choice`, `Quot.sound` and `Lean.ofReduceBool`. The last one
reflects the native certificate checks used by `bv_decide`. The audit
reports axioms. The theorem parameters, including the explicit `Links`
obligations, are visible in the generated sources.

See [generator usage](../cold/chipyard/GENERATORS.md) and the
[CPU contract](../cold/chipyard/CPU_ADAPTERS.md) for other configurations.

## Where the claims come from

| Modules | Checked behavior |
| --- | --- |
| [BoomALU and RocketALU](IntegerALU.lean.in), [RVFI](RVFI.lean) | Scalar integer ALU functions, retirement order and load extension. The [Sail regression](Sail.md) supplies concrete retirement observations. |
| [Platform](../cold/chipyard/native_system.py) | Checks negotiated hart IDs, address and source ranges, cache geometry, transaction capacity, tag widths and snoop routes against the linked system. |
| [Wiring](Wiring.lean.in) | Constructs the reset and subsequent cache, response and AXI transitions from the named connections. `connected` proves `Cache.Link` by reduction. `tile_routes` checks the instantiated tiles and adapters against the negotiated slots. `manager_routes` checks the typed parent graph. |
| [Buffers](Buffers.lean.in), [BufferGraph](BufferGraph.lean.in), [Xbar](Xbar.lean.in) | Payload packing and FIFO conservation for the emitted TLBuffers, order across two buffers with a transparent intermediate map, source selection, A arbitration and burst lock, B/C/D/E routing. |
| [Permission](Permission.lean.in), [Private](Private.lean.in) | Four MSHR writers, 64-set reset sweep, eight-way masked tag updates, probe capture and invalidation, ordinary lookup and access gating. |
| [ProbeBase, ProbeUnit, Probe, Writeback](Probe.lean.in) | The resolved combinational connections, state machines, C arbitration, dirty response count and provenance of each buffered sector. |
| [Data](Data.lean.in), [Eviction](Eviction.lean.in) | Eight 256-row banks of 128 bits, aligned store merge, forwarding, refill priority and writeback data from SRAM through C handshakes to invalidation. |
| [Replay](Replay.lean.in), [Grants](Grants.lean.in) | Reset induction over queue occupancy and MSHR permission changes, manager B and D constants, and authority to replay a store. |
| [GrantOrder](GrantOrder.lean.in), [Transit](Transit.lean.in) | Grant serialization and recall across changing owners, B/D/E handshakes and transfer origins across two FIFO stages. |
| [Flights](Flights.lean.in), [HazardBits and Hazard](Hazard.lean.in), [ProbeClock](ProbeClock.lean.in) | Origins of installations, refill and hit-promotion phases, blocked writers, successful probe windows and LSU suppression. |
| [Snoop](Snoop.lean.in), [Collector](Collector.lean.in), [Match](Match.lean.in) | B/C obligation, burst counting, slot selection and successful probe lookup before recall. |
| [ReplyA](ReplyA.lean.in), [ReplyManager](ReplyManager.lean.in), [ReplyBits](ReplyBits.lean.in), [ReplyRoute](ReplyRoute.lean.in), [ReplyOrder](ReplyOrder.lean.in), [Reply](Reply.lean.in) | A issue and slot capture, D ordering, MSHR retention and unique E acknowledgement. |
| [TagBits and Tag](Tag.lean.in), [TagLoad](TagLoad.lean.in) | Synchronous RAM sampling, tag history, S1/S2 timing and ordinary versus replay way selection. |
| [Load](Load.lean.in), [LoadMiss](LoadMiss.lean.in), [LoadLSU](LoadLSU.lean.in) | Hit data, MSHR and MMIO response queue, store forwarding and both result ports. |
| [Latest](Latest.lean.in), [CoreLoad](CoreLoad.lean.in), [LoadGrant](LoadGrant.lean.in) | Last-writer witnesses, dirty handoff to fast load, and writeback through the refill RAM and manager D path. |
| [Global](Global.lean.in) | Single effective owner over arbitrary concurrent histories satisfying the transaction links. Includes in-flight grants, the post-recall interval and competing installations. |
| [Refill](Refill.lean.in), [Visibility](Visibility.lean.in) | Ordered D burst assembly and dirty-sector equality from an old SRAM read to a matching new SRAM write. |
| [Ingress](Ingress.lean.in), [Routing](Routing.lean.in) | The A/C turn bit and per-channel priority masks select one eligible client. `served` proves a continuously eligible bit wins even under contention. `entry` and `shared` derive slot admission and pairwise constraints from the winner, free and collecting masks and conflict reductions. |
| [Ports](Ports.lean.in), [Selection](Selection.lean.in) | Rotating B, invalidation, D and memory selectors hold stalled grants. `issue_phase` and `d_phase` establish selected slot eligibility across stalls, including D from COMPLETE through DELIVER. `progress` accounts for multibeat delivery and the memory bypass. |
| [Slot](Slot.lean.in), [Fabric](Fabric.lean.in), [Directory](Directory.lean.in) | Slot transitions, snoop clearing and line exclusion. Two live A transactions cannot own one line. A same-line C writeback can overlap A only during collection or snoop. Directory lookup retains the prior grant target across arbitrary collisions until another grant for that line. |
| [Progress](Progress.lean.in), [Network](Network.lean.in), [Live](Live.lean.in) | Phase and beat progress, `scheduled` and `exclusion` over connected slot projections, and conditional retirement. The manager derives memory readiness from the AXI path. |
| [Memory](AXI.lean.in), [MemoryRTL](MemoryRTL.lean.in), [AXILive](AXILive.lean.in) | ID ownership, payload stability, AR/AW/W ring order, byte strobes and read assembly. A completed ID retires through the held rotating arbiter despite local-hit collisions. Under AXI fairness, `returns` proves eventual tagged response for each accepted command. |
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
   `NativeSystem.sv`, `NativeDevices.sv`, `fabric.json` and linked tile sources
   join the proof graph after lowering. Before publication
   the driver checks the linked inputs against the snapshots and requires
   each relevant RTL file exactly once. Lean uses a fresh module directory
   on every build. The product contains source certificates and hashes.
2. [Manager extraction](../cold/chipyard/fabric_proof.py) specializes
   the [typed module contracts](modules.json) at the configured port and
   queue widths. The [native translator](../cold/direct/circt-lean.cpp)
   walks HW, Comb and Seq operations in memory. The
   [bridge](../cold/chipyard/bridge_proof.py) and
   [atomic adapter](../cold/chipyard/atomic_proof.py) bind the emitted
   RTL to the corresponding Lean templates. The bridge proof repeats
   its source and queue theorems at each supported depth.
3. [Typed memory translation](../cold/direct/observe.h) checks the emitted
   SRAM wrapper, asynchronous lookup and clocked writers. It projects one
   arbitrary column of the packed valid bits, retains the write index and
   data, and shares old state when lookup and watched rows alias. ROM and
   device data remain inputs. The [AXI helper](../cold/chipyard/axi_proof.py)
   supplies geometry and assembles templates. CIRCT translates the complete
   memory and response merger modules. Indexed arrays become functions
   from bit-vector indices to rows. Partial indices, unsupported element
   types and unmodeled changes of representation fail translation.
4. [Wrapper extraction](../cold/chipyard/wiring_proof.py) imports the
   emitted `NativeSystem` and linked module declarations. Slang resolves
   named and wildcard connections. Five typed views follow command,
   platform, feedback, AXI master and reply pins. [Wiring](Wiring.lean.in)
   evaluates them in dependency order. Lean checks the manager's ready
   and return paths and the fault output. With an optional peripheral,
   [device_route](DeviceWiring.lean.in) checks address selection, both
   request enables and the reply data and error mux. The memory, device
   and manager outputs are inputs at this boundary.

   The [pin map](../cold/direct/links.h) follows each negotiated packed
   lane to a source interval or constant. The contract includes all 42
   TileLink-C fields per coherent client, zero extension of narrow IDs,
   inactive channel tie-offs, bridge parameters, clocks, hart and reset
   inputs, interrupts, the 23 variable AXI pins and fixed burst fields.
   A verification-only parameter observer reads instantiated values
   including defaults. The linked Moore interface check supplies the ABI
   for adapter stubs. A `System` pairs the resulting execution
   with a manager circuit indexed by its AXI trace. `read_from_A`,
   `write_from_C` and `dirty_handoff` derive the command, result and
   cache links internally.
5. The private checks specialize one shared BOOM v4 tile for all harts.
   [Data](DataObserve.sv), [replay](ReplayObserve.sv) and
   [tag](TagObserve.sv) harnesses provide observation points for typed
   translation. [Probe](../cold/chipyard/probe_proof.py) assembles
   related modules. The [tile binding](../cold/chipyard/buffers_proof.py)
   keeps the full parent and emitted child declarations. Ten typed views
   plus a pin table supply [Buffers](Buffers.lean.in). The metadata
   and interlock views share lowered DCache and MSHR modules.
6. The [manager comparison](../cold/direct/topology.h) elaborates the
   linked parent alongside [FabricReference](FabricReference.sv) with
   the negotiated parameters. Their typed Moore graphs must match,
   including process regions, dynamic indexes, wiring and control flow.
   The reference records the reviewed parent at revision `026eebb`.
   Keep it independent of the build and review any update separately.
   Both parents instantiate the live child modules. This regression
   theorem cannot establish the child contracts, the accuracy of the
   reference, or all the equations in `Network.Circuit`.
7. Lean uses bit-vector certificates, induction and descending ranks.
   The trusted base includes the extractors, CIRCT, boundary and pin
   contracts and the native certificate checker.

## Assumptions and limits

* **Manager.** The [Circuit](Network.lean.in) relation still specifies
  register clocks, input selection and reductions, including `Routed`,
  `PortNets`, `BusNets`, directory connections and pending-mask reductions.
  From these equations Lean derives the per-client `Ports.Wiring`, owner
  handoff, tag and address routing and pairwise exclusion. `Coupled` now
  requires only aligned request traffic. Equivalence of every SystemVerilog
  driver to this relation remains open.
* **Private ownership.** [Cache](ProbeClock.lean.in) relates the private
  clock and signal projections after reset and the tag sweep.
  The proof assumes a common execution satisfying the stated pin,
  clock and reset relations. These include two initially idle pipeline
  cycles, agreement of the MSHR views, correct D crossbar forwarding and
  the A/C pin connections. Low-source fresh A requests are legal,
  noncorrupt cacheable AcquireBlocks, and low-source fresh C admissions
  are ProbeAckData. The fourth manager D transfer to a lane must mark a
  burst end. The selected manager slot supplies the packet's observed
  base and end flag. FIFO conservation, request retention, sink reuse
  and lookup timing are proved within these relations. A single
  machine-checked interpretation of all SystemVerilog drivers remains open.
* **Private data.** The standalone dirty-probe lemma uses a one-hot dirty
  hit, a completed metadata handshake and a window without a matching
  installation. The global ownership proof derives this exclusion for
  the linked probe window. Sector visibility needs successful transfers,
  a reader held in SNOOP through dirty acceptance, the memory contract
  and the matching receive and commit events. The inner D path drops
  denied and corrupt indications.
* **Load scope.** The value claims use aligned read commands and, for
  same-address hits, one selected way and the residency relation above.
  The D sector write and completed acquisition are proved for the same
  lane. Relating each RPQ entry to that acquired line and each manager
  beat number to the requested offset still requires a common history.
  Store data, address matches, age, coverage, valid and kill inputs
  must represent the same instructions across the forwarding pipeline.
  The tag path computes the two registered stages and checks the four
  MSHR destinations. Its 76 comparator and speculation inputs remain
  arbitrary, and the tile proof checks the selected LSU and DCache pins.
  The proof does not derive the creation and lifetime of all these
  inputs, architectural retirement, or compliance with RVWMO.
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

Run `make -j4 verify-private-cache` for BOOM-64 and mutations of the linked
wrapper, D grant, FIFO, crossbar, MSHR, data RAM, permission, probe interlock
and refill logic. Every suite uses its own temporary directory. The
shared product is built once. Omit `-j4` to run suites sequentially.
The [two-hart RTL test](../tests/boom_competing.sv) in
`make check-chipyard-native-systems` alternates writers for eight turns.
It checks the sender and all 60 dirty beats for two lines that alias in
the directory and L1 set, observes concurrent acquisitions by different
harts and checks that hart 0 reads back eight. Run just the fabric
and BOOM simulations with `python3 tests/chipyard_coherence.py --boom`.

The passing stress program unrolls its four turns per hart and keeps
the polling branches and RTL assertions enabled. During development,
a version with an outer loop tripped BOOM's fetch prediction check
`f3_bpd_resp.pc === f3_fetch_bundle.pc` at `frontend.scala:727` under
Icarus. The cause remains unresolved. To reproduce that run with the same
memory stalls, replace the program rows at 0x80000000 through 0x80000040
with these five 128-bit hexadecimal words and return zero for the later
instruction rows.

```text
00001337_ffc28293_00002297_f1402573
fea59ee3_0002a583_00800793_00628333
00b32023_00b2a023_00158593_02f5d063
0000006f_fea7d0e3_00250513_0330000f
00000013_ff5ff06f_00b6a023_020006b7
```

The [wiring regression](../tests/wiring_proof.py) requires Lean to reject
well-typed changes including a swapped memory response, shifted payload,
wrong source partition and changed grant permission. It separately checks
rejection of unsupported RTL by the extractor.

The [cache regression](../tests/cache_proof.py) also shifts the RAM
address and bitmap lookup together. The two indices agree with each other
but violate the reference index, so Lean must reject `read_index`.
The [AXI regression](../tests/axi_proof_rtl.py) changes the refill tag
and error gate on the RTL side of `response_step`.

The [probe](../tests/probe_proof.py) regression corrupts the captured B
address and shortens the C burst counter. [Tag mutations](../tests/tag_proof.py)
exercise RAM sampling and the LSU kill input.
[Manager](../tests/reply_manager_proof.py) and [tile](../tests/reply_proof.py)
tests corrupt A, D and E transaction selection, source and sink logic.
[Load mutations](../tests/load_proof.py) cover fast and slow responses,
queue selection, MMIO and the LSU. The build also rejects a missing
load obligation before publishing any proof.

Run `make verify-fabric-proofs` for translation, mutation, scheduling and
digest checks. [Ingress mutations](../tests/scheduler_proof.py) include
forcing either A/C turn permanently, which breaks progress even with
one-hot winners. `make verify-protocol-adapters` also builds products and
runs RTL protocol regressions. `make boot-protocol-adapters` runs dirty
handoffs and contended SMP tests.
