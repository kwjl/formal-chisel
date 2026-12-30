# Rocket instruction delivery from S2 to Sail

[The theorem `SailBridge.Advance.refines`](AdvanceSail.lean) proves
agreement on all 32 integer registers for each finite prefix of the
supported Rocket stream,
using the generated Sail actions. The physical observation is at clock
`n+3` and the reference runs the retirement count from the existing
[Connected](Connected.md) proof.

The earlier proof asked the caller for the next address when MEM and EX
are empty, the code at accepted decode and the MEM address range.
`Advance.close` derives all three. The code premise moves upstream to
valid ICache responses at enabled S2. The order of those addresses is
derived for surviving instructions. The environment can supply misses,
speculative predictions and stalls without giving a retirement schedule.

## Translation and checks

[The binding](../../tests/sail_advance.py) passes register, port and
internal signal names to the shared CIRCT translator. The resulting
`AdvanceViews` definitions come from the mixed product's `RocketTile.sv`.
[The probe](AdvanceProbe.sv) exposes control cuts. A passive clock
observer keeps the IBuf clock typed during lowering of its assertion
process. It drives no signal in the tile.

* [Advance](Advance.lean) proves that any packet predicate preserved
  on enqueue survives storage in every live slot of the five-entry
  queue. It handles fall-through, shift, hold and simultaneous flush.
  The instruction buffer passes full aligned words through its expander
  and stores no partial instruction on that stream. `fault` shows that
  flipping bit 2 on the response PC connection in a second translation
  delivers a different address.
* [AdvanceTrace](AdvanceTrace.lean) tracks the pending address in the
  queue head, S1, S2 or the retry state. Reset discards arbitrary queue
  and partial instruction contents. A redirect supersedes pending work.
  A missing response conserves the address, and backpressure retains
  the offered packet. `consistent` checks the queue outputs and the
  actual tile link in both directions, including ready. `Example.exercise`
  checks a concrete frontend trace with two misses, a stalled response,
  a redirect and recovery at PC `0x80000008` by kernel reduction. The
  trace drives the redirect input directly.
* [AdvanceSail](AdvanceSail.lean) couples those clocks to the pipeline
  request and stall. The MEM comparator forces a redirect if a live
  instruction would otherwise leave a gap without a successor.
  `outstanding` proves the location invariant by induction, and
  `delivery` checks the first presented PC even if decode stalls.
  `window` derives the replay bit and decoded word. `room` transfers
  the supported address range from code memory through EX to MEM.

## Scope

`Boundary` lists the remaining assumptions. The design starts with
a normal empty pipeline, and its base matches the reset vector.
`sockets` equates the separately projected ID inputs and MEM response
valid with their frontend outputs. These are composition assumptions.
Ordinary side controls and isolated RF writes are required. At enabled
S2 the metadata excludes kill and replay paths and predictions that
split the instruction. Each valid response there, even speculative,
must be a legal aligned 32-bit word in the immutable image and avoid
the signed 40-bit sequential-PC discontinuity. The proof leaves ICache
data, address translation, prediction generation and those side
conditions open. Compressed operations, traps, memory effects and
eventual delivery remain outside the result. This is a safety theorem
about the connected projections of Rocket.

The trusted inputs include the CIRCT translation and choice of cuts.
The bit-vector proofs use Lean 4.29's `bv_decide` with native checking.
`#print axioms SailBridge.Advance.refines` also reports external symbols
from the generated Sail model. The concrete `exercise` and `fault`
checks depend only on `propext` and `Quot.sound`.
