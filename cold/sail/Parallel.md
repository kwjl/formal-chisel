# A memory order for simultaneous BOOM and Rocket cache requests

Run `make verify-sail`. The entry point is
[`SailBridge.Parallel.checked`](ParallelPublish.lean). It constructs a
single order for every finite prefix of a stream satisfying the local
contracts below. It covers ordinary aligned scalar loads and stores,
the nine AMOs at both widths, LR and both outcomes of SC. Multiple
clients can act on the same clock. The theorem uses the translated
mixed system's three-client manager. The hart count is a parameter,
but each active hart needs a matching client index in that manager.
This proof does not establish coherence for the 64-hart benchmark.

## Which events enter the order

[Chip](ParallelStage.lean) starts with invalid reservation counters and
advances them using the translated S2 and counter functions, including on
clocks without accepted commands. For each clock it filters every
configured hart by the hardware acceptance bit and reads its event.
It observes one S2 port per hart, port zero on BOOM. The BOOM profile
requires hits and responding requests. Both profiles constrain the
command, size, sign where applicable and alignment. The proof derives
the reply data and SC result from the corresponding response cones.

The order is clock first, then hart number. The per-hart rank is the
clock of acceptance. No event list, conflict matrix, memory order,
winning port or predicted SC result is supplied by the caller.
[ParallelOrder](ParallelOrder.lean) proves the following results.

* `order` proves the [atomic order checker](AtomOrder.md) accepts every
  prefix. `program` gives strict rank order within each hart.
* `bytes` identifies a legal source for each sampled byte. `pairing`
  derives a matching LR with the required exclusion for successful SC.
* `stable` proves that adding clocks never changes a previous choice.
  `predecessors` puts a fixed finite prefix before each accepted event
  at clock `n`, with length strictly below `(n + 1) * harts`. This is a
  property of the order. It gives no guarantee that a pending instruction
  reaches S2.

## How competing writes are excluded

[Ports](ParallelGrant.lean) requires copy provenance for each byte of
each active request. BOOM uses the [watched cache](ReservationNet.md),
tag hit and quiet prober. Rocket requires a matching delivered grant,
no B acceptance between delivery and use, and a route linking a charged
recall to a B handshake after issue and before the charge. A new LR
also needs a clear B interface on BOOM or no B acceptance on Rocket.
The Rocket rule conservatively excludes intervening probes even for
unrelated lines. These are substantive assumptions on the cache and
connections.

The manager's grant and recall theorem then forces a unique client
for each compared byte through its cache-line grant. The explicit
exclusion proof covers different harts touching the same byte in the
same row, including simultaneous reads. Different lines can proceed
together. [ParallelMemory](ParallelMemory.lean) proves at most one
writer per byte and that every permutation of a row yields the same
memory image.

[ParallelReserve](ParallelReserve.lean) tracks the most recent accepted
LR per hart through arbitrary gaps and parallel commands. A live counter
preserves the copy and excludes a competing writer. The address can
change between LR/SC pairs. `Exact` requires a live SC line match to
use the same bytes as that last LR. The hardware compares line tags.
[ParallelExample](ParallelExample.lean) evaluates two synthetic S2
streams. Simultaneous LR.Ds at 0 and 64 followed by simultaneous SC.Ds
write 17 and 42. Moving both SCs by eight bytes leaves both controller
success bits set while the exact-byte checker rejects the order. This
tests the profile boundary. The example evaluates the checker directly.
It leaves `Ports`, `Physical` and reachability from a program open.

## Where data and Sail enter

[Physical](ParallelPublish.lean) models usable bytes at possibly
different locations on consecutive clocks. Initial usable bytes agree
with RAM. Every subsequent usable byte must either come from a prior
usable copy untouched on that clock or from the masked ALU lane of a
covering writer with a correctly positioned operand. Each reader must
sample a usable copy. `physical` proves the lane value equals the event's
published byte using the translated ALUs, including subword stores and
successful SC. `lineage` inducts over this transfer relation to derive
the latest value. A location can be unusable. The transfer obligation
does not force each write to reach physical memory.
The [physical update proofs](AtomicWrite.md) separately
describe the BOOM SRAM and Rocket pending write paths under their
selection and pipeline conditions.

[ParallelSail](ParallelSail.lean) uses this order at an arbitrary event
cut. Under the corresponding Sail port conditions it proves agreement
with generated `execute_AMO` and `execute_LOADRES`. SC uses the
[history-aware Sail dispatcher](SailAtom.md) with the actual controller
lookup. The AMO result includes the masked write value.

## Negative checks

The offset example above is in the regression. In a separate mutation
test, removing the address shift from Rocket's byte mask in `outgoing`
made `narrow` fail. Lean found an SC.W with the address ending in
binary `100`, selecting the upper word. A second mutation changed
the required number of dirty tail beats in [`complete`](ProbeFairTail.lean)
from three to two. The count derived from the accepted header rejected
that conclusion.

## Remaining obligations

This is a restricted clock-ordered witness. General RVWMO needs a
correspondence between these events and architectural memory operations,
including squashes, replay, speculation, forwarding, store buffering,
other BOOM ports, cache misses and every external writer. The proof
does not derive the pin, operand, copy, usable-byte or exact-offset
contracts from an unrestricted chip reset trace. It also does not
establish architectural preserved program order from retirement or cover
every instruction, trap and privilege transition. The separate
[probe](ProbeFair.md), [Rocket](RocketFair.md) and [external](ExternalProgress.md)
progress results have their own service and connectivity assumptions.
