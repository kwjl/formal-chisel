# From BOOM reservations to a memory order

Run `make verify-sail`. The [entry point](ReservationRun.lean) is
`SailBridge.ReservationNet.order`. It constructs one event list per
clock prefix and proves that every list passes [the atomic order
checker](AtomOrder.md). This is a sufficient order for the supported
aligned scalar, AMO and LR/SC profile. It is conditional on the two
interfaces below. The four finite simulation witnesses have separate
proofs and do not instantiate those interfaces.

The [parallel extension](Parallel.md) supports simultaneous BOOM and
Rocket events on distinct lines. It tracks each hart's latest LR and
allows the offset to change between pairs. [Probe service](ProbeFair.md)
derives recurring BOOM prober availability from the translated state
machines under explicit resource service.

## What is derived

1. [Private stage two](AtomStage.md) determines acceptance, address,
   command, size and response from the mixed product's DCache cuts.
   For every aligned non-SC input, `extract` proves that the RTL's full
   response is the selected byte, halfword, word or doubleword with
   the requested extension. It starts at the low 64 bits of the padded
   data wire. The SC result follows from the physical counter and line
   comparison instead. `replies` proves that every non-store ticket in
   this profile actually asserts reply-valid. `shape` derives the legal
   event test from the command table, width and sign pins.
2. [Grant history](ReservationNet.lean) connects a successful comparator
   in a quiet cache to a delivered D grant. If two different clients
   received the same line, the later delivery required a probe of the
   earlier recipient. Its sample contradicts continuing authorization
   of the earlier grant. This proves uniqueness on the shared network
   even when the two observations use different cache projections.
3. [Reservation clocks](ReservationClocks.lean) start with the counters
   invalid. On a new LR the prober stays idle because B is absent.
   While the count is live, translated controller logic suppresses new
   requests to the prober even if B arrives. The idle state persists,
   so a later grant cannot have obtained the required sample. Induction
   retains the original authorization without assuming the line stays
   resident. A writer must also have a delivered grant. Uniqueness now
   excludes a competing writer to a reserved byte. This discharges
   `Link.shared` and `Link.exclusive` in [the scheduler](AtomSchedule.lean).
4. A usable byte at any clock must come from initialization, an
   immediately preceding publication covering that byte, or a usable
   copy one clock earlier. `lineage` inducts through these transfers
   across arbitrary locations. It proves the byte equals the fold of
   all preceding writes. `response` combines it with the S2 data proof.
   No completed order, per-read memory equality, successful SC bit or
   ownership oracle is supplied to `path`.
5. `program` proves increasing same-hart ranks. `bytes` identifies the
   last eligible writer or initial byte. `amo`, `lr` and `sc` apply
   the [generated Sail operations](SailAtom.md) at the corresponding
   memory cuts, under the respective Sail port conditions. A successful
   SC has a matching earlier LR without an intervening invalidator.
   `predecessors` proves that an event observed at clock `n` has at most
   `n` predecessors and that this exact prefix persists in every later
   cut. This finite-predecessor property holds even when subsequent
   clocks all stall. It gives no bound on retirement or LR/SC retries.

## What must still be shown for the hardware

* **Bus** requires a single serialized S2 observation per issuing clock,
  exact selection of accepted requests, ordinary commands and hit/reply
  routing. Tickets provide rank, time and source operand. Each hart uses
  a fixed address and width for LR and SC on each line. Loads, stores
  and AMOs can use other offsets. Every LR and writer needs a tag match,
  idle probe unit and the [linked cache and network](../../formal/Global.lean.in)
  for each byte, with the same physical reservation count. B must be
  absent on the LR edge. The network is the mixed product's three-client
  interface. Its manager sees 32-bit physical line addresses. This
  argument uses BOOM cache links and does not prove Rocket ownership.
* **Service** requires per-hart rank discipline and alignment. Atomic
  pins must select 32 or 64 bits. A 32-bit LR or AMO must request
  signed extension. A physical implementation must supply the usable locations
  and prove the initialization, one-clock copy or publication rule, and
  the data input selection for each read. A stale physical copy may
  remain stored but cannot be a usable source. Publication uses the
  specified AMO result. Connecting every actual store buffer, bypass,
  cache, AMO write path and external writer to these rules remains open.

In particular, no theorem here establishes a bijection to retired
instructions on an unrestricted speculative execution, resolves
simultaneous commits, or includes all memory types and translations.
The [AXI progress argument](ExternalProgress.md) addresses external
service separately.

## When can the manager send another probe?

[ReservationProgress](ReservationProgress.lean) considers a BOOM
recipient on the mixed network. At a clock `n` with the prober idle
and count `c`, its downstream B gate will open by `n + c`. If the
reservation remains valid, the translated counter strictly decreases
and the prober stays idle. An invalid count opens the gate even if
a fresh LR is issued at that edge. This argument needs no gap between
LR instructions.

For a two-entry FIFO, a ready consumer leaves space at the next edge
regardless of producer validity or initial contents. Applying this
twice to the B path gives manager readiness two clocks after the
downstream pulse. `Flow` requires both ready-pin connections and that
the prober returns to idle arbitrarily late. Under those conditions
`retirement` supplies the watched client's B obligation to the
[manager progress proof](ExternalProgress.md). The other clients,
cache replies and external RAM still have service obligations.
Retirement here means a free transaction slot.
