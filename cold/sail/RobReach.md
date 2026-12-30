# Which BOOM dispatch owns a retirement?

Run `make verify-sail`. The [CIRCT bindings](../../tests/sail_rob_reach.py)
read `BoomTile.sv` from the mixed product and write
`build/rvfi/RobReachViews.lean`. The [probe](RobReachProbe.sv) exposes
internal wires in the emitted Rob module and connects the two clock
ports of its compact SRAM to the same clock, as in the ROB instance.
The generated functions cover all three lanes, 32 rows per lane and
the full 32 × 90 bit compact memory. The check also translates a copy
of BoomCore with the middle dispatch index wired to the third lane.
`crossedIndex` distinguishes it for every tail position.

## Reset and one clock

[RobReach](RobReach.lean) proves that the physical dispatch index
concatenates the five tail bits with the fixed bank number. The tail's
low pointer bits do not select the bank. The branch mask drops a slot
when its row is later than the branch row in circular order from the
head, or it occupies a later bank in the same row.

For every bank and row, validity at the next edge requires a prior
valid bit or a matching enqueue. Reset, rollback, a commit at the head
or a matching branch cancellation each clear the bit, even on an
enqueue. Physical commit controls the clear, including predicated
instructions without an architectural effect. `pointerStep` checks
the head, tail, partial-row and compact RAM controls, including
rollover, redirect and rollback. The architectural valid signals
come from [RetireHW](RetireHW.lean).

## Matching the compact data

[RobReachMemory](RobReachMemory.lean) uses the translated synchronous
address and enable flops and indexed array transition of the SRAM.
The CIRCT array index for physical row r is 31 − r. For each of its
three 30-bit slices, `stored` proves the update at the selected address
and the frame for every other row and lane. `capture` checks a common
transition for all three instances of the two stages of bypass registers.
The first eligible bypass overrides the second and both precede the
RAM read. Even with back-to-back writes, `latestWrite` proves that
the selected result agrees with the stored slice.

## From reset to Sail

[RobReachTrace](RobReachTrace.lean) composes the transitions with the
[busy-bit machine](WindowRTL.md). A snapshot contains head, tail,
partial-row bit, ROB mode, exception delay and block registers, all
96 valid and 96 busy flops, SRAM and bypass state. `resetState` starts
with arbitrary contents, including the array and bypasses. One reset
edge clears the validity banks and pointers. Uninitialized metadata
cannot be used for a live read at that point. No assumption that the
busy banks start empty is required.

For every finite sequence of subsequent inputs, every bank and every
architectural retirement, `published` proves the following.

* The input sequence splits into a prefix, the actual allocating clock
  and a suffix. The allocating tail and bank yield the retiring index.
  The slot survives that clock and the suffix without cancellation,
  rollback, prior retirement or a new allocation to the same slot.
* The compact payload, logical and physical destinations and destination
  type at the head agree with that allocation.
* For an ordinary instruction a writeback or LSU clear addressed the
  index at some point from the enqueue clock through the suffix. All
  seven writeback ports and all three LSU clears are considered.

`retired` applies this result to [WindowRTLPath](WindowRTLPath.lean).
It replaces the compact data hypothesis at commit with a binding of the
scheduled job to its dispatch fields. The conclusion includes a Sail
run, successive retirement ranks, the architectural PC and all 32
mapped integer reads.

## Boundary

The reset result covers the ROB projection. The input stream supplies
dispatch, branch update, exception and predication banks, exception
request, CSR stall, partial dispatch and the response and clear ports.
Their producers can have additional constraints in the full core.
In particular the busy equation permits a same-index response on
enqueue. The existence of a matching index alone cannot exclude a late
response belonging to a previous owner. The Sail specialization still
requires a tracked integer schedule, dispatch association, fetch and
legality, the initial register relation and the matching busy vector.
It does not derive that schedule from the surrounding pipeline or prove
that outstanding memory operations supplied current data.
