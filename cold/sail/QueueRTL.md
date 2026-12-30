# BOOM load queue ordering and completion

Run `make verify-sail` to regenerate `build/rvfi/QueueRTLViews.lean`
from the mixed SoC and check the `SailBridge.QueueRTL` results.
[The binding manifest](../../tests/sail_queue_rtl.py) names signals and
widths for the generic CIRCT translator. It also builds a private
mutation in which the short response takes its tag from the refill.
[The observation module](QueueRTLProbe.sv) keeps internal combinational
nets visible while the clocked cones come from the original LSU.

## What comes from RTL

* [QueueRTL](QueueRTL.lean) uses the actual next-state logic of
  `ldq_order_fail`, `ldq_observed` and `ldq_succeeded` for every one of
  the 24 rows. `exactRow` proves a common transition law separately for
  each row. It covers all three dispatch ports, wrap-aware age
  comparisons, byte overlap, release observation, forwarding conflicts,
  both response paths and simultaneous updates.
* [QueueRTLArb](QueueRTLArb.lean) checks the connections in `BoomTile`.
  `wired` proves identity of DCache response valid bits, queue selectors,
  load indices and data at the LSU, plus the LSU integer result, branch
  mask, physical destination, ROB index and valid bit at the core.
  `crossedTag` distinguishes the mutated wiring with tag 3 versus tag 4.
* `searched` derives the store comparison enable, address, index and
  full byte mask from a doubleword store address generation or retry
  without a TLB miss. `priority` proves that a short response blocks a
  refill and that a pending wakeup also blocks the refill. `receive`
  and `forward` establish the integer data register update and exact
  branch/exception suppression condition. The forwarding proof starts
  at the selected, replicated store word and requires an aligned LD.
* [QueueRTLTrace](QueueRTLTrace.lean) composes these functions over
  arbitrary finite lists of LSU observations. Each tick updates all 72
  modeled state bits. No initial success, observation or order-failure
  bit is assumed clear.

## What follows over time

`provenance` shows that a set success bit either survived from the
initial state with no intervening reuse or response, or has a last
producing bypass or response edge. Reallocation alone cannot inherit
an earlier successful completion. A response on the dispatch edge is
still possible in this projection.

For a live, unforwarded load with a known physical address, nonempty
byte mask and executed or succeeded bit set, `detected` shows that
an older SD search to the same doubleword sets the order-failure bit.
The age relation compares the queue pointers including wrap. `sticky`
preserves the failure until reuse. If the entry is still live,
`violation` derives the actual `ld_xcpt_valid` signal, including after
any number of intervening cycles. This is the local exception request
before arbitration, branch filtering and ROB handling.

`discard` shows that canceling rows selected by the hardware failure
bits is a silent [outstanding-read transition](InFlight.lean) and
removes the conflicting tag. `complete` and `emit` use the integer
response register's actual next data and valid bit, plus the successful
queue update, to construct a [load observation](MemoryTrace.lean).
This requires the selected response to match a live outstanding sample,
a legal aligned low-address LD, initialized bytes, integer destination
selection and no branch or exception kill.

## What still needs proof

`aliases` proves that flipping bit 5 of both response tags leaves all
three modeled next-state bits unchanged for every row. The hardware
uses only the low five bits for row selection. Correct reuse therefore
needs a separate lifetime invariant that excludes canceled or delayed
responses after reassignment. The alias law alone establishes no RTL bug.

The input stream still supplies the other queue fields, store ordering
pointers, load address, byte mask, forwarding selection, two concurrent
forwarding conflict signals, destination type and branch metadata.
The proofs establish the effects of those inputs. They do not yet
derive the entire input stream from reset, show that every conflicting
read is replayed before commit, prove DCache data freshness or match a
physical writeback to the retiring ROB head. The conditional discard
rule does not imply that the RTL literally clears an abstract tag
table at architectural store retirement.
