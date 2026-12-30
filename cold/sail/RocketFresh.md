# Fresh data at Rocket's physical write port

Run `make verify-sail`. The [bindings](../../tests/sail_rocket_fresh.py)
translate the linked `RocketTile.sv` in the mixed product into
`build/rvfi/RocketFreshViews.lean`. The [observation module](RocketFreshProbe.sv)
exposes named internal signals at the arbiter and response boundaries.
The data and tag RAM translations include every row and the registered
read controls. The two physical data banks instantiate the same RAM
definition. Lean uses the translated pins for both.

## Which write supplies a byte

[RocketFresh](RocketFresh.lean) identifies each byte by the eight-bit
row, two-bit way, one-bit half and three-bit byte lane. The half chooses
the low or high 64 bits of a 128-bit beat. The way chooses one of four
64-bit words in a 256-bit bank row. The imported descending packed array
uses `255 - row` for data and `63 - index` for metadata.

* `localCell` derives the byte transition from all 32 masked updates
  in the RAM. The local tactic gives intermediate expressions names
  and retains each defining equality for the bit-vector proof. This
  avoids repeatedly expanding the high and low unchanged slices.
* `connected` and `updated` transfer the transition through the array
  wrapper. A write needs the right row, an enabled write request, the
  selected half, the way bit and the byte-enable bit. Other bytes stay
  unchanged. `history` and `overwritten` establish this for any finite
  history, starting from arbitrary memory.
* `wrongHigh` detects a mutation that sends the low 64 data bits to both
  banks. The normal and mutated circuits are translated separately.

## From the read request to writeback

[RocketFreshPath](RocketFreshPath.lean) proves the data arbiter priority
for a store, refill and an unopposed CPU read. The read case includes S1
read enable and word mask. The tag RAM induction uses arbitrary masked
writes. `Unique` says that exactly one way has nonzero coherence state
and the matching physical tag according to that history. `chosen` derives
the one-hot output of the actual comparators. Both synchronous RAM read
proofs admit an arbitrary next request. The proofs only use a RAM output
when its registered read is enabled.

For aligned LD, `fresh` follows the selected half through S2 and the
response formatter. Each byte equals the fold of enabled writes to its
cell, starting with the initial byte. `lastWriter` eliminates the initial
byte when a last matching write exists. `writeback` then uses
[the Rocket return bus and WB logic](PipeRTL.md). Given retirement,
it derives a hit and absence of an S1 nack. The proof identifies the
write data byte, inverted register address and suppressed write for x0.

## Remaining obligations

The result concerns the last **physical cache cell** write. The proof
allows independent data and tag histories. For an architectural result
one still needs to establish that the histories arise together, that
every newly readable way has received the correct refill, and that
stores pending outside the array are accounted for. It also needs
line ownership, invalidation ordering and freshness of the refill itself.
The request proof starts at arbiter input controls. The response proof
uses a valid S1 read, no simultaneous writeback or uncached data takeover,
the corresponding physical address and an aligned LD. The WB connection
inherits the matched, live and fault-free transaction conditions of
`PipeRTL`. Recovering all of these from an unrestricted tile execution
and connecting every such access to Sail remains open.
