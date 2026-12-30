# Rocket GrantData through the cache to Sail

Run `make verify-sail`. The [bindings](../../tests/sail_rocket_refill.py)
translate the linked mixed product through CIRCT. They generate
`build/rvfi/RocketRefillViews.lean` from `RocketTile.sv` and
`NativeFabric.sv`. The [observation module](RocketRefillProbe.sv) names
internal control wires. The proofs reuse the physical arrays, arbiter,
read selection and WB logic from [RocketFresh](RocketFresh.md).

## What the proof covers

[The grant equations](RocketRefill.lean) derive the 64-byte AcquireBlock
address, source and victim latch for a cached transfer on a miss. While
S1 cannot replace S2 and no new cached command is accepted, the address,
LD command and refill way remain unchanged. The manager command advances
in 16-byte sectors. A matching read response passes through the selected
result register, D data formatter and actual RocketTile master crossbar.
The DCache consumes a successful source-zero GrantData of size six and
parameter zero.

[The burst induction](RocketRefillTrace.lean) covers any finite number of
wait cycles at each sector, including competing store requests away from
the watched word. `reached` iterates the translated counter and
`grantInProgress` transitions on every prefix of each block. `closed`
proves that all four blocks return to idle. The initial reset values are
proved separately. The counters before accepted beats are 0, 3, 2 and 1.
Only the last accepted beat enables the new tag. An RTL mutation reverses
sector selection and moves the first write from offset 0 to offset 48.

The first D beat can write data while E is blocked. `earlyWrite`
exhibits this case. `delayed` constructs a burst with an arbitrary
number of such waits. These writes only affect the first sector and
the first accepted beat overwrites them. The proof uses the same clocks
for the tag and data ports. A pre-acquire miss in the physical tag
comparators and publication in the victim way imply a unique hit. The
data in that way is independent of every initial SRAM byte.

## Architectural data and limits

[The Sail proof](RocketRefillSail.lean) runs an arbitrary checked
single-hart instruction prefix, including overlapping stores, under the
[scalar routing contract](ClockReplay.md#from-memory-observations-to-bytes).
It seeds all eight words of the acquired line as well as the prefix's
accessed words. For the reached state, `fromHistory` proves the eight
generated Sail physical RAM reads that supply the four responses.
For an aligned LD at the watched low 32-bit address it proves each
response byte agrees with the latest covering earlier store, or zero
when no such store exists. The load itself requires no observed result.
Under ordinary address routing, correct effective address and zero
`mstatus`, the generated `execute_LOAD` installs that value. The separate
`writeback` theorem follows the same word to Rocket's physical write port
for a live retiring request, including write suppression for x0.

The memory model supplies all four matching manager reads from one
coherent snapshot. Proving that a running AXI memory or a dirty owner
supplies those bytes, and that unrelated responses cannot be selected,
remains open. The DCache projection fixes a stable pending request,
idle reset, hit-update and probe metadata writers, and a noninterfering
store stream for the watched word. The miss and returning hit use that
same address and victim way. The acquisition and retention lemmas
describe when those controls hold. Their upstream causes, including
instruction decoding, cancellations and arbitration on arbitrary clocks,
remain outside this proof. The result covers the first read after the
burst. Later stores, evictions, probes and concurrent harts require a
longer simulation invariant.
