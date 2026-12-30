# Concurrent grants and the receiving load

Run `make verify-sail` to check [Concurrent.lean](Concurrent.lean).
The proof imports the product's [global permission invariant](../../formal/Global.lean.in),
the [AXI device model](External.md) and the [BOOM refill path](BoomRefill.md).
The manager and both clients use the same clock. The result is a safety
theorem for successful acquisitions. It does not require fairness.

## From a D beat to ownership

An `Acquisition` records a successful D transfer through the two response
FIFOs and identifies its most recent A allocation. The A opcode must be
AcquireBlock and the selected client must be the requester. A Get would
also be a legal read but would give no authority to install a line.
`delivery` derives a directory installation and a continuously occupied
slot up to the D transfer from the translated controller.

For every clock from that transfer while the transaction remains in
flight, `exclusion` rules out a competing claim, a metadata installation
and a busy MSHR for the watched line in any distinct linked BOOM cache.
This uses the private tag, probe, D and E paths in `Global.Links`.
It allows other lines and other manager slots to make progress.

## Comparing two acquisitions

Take successful acquisitions on distinct clients in D order. They
watch the same 16-byte physical sector, but can address different
bytes and install in different ways. `handoff` proves all of the following.

* The first delivery precedes the second allocation. Some intervening
  request forces the old cache to sample its tag before it acknowledges
  the probe. The requester can be a third client when the fabric has
  more than two. After the acknowledgement the old cache has no claim
  for the rest of that transaction.
* Each refill corresponds to a specific command and its first reply.
  Their issue clocks satisfy `t < first.d < second.a < u`. Each
  selected SRAM beat matches its own serialized snapshot. The proof
  derives the AXI read contract from the executable device.
* For each of the 16 byte lanes, either the lane is untouched on
  `[t,u)` and retains the first installed byte, or the second byte
  comes from the last enabled write to that lane in the interval.
  This identifies even an intervening write of the same value. Both
  snapshots have a corresponding execution of Sail physical writes.

`load` starts at the second installation, follows a finite sequence of
resident cache operations, and derives queue delivery and the generated
Sail `read_ram` result. With the ordinary address translation and
instruction operands in `Maps`, it derives the result of `execute_LOAD`.
The value can include later private stores. It need not be the value
that appeared in the first cache.

## Scope

The mixed product checks actual manager and BOOM controller projections.
A second instance of the BOOM private controller is quantified through
its links. The mixed product has a Rocket hart too, whose private cache
does not thereby satisfy BOOM's link conditions. The independent
`python3 tests/chipyard_coherence.py --boom` simulation exercises two
BOOM tiles.

A whole-system result still needs the actual cross-module clock and
payload associations for every client, including the D-to-MSHR burst,
the grant arbiter and the residency interval of the load. The separate
[publication theorem](Publish.md) connects dirty private stores to an
observed C payload and a rival acquisition under those conditions.
The byte theorem itself orders accepted manager commands. A universal
architectural memory-order result would also need to account for
stores retained in private caches.

## Replay with two real BOOM tiles

The [RVFI regression](../../tests/rvfi_regression.py) negotiates a
two-client fabric using the compiled generator's assets. It instantiates
the same unmodified BOOM tile twice before injecting any single-tile
fault. The [program](../../tests/boom_competing.sv) alternates the
writer of `0x80002000` and also stores to `0x80003000`. The two lines
alias in the directory and L1. A final store of 8 signals completion.

The simulation records `build/rvfi/regression/boom/Competing.pins`.
The five row types below use decimal fields.

| Row | Contents |
| --- | --- |
| T | Every post-reset clock |
| L | Each live acquisition slot, hart and line base |
| C | Hart, base and 128-bit data of an accepted ProbeAckData or ReleaseData |
| M | Accepted command tag, sector address, write mask and observed write or read data on either watched line |
| D | GrantData sink, hart, slot base, beat index and actual payload |

[Competing.lean](Competing.lean) parses the log in Lean. It rejects
clock gaps, simultaneous acquisitions of one line, mismatched dirty
writes and stale data. It requires overlapping activity on different
lines across harts. Each full sector write consumes the pending C data
at that address. Each watched memory read checks its live slot and
the most recent write. The sink and sector select a pending read for
each GrantData beat, consumed once. The generated `pairGrants` theorem
applies `Competing.grant` to every watched D observation in this log.
It recovers the active slot, client, matching read and either initial
zero or the newest matching RAM write in the prefix. Separate negative
checks delete a clock and replace a returned one with zero.

The measured run spans clocks 25 through 1067. It includes 32 dirty
beats on the first line, 28 on the alias and 84 watched GrantData
beats. This finite evidence uses the bench's synchronous command RAM
and trusts the observer and simulator. It does not exercise the AXI
device model or instantiate every premise of the symbolic theorem.
In the Sail regression, [two observers](RVWMO.md) also record the
retirements of both harts on these same clocks. Lean checks the order of
the ordinary memory effects, including an alias store without a
matching C beat before simulation stops. These records are separate from
the ten single-hart ISA traces.
