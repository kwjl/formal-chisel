# Global ordering of ordinary and atomic memory operations

Run `make verify-sail` to generate and check four [two-hart histories](AtomTrace.md).
Each pair runs the same program. The [Lean check](../../tests/sail_atomics.py)
consumes both raw streams and the two private DCache logs. A successful
check supplies a global order containing each ordinary and atomic
memory operation exactly once, including one failed SC marker. It
checks the actual data at every cut and relates both SC decisions to
the issuing DCache.

The architectural references are the [RVWMO memory model](https://docs.riscv.org/reference/isa/v20250508/unpriv/rvwmo.html)
and the [RISC-V A extension](https://docs.riscv.org/reference/isa/v20250508/unpriv/a-st-ext.html).
The Lean criteria are sufficient for a restricted class of finite
histories. The proof does not generate an order for every possible RTL
execution or enumerate every order allowed by RVWMO.

The [BOOM clock induction](ReservationNet.md) derives a sequence of
accepted orders from a serialized S2 stream, grant and tag observations
and local byte transfers. It fixes the predecessors of each event
through all future clocks. The [external progress proof](ExternalProgress.md)
gives a separate condition on AXI service.

## Event and byte semantics

[AtomOrder](AtomOrder.lean) records the hart, retirement rank, clock,
physical address, width, kind, source value and destination result.
The following operations share one byte map.

| Operation | Read from the pre-state | Update at this position |
| --- | --- | --- |
| Ordinary load | Accessed bytes | None |
| Ordinary store | None | Source bytes |
| AMO | Old bytes, sign extended to XLEN | Result of the selected operation on the source and old bytes |
| LR | Old bytes, sign extended to XLEN | No data write. Establish this hart's reservation. |
| Successful SC | None | Source bytes. Consume the reservation. |
| Failed SC | None | Consume the reservation. Preserve memory. |

A successful SC returns zero. The generic checker permits a failed SC
with a nonzero result, including a spurious failure. The program checker
further requires the exact observed 0 or 1 to follow from the preceding
history. A failed SC occupies a place in the list to prevent later reuse
of its LR. It is never a candidate source for a load.

* `order` proves every inversion is a plain store followed in program
  order by a plain load in the same fence epoch. Users of this relaxation
  must supply epochs separating ordering fences. In all four RTL checks
  the epoch is the instruction's rank. `AtomTrace.strict` therefore
  preserves **all** program-order pairs, including all fence and
  dependency edges between the recorded memory instructions.
* `loadValue` proves the [last eligible writer rule](RVWMO.md) separately
  for each byte, across all harts. Local pending writes can forward to an
  ordinary load in the relaxed model. `noForward` rules them out at an
  atomic event. A read with no eligible writer receives the initial byte.
* AMOs occupy one place in the order. [AtomRAM.amo](AtomRAM.lean)
  applies the generated Sail instruction to the preceding shared byte
  state and returns the old value. The successor memory contains the
  computed result. No other hart can interleave between those two parts.
  The proof covers the nine standard word and doubleword AMOs, including
  signed and unsigned min/max, under the [Sail port conditions](SailAtom.md).
* [AtomPair.atomicity](AtomPair.lean) extracts the earlier matching LR
  for **each** successful SC. The pair has the same hart, address and
  width. The proof excludes an intervening LR or SC from that hart.
  For each byte it splits the prefix at the actual source store, or
  proves there was no source store. No intervening store covers that byte
  after the source through the SC. This rule excludes overlapping local
  writes as well as remote writes. An equal-value overwrite still breaks
  the reservation.

The model conservatively uses the accessed bytes, exact LR/SC address
and width, and regular aligned RAM with no external writers. Actual
controllers may lose reservations earlier. The general success rule
does not require every eligible SC to succeed. The finite results
establish no unbounded progress property.

## Constructing the four witnesses

[AtomTrace](AtomTrace.lean) validates contiguous ranks and the instruction
at each PC, starting with the reset trampoline. It uses the project
architectural step for arithmetic and control flow, checks the hart ID
and fence words and tracks the latest register values for address and
store operands. It rejects truncated runs that fail to reach both
terminal jumps. The register predictor for these control instructions
is separate from the generated Sail memory-instruction proof.

For this program a consistent interleaving can be built from the two
loops. Earlier unsuccessful polls precede the corresponding flag store.
Each final poll follows that store. Program order breaks ties within each
portion. The constructor uses the fixed first store rank in this image
and the positions of the remaining polling instructions. It never sorts
on returned data. The same construction works for all four observed
poll counts. [AtomWitness](AtomWitness.lean) proves permutation, order,
read origins, pairing and the zero memory effect of the failed SC. It
also proves the generated Sail dispatch result for each memory
instruction under the documented conditions.

[AtomAgreement](AtomAgreement.lean) joins the SC in that order to a
cache observation by hart, address, accepted command, clock offset and
failure output. It derives both the private controller state reached by
the elapsed clocks and the equivalence of the global reservation at
that SC with a matching live counter and line. A success therefore
has both a global LR witness and a local, unconsumed LR within the
hardware's lifetime. The flag access has already cleared the second
hardware reservation. The conflicting AMO independently precludes
success in the global order.

The generated theorems in `build/rvfi/GeneratedCheck.lean` have prefixes
`atomicBoom`, `atomicRocket`, `atomicMixed` and `atomicReverse`.

| Suffix | Conclusion |
| --- | --- |
| `0RTL`, `1RTL` | Every observed cache clock follows the translated reservation transition and SC comparator. |
| `Order` | A validated permutation of the two streams with the byte and pairing conclusions above. |
| `Stateful` | The parameterized Sail SC dispatcher takes its reservation answer from that same history. |
| `Agreement` | The architectural and DCache predicates agree at every observed SC in the workload. |
| `Conflict` | Forcing the second SC to succeed fails the generic order check even when the test ends immediately at that SC. |

The last test invokes the generic checker directly without comparing to
the expected final outcome or the later load. Other negative tests change
a counter value, the old value returned by AMO, an operand producer and a
branch destination. [Kernel examples](AtomExamples.lean) also exercise
all 18 AMO width/operation combinations, intervening SC attempts, a
replacement LR, overflow and a remote same-value partial overwrite.

## From a sequence of controller clocks to a global order

[AtomSchedule](AtomSchedule.lean) proves a second, symbolic result.
`Path` starts with empty reservations and arbitrary RAM. Each clock
advances the CIRCT-translated
controller for every hart and either stalls or publishes one event.
The choice of hart, controller type, number of stalls and number of
events are unbounded. The transition reads the current byte map,
updates it on writes and tracks the minimum permissible rank per hart.
No event looks ahead or searches the history for an LR.

The proof maintains an invariant relating **live hardware counters**
to **architectural reservations**. A rising counter comes from an
accepted LR. A surviving counter keeps the old line and rules out a
consuming local access. While the line remains live, read permission
and a writer's need for exclusive permission rule out an overlapping
remote update. A successful SC therefore has a reservation in the
preceding history. The converse is unnecessary because a counter can
expire. `reachable` proves the invariant and RAM agreement together
with an extension property for all future higher-ranked suffixes.
`order` instantiates the suffix with the empty list. This supplies the
input to the byte, Sail RAM and LR/SC results above for **every** such
finite path. [Two synthetic examples](AtomScheduleWitness.lean)
instantiate the local rules for a successful pair with each RTL
function and check the written byte.

[AtomScheduleSail.conditional](AtomScheduleSail.lean) supplies the
translated counter and line comparison to the generated Sail SC action
at any eligible issuing edge. This covers word and doubleword operations
with arbitrary ordering bits under the same `SCBus` premises. The result
is the hardware response and the corresponding next global byte map.
A positive answer gives the full LR pairing and byte origin theorem.
An expired counter can return failure even without a competing store.
This proof is independent of the stronger outcome check on the four
observed histories.

The local `Link` premises are substantial. They connect accepted LRs
and SC results to the correct instruction, constrain the DCache pins,
require read permission for a live reservation and require exclusive
publication of each written byte. LR and SC use one designated
address and width per line and hart. The event interface serializes
operations, respects same-hart rank and supplies read bytes from the
current map. Establishing those premises for overlapping, speculative
tile execution remains open. The four simulations above use the
separate finite order checker. They do not assume the controller
clocks are already in the architectural order.

## Remaining obligations

The four traces are finite witnesses under simulation, observer and
CIRCT translation assumptions. They do not establish that every
unrestricted pipeline and cache execution produces such a history.
The register and translation conditions at each Sail instruction still
need a whole-core invariant. The architectural model omits misaligned
splits, page-table effects, devices, arbitrary reservation sets, CAS,
precise traps and unbounded LR/SC progress. General preserved program
order for relaxed code and all-hart coherence remain open.
