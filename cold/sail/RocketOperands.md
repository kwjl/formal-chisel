# Rocket integer operand provenance

Run `make verify-sail` from the repository root. The
[view generator](../../tests/sail_rocket_operands.py) reads
`build/products/mixed/RocketTile.sv` from the same generation as the
retirement checks. It writes `build/rvfi/RocketOperandViews.lean`.
The [named cuts](RocketOperandViews.json) and [probe](RocketOperandProbe.sv)
select the two IBuf source indexes, the six EX operand registers, the
logical WB write, the physical RF pins and the ID kill wire. The native
CIRCT translator derives the actual logic for each observation.

## What Lean proves

[RocketOperands.lean](RocketOperands.lean) covers the 28 operations of
`SailBridge.Mixed.legal`. The instruction buffer theorem concerns a
full-width, word-aligned instruction with no buffered halfword. Its
initial input data and old buffer contents are symbolic. The expander
produces the original word and register numbers from bits 19–15 and
24–20. The ID proof also checks that kill holds both operands.

At ID, writes get priority in youngest-to-oldest order. A source index
of zero overrides every producer.

| ID observation | Operand used in the following EX stage |
| --- | --- |
| x0 | Zero, even when an older operation names x0 |
| Matching valid EX writer | Forwarded MEM result |
| Matching valid MEM writer | Cache word bypass for a load, forwarded WB result otherwise |
| Matching WB port | Same-cycle write data captured into EX |
| No match | Asynchronous register-file read captured into EX |

`sources` proves this selection for arbitrary pending writers, including
simultaneous matches. Only instructions consuming rs2 require its value.
`addresses` proves the RF port addresses and enables independently of
both data inputs. `issue` uses these addresses to read the physical file
and closes the feedback through the operand flops. `selected` follows
the resulting bypass flags, low bits and high bits through the translated
EX muxes and ALU. `Attempt.fromFile` feeds that value to the MEM, WB and
retirement proofs. `Attempt.fromOperands` is the corresponding interface
starting with an already expanded instruction.

The physical RF is a 31-row asynchronous-read, rising-edge-write memory.
The translator checks its typed Moore graph against the
[reviewed reference](RocketOperandRF.sv). Lean models the array using
a function of its five-bit physical index. `written` relates a physical
write to an architectural update. `unused` proves that the invalid index
31 is never written for a normalized destination. Its read value can
be arbitrary. `wb_effect` checks that the RF pins producing a visible
event make the same update to the physical file. The semantic link
between the reference RAM process and the functional array remains
part of the memory model.

[Mutation witnesses](RocketOperandFaults.lean.in) re-evaluate ADD x1,x1,x2
after changing the newest bypass index from 1 to 2 and routing rs2 to
the rs1 address. Lean checks both changed outputs against the linked
original. The faults are injected only in memory.

## Scope

The single-issue theorem accepts an ordinary instruction with no decode
fault or interrupt. It requires the incoming file and pending results
in priority order to represent the architectural register state.
It derives the two actual consumed operands from this invariant.
The theorem leaves the origins and readiness of forwarded results,
acceptance, fetch-data correctness and recovery to the pipeline
relation. The ALU proof includes a load-data selection case, without
establishing that a particular memory response was valid or coherent.
The [retirement conditions](../../formal/Sail.md#retirement-histories)
still apply.

The [pipeline proof](Reach.md) discharges the pending-result and file
invariants on the clean integer stream by induction. Its input is the
word at the decode cut. The separate IBuf theorem checks the aligned
case and does not provide the fetch-to-image correspondence.
