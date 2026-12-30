# BOOM integer completion and retirement

Run `make verify-sail` to generate `build/rvfi/WindowRTLViews.lean`
and check the proofs. The [input bindings](../../tests/sail_window_rtl.py)
use the `BoomCore` hierarchy of the mixed product's `BoomTile.sv`.
The native CIRCT importer supplies the Boolean equations, including
next-state logic. The three bank functions remain available for kernel
reduction without compiling executable code for their 32-result tuples.

## Which events can clear a busy bit

[WindowRTL.transition](WindowRTL.lean) covers all three banks and
every row, with symbolic pre-state and simultaneous inputs. A physical
ROB index concatenates the five-bit row and two-bit bank. Each busy
flop follows these rules, in priority order.

1. Rollback clears the bit.
2. Any of seven valid writeback responses or three LSU clear signals
   matching the full index clears it, including on a simultaneous enqueue.
3. Enqueue to this bank and row sets the bit for an ordinary instruction
   and clears it for a fence or fence.i.
4. Otherwise the bit keeps its value.

For the three integer ALUs, `delivered` follows the valid, index,
physical destination and predication bits through the response
registers and the connection to the ROB. A valid ALU result survives
if the previous flush register is clear and none of the three valid
mispredictions selects a branch tag in its mask. The current ROB flush
becomes the next flush register. A physical file write can occur even
when the corresponding ROB response is suppressed. `integerFile`
proves that a surviving response with integer destination type has an
enabled physical write carrying that destination and the ALU data.

A negative test substitutes the physical register tag for the ROB index
on the middle integer port. Both tags are seven bits wide. The three
consumer translations must agree on the original tile and disagree
after the substitution.

## From local transitions to a schedule

[WindowRTLPath](WindowRTLPath.lean) watches a single surviving integer
allocation. `cause` proves an equivalence for an occupied, busy row. If
there is no rollback, reuse or matching noninteger completion, its
next busy bit is clear exactly when a surviving ALU response addresses
it. This lemma does not require a schedule or result value.

`Track` follows a window entry and its 32-bit busy bank. It admits
enqueue, issue, retry, completion and other [window actions](Schedule.md)
that keep the watched job. An issue offer identifies the physical
ROB index, destination and both sources. Its acceptance and launch use
the [scheduler proof](ScheduleIssue.lean). Completion uses the captured
response at the ROB and the corresponding earlier physical write.
This treats the write and its registered notification as one logical
window action.

`tracks` derives a schedule path and proves by induction that the
watched busy bit is clear exactly when the tracked job is done.
`release` reads the architectural commit valid from the translated
[ROB observer](RetireHW.lean). It derives the job's done guard for
any bank and head row. `sameEvent` uses the selected compact uop's
destination fields to identify the event on that physical lane with
the canonical window event. `retire` constructs the resulting schedule
path. `refines` gives a successful Sail run, consecutive orders and
agreement of PC and all 32 committed physical reads.

[Witness.runOne](WindowRTLWitness.lean) takes the p32 winner from the
collapsing [issue queue](Issue.md). It follows ADDI x1,x0,1 at
0x80000000 through enqueue, issue, integer completion, bank 0 row 1
commit and a generated Sail step. It accepts any initial busy vector
and any initial register file with x0 equal to zero. The witness supplies
a valid nonexceptional ROB entry and matching compact metadata.

## Boundaries

The busy equation and ALU routing results quantify over arbitrary
inputs to their RTL cuts. The multi-cycle result assumes that one
integer job retains the selected index, no foreign unit completes that
index, and no delayed response aliases its new owner. It requires a
matching pending ALU result, an available issue offer with matching
tags, and a schedule for other actions. It assumes the observed head,
validity, compact metadata and image identify the surviving instruction.
It does not derive the full ROB allocation and cancellation history,
the alignment of intervening physical writes with delayed notifications,
or the control inputs and eventual progress of every reachable tile.
