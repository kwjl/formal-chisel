# From sampled tile clocks to a Sail execution prefix

Run `make verify-sail` at the repository root. One
`build/generators/rvfi.fcgen` produces the two single-hart simulations
and [the mixed product](../../examples/products/mixed.yaml). See the
[reproduction guide](../../formal/Sail.md) for prerequisites.
`build/rvfi/regression/{boom,rocket}/{Loads,Cold,Wrap,Overlay}.pins` contains
1,745 post-reset clocks in total. The eight intervals end at 428 retired
instructions including boot, of which 102 are loads.
`build/rvfi/GeneratedCheck.lean` contains
the concrete replay and execution theorems. The raw observations and the
separate RVFI certificates are regenerated each run.

| Workload | BOOM clocks | Rocket clocks | Retirements per tile, including boot |
| --- | ---: | ---: | ---: |
| Loads | 134 | 109 | 16 |
| Cold | 99 | 96 | 13 |
| Wrap | 454 | 559 | 166 |
| Overlay | 162 | 132 | 19 |

The `Report.receipt` records from `ClockReplay.observe` give these
integer load sources. Counts cover retired loads only.

| Workload | BOOM short hit | BOOM refill | BOOM forwarding | Rocket response |
| --- | ---: | ---: | ---: | ---: |
| Loads | 3 | 0 | 2 | 5 |
| Cold | 0 | 1 | 0 | 1 |
| Wrap | 1 | 0 | 39 | 40 |
| Overlay | 5 | 0 | 0 | 5 |
| Total | 9 | 1 | 41 | 51 |

All four BOOM runs include three simultaneous retirements. Wrap executes
40 store/load pairs, reusing physical queue and ROB rows.

[Overlay](../../examples/rvfi/overlay.hex) first stores all ones. It
overwrites two bytes at offset 2, then the higher of those two at offset
3, then the four bytes starting at offset 4. The next LD must return
`0x0000005a5a23ffff`. It also reads subwords and returns to the first
line after writing a second one.

## What the checks establish

1. [ClockReplay](ClockReplay.lean) starts with empty maps, consumes the
   pin log and reconstructs the ordered events. Neither the program nor
   the reference trace is an input. For each run, `*_replay` proves that
   the result equals the independently collected RVFI list. The standalone
   certificate also checks that list against the pinned Sail simulator.
2. [ScalarExecution](ScalarExecution.lean) starts with that result, a
   checked immutable program and a separately computed sequence of
   architectural effects. Each `*_clocks` theorem proves `Scalar.Refines`.
   For **every split** into a prefix and suffix, this gives a run of the
   generated Lean Sail model for the length of the prefix, conditional on
   the register profile and address routing below. A split can occur inside
   a BOOM packet. It recovers the PC, all architectural register reads and
   byte agreement on the tracked words at that boundary.

3. [LastStore](LastStore.lean) computes the most recent store covering
   each byte by searching earlier retirements backwards. `lastLane` proves
   this search agrees with folding the memory transitions, for any
   initial memory. `newest` starts from zero data memory. Each `*_fresh`
   theorem connects the recorded return to this search for all loads
   in that run. Both the architectural checker and `linkedAll` must
   succeed. The latter matches the return source, destination or queue
   pointer, cycle and actual value. This step is independent of the
   virtual-to-physical routing condition for Sail. The stronger
   `readback` result runs the generated Sail model to the boundary
   immediately before that load. A physical `read_ram` there returns the
   bytes on the recorded bus and leaves that state unchanged. Only
   earlier instructions require routing, even for a split in the middle
   of one three-lane retirement packet.

The second proof uses the decoded instruction words and program PC at
each step. Its `checks` premise is discharged independently for each list.
Equal corruption of the RTL and simulator lists alone cannot establish
this premise. The execution result is conditional even when both lists
and their checks are concrete.

## Capturing schedules

[The passive sampler](../rvfi/pins.svh) uses `+pins` to take observations
before the monitor can end the simulation. The clocks use the same edge
and hierarchy as the monitor. The sampler shares live wires such as
the queue taps, without reading monitor history, order or event fields.
[Python](../../tests/sail_refinement.py) transports the raw text into
Lean. Lean rejects malformed or missing fields, incomplete masks and
gaps in the cycle numbers. The first edge after reset is cycle 25.

* **C** starts each clock with the cycle, retirement, dispatch or late
  write, physical write and exception signals. [ClockControl](ClockControl.lean)
  recomputes the retirement mask using CIRCT translations from the
  mixed product. The sampled mask must agree even on an idle clock.
  The derived mask drives the translated order counter. Its bits must be
  consumed once each, lowest active lane first. Each completed clock,
  including the last, must account for every observed write and dispatch.
* **BOOM** appends the head, commit controls, all three banks of valid,
  busy, exception and predication bits, tail, fence flags and all ten
  completion ports to C. Each completion byte packs valid above the
  seven-bit ROB index. `RetireHW.packet` selects the architectural lanes.
  The remaining control fields capture the branch index, partial row,
  enqueue stall, unique flags, exception and delay registers. Each
  `*_rob` theorem checks empty validity banks, initial pointers and mode,
  then connects every adjacent pair of samples to the translated
  [ROB transitions](RobReach.md). Lean compares head, tail, partial row,
  mode, exception delay, block registers, all 96 valid and all 96 busy
  flops. `checkedBank` proves the fast busy comparison agrees at every
  row with the CIRCT next-state function. The initial busy vector is
  sampled. Dispatch must use the current tail and the correct bank.
* **B** supplies each live lane at the same head. **D** saves the PC,
  instruction, physical destination and memory queue indices under the
  dispatched ROB index. **W** records the five physical write ports.
  The replay reads pre-edge state, applies writes, then invalidates old
  destination values on allocation. Physical zero is a usable register.
  The value 128 marks absence of an integer destination. A new dispatch
  may overwrite speculative metadata. The replay does not identify
  every killed instruction.
* **L** and **S** supply live address-ready queue entries for the head
  row. A store also needs valid data. Lean looks up the queue index from
  dispatch, checks the entire ROB owner and reconstructs each mask and
  payload. The returned load value comes from the physical file.
  [ClockReturn](ClockReturn.lean) recomputes the live result using the
  translated LSU selector on the short hit, refill and store forwarding
  inputs. It checks the registered output one cycle later and the W0
  write two cycles later. A receipt for a retiring load must agree with
  the ROB owner, physical destination and full dispatch LDQ pointer,
  including wrap. Allocation or a new physical write invalidates older
  associations.
  [ClockGuards](ClockGuards.lean) proves the dispatch and owner conditions
  are necessary for acceptance. In particular `delivered` traces an
  accepted W0 delivery through the previous two bus transitions, and
  `attribution` proves that the receipt belongs to the exact dispatch
  pointer, including the wrap bit, between allocation and retirement.
* **Rocket** appends the WB controls, instruction and data, fault bits,
  DCache response, CSR and late-result inputs to C. Inactive response and
  late data are gated off. The translated WB logic determines retirement,
  exception, write enable, inverted address and write data. **R** gives
  the retiring raw instruction, PC, memory controls and actual W0 pins.
  A store requires **M** with its PC and S1 data on the immediately
  preceding clock. For a load the checked response must have the integer
  tag for the destination and match the value at writeback. This checker
  rejects unmatched late writes and traps.
* **Rocket pipeline** observations extend C with the arguments to the
  translated ID, EX, MEM and WB logic. [ClockPipe](ClockPipe.lean)
  starts with the first observed state, checking that the pipeline is
  empty. Each `*_pipe` proof recovers every subsequent sampled state by
  iterating the translated transitions. For every four-clock window
  ending in retirement, the PC and instruction come from the accepted
  decode three edges earlier. Stalls, replays and other signals at the
  cut are sampled inputs. Reachability here concerns this projection.

Negative examples independently perturb BOOM stall, busy state, queue
owners, the Rocket WB valid bit, W0 data and the S1 store PC. A separate
mutation drops a cycle boundary. Further tests flip data on each BOOM
return path, the wrap bit alone, Rocket load data and a pipeline bit.
They also perturb the BOOM tail, partial-row flag, exception delay and
a valid bit away from the current head. These altered logs must all fail replay
before comparison with any expected architectural answer.

## From memory observations to bytes

[ByteRAM](ByteRAM.lean) reduces the generated plain RAM actions to
byte reads and updates for naturally aligned 1, 2, 4 and 8 byte accesses.
[ByteMerge](ByteMerge.lean) proves each store changes just the selected
lanes. A later load sees the resulting bytes even after partial overwrites.
`Matches` relates all eight lanes of each tracked architectural word to
the Sail state. `keysOf` includes the word of each event address, including
zero for non-memory events. `seed` initializes those words from the reset
machine's zero data memory. Instruction contents are separate.

`Scalar.stage` derives the memory stage and frame from those bytes and
the source register, immediate and pointer calculation. `Scalar.execute`
iterates the generated actions. `Scalar.prefixes` needs `routed` only
through the selected prefix. This platform premise requires zero
`mstatus` at memory operations and the address-level virtual action to
forward the result **and post-state** of the ordinary physical RAM
action at that address. It quantifies over data and resulting states.
No data value from a load or resulting byte map from a store is provided
as a separate assumption. Page translation, permissions, MMIO and
concurrent external writers remain outside the result.

## Proof boundary

The [BOOM completion](WindowRTL.md), [BOOM queue](QueueRTL.md) and
[Rocket pipeline](PipeRTL.md) theorems quantify over symbolic inputs
to selected functions of the linked RTL. They cover more input values
than the simulations. They retain the local ownership, routing and
pipeline assumptions listed there. The replay instantiates retirement,
ROB control, Rocket pipeline and return logic on observed cycles. A
reset-to-retire induction over every whole-core state and the queue and
scheduler invariants for arbitrary histories remain open.

The finite replay relies on Icarus, pin selection and the testbench
initialization, the CIRCT translation, and Lean's native evaluation
for parsing and computing the concrete lists. The two simulator tiles
and the mixed product have separate lowerings. Agreement on these inputs
and the separate ALU comparison do not imply full design equivalence.
The Sail proofs also inherit the platform declarations and bit-vector
certificate dependencies printed by the audit. None of these traces is
a multicore memory consistency test or a proof of all ISA extensions.
