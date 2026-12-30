# From sampled tile clocks to a Sail execution prefix

Run `make verify-sail` at the repository root. One
`build/generators/rvfi.fcgen` produces the two single-hart simulations
and [the mixed product](../../examples/products/mixed.yaml). See the
[reproduction guide](../../formal/Sail.md) for prerequisites.
`build/rvfi/regression/{boom,rocket}/{Loads,Cold,Wrap}.pins` contains
1,451 post-reset clocks in total. The six intervals end at 390 retired
instructions including boot. `build/rvfi/GeneratedCheck.lean` contains
the concrete replay and execution theorems. The raw observations and the
separate RVFI certificates are regenerated each run.

| Workload | BOOM clocks | Rocket clocks | Retirements per tile, including boot |
| --- | ---: | ---: | ---: |
| Loads | 134 | 109 | 16 |
| Cold | 99 | 96 | 13 |
| Wrap | 454 | 559 | 166 |

All three BOOM runs include three simultaneous retirements. Wrap executes
40 store/load pairs, reusing physical queue and ROB rows.

## What the two checks establish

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
  From the second snapshot onward Lean also compares all 96 busy flops
  with their predicted values from the previous edge. `checkedBank`
  proves the executable comparison implies agreement at every row with
  the CIRCT next-state function. The initial busy vector is sampled.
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
  [ClockGuards](ClockGuards.lean) proves the dispatch and owner conditions
  are necessary for acceptance.
* **Rocket** appends the WB controls, instruction and data, fault bits,
  DCache response, CSR and late-result inputs to C. Inactive response and
  late data are gated off. The translated WB logic determines retirement,
  exception, write enable, inverted address and write data. **R** gives
  the retiring raw instruction, PC, memory controls and actual W0 pins.
  A store requires **M** with its PC and S1 data on the immediately
  preceding clock. This checker rejects unmatched late writes and traps.

Negative examples independently perturb BOOM stall, busy state, queue
owners, the Rocket WB valid bit, W0 data and the S1 store PC. A separate
mutation drops a cycle boundary. These altered logs must all fail replay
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
pipeline assumptions listed there. The replay instantiates the retirement
and busy logic on observed cycles. It does not produce a reset-to-retire
induction over every whole-core state or instantiate all the queue and
scheduler invariants for arbitrary histories.

The finite replay relies on Icarus, pin selection and the testbench
initialization, the CIRCT translation, and Lean's native evaluation
for parsing and computing the concrete lists. The two simulator tiles
and the mixed product have separate lowerings. Agreement on these inputs
and the separate ALU comparison do not imply full design equivalence.
The Sail proofs also inherit the platform declarations and bit-vector
certificate dependencies printed by the audit. None of these traces is
a multicore memory consistency test or a proof of all ISA extensions.
