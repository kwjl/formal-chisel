# Rocket pipeline reachability

The `SailBridge.Reach` proofs distinguish retirement provenance under arbitrary inputs from sequential execution under a clean integer workload. Both use the same simultaneous transition.

## From the generated circuit to a clock

`tests/sail_reach.py` uses the generic CIRCT extractor on the mixed product's `RocketTile.sv` with `ReachProbe.sv`. The static pin manifest in `ReachViews.json` selects 73 inputs and 35 outputs. The 29 pairs of current and next register fields form `Pipe`. The remaining six outputs expose CSR retirement, three register-file write pins, WB redirect and decode kill. `Reach.tick` repacks the generated function's tuple. `atCycle` feeds all 29 updates back together on each edge. The ID rs1 pin comes from the instruction. Remaining external and internal cuts may vary by cycle.

The extraction, manifest, hand-written connections between views and two-state bit-vector semantics are part of the trust boundary. The Lean build checks the emitted equations. It does not prove that the selected cuts cover all state in Rocket.

## What can reach retirement

* `drain` proves that three invalid decode cycles from arbitrary flops leave no live tokens. A flush can retain a stale MEM payload. `liveM` excludes it. `startup` rules out retirements for the first three observations after this drain. `coldStart` derives the stronger clean initial condition for sequential execution after a fourth bubble with `clear` asserted.
* `source` works with arbitrary stalls, errors, redirects, replays and overlapping instructions. A CSR retirement at cycle `t+3` implies an accepted decode at `t` with the same instruction and PC. In the supported integer subset with no conflicting memory response at WB, the write pins have the correct enable and complemented destination and the data came from the ALU at `t+1`.
* `throughput` gives the converse for a normal initial pipeline and an uninterrupted `clear` stream. It proves an equality of valid bits, including bubbles.

The initial state proof allows arbitrary contents before draining. The treatment of the explicit warm-up interval places no architectural guarantee on writes during the drain. Start the architectural comparison using the register file **after** warm-up.

## From physical operands to Sail

`ReachOperands.lean` uses `regular` inputs. They satisfy `clear`, exclude long-latency writes and conflicting data responses, and require `Mixed.legal` on valid words. This covers the existing ordinary 32-bit-encoded RV64 integer subset. There is no spacing requirement between dependent instructions.

1. `holds` proves the stage-control invariant. `rfStep` updates physical register cells from WB pins. `ahead` overlays pending WB, MEM and EX writes in age order, ignoring x0.
2. `forwarded` identifies this image with the operand network's youngest matching producer. `shift` derives the next image from the actual transition. `physical` equates the entire image to the physical file three clocks later, even across younger writes to the same register.
3. `trace` advances the generated Sail decoder, dispatcher and PC once per retirement. `count` reads CSR retirement pins in the window starting at the three-cycle latency. `refines` requires a fetch and a link from the translated operand network to the ALU cut on issues.
4. `generated` discharges that link by construction. `frame` feeds the translated execute result into the following cycle. `sameFrame` and `connectedSupply` prove that the resulting stream implements the same projection. For any allowed initial file and prefix of length `n`, Sail successfully executes the retirement count and its register image agrees with every physical architectural read after `n+3` edges.

This is a proof of the connected projection. It still requires the instruction stream to match the static program image and PC, plus the clean input contract. It leaves the fetch system, general hazard control, arbitrary exceptions, memory operations, compressed instructions and other ISA classes outside the sequential theorem. The use of a fixed-profile operand decoder and manually linked ALU cut also leaves full netlist equivalence open.

## Concrete overlap regression

`Overlap.three` instantiates the connected theorem on three consecutive issues starting at `0x80000000`. Two `ADDI x1, x1, 1` instructions precede `ADD x1, x1, x1`. Both operands of the final add require the youngest producer despite a competing older write. For arbitrary initial physical file contents and old operand latches, the test proves exactly three retirements and agreement of the six-edge physical register image with three Sail executions.

## Comparing physical files

[CoreAgreement](CoreAgreement.lean) removes bubbles from a Rocket prefix
and feeds the accepted words into the [BOOM schedule](BoomOperands.md#from-a-single-read-to-a-history).
`scheduled` uses `throughput` to show that its length is exactly the
count at the translated retirement pins. `filesAgree` identifies the
two final Sail states by determinism of `Sequence.run`. Consequently
every BOOM architectural read through the final physical map equals
the corresponding Rocket physical read at edge `n+3`. This proof
requires neither equal clock counts nor an assumed equality of event
payloads. `overlapAgreement` instantiates the three dependent writes
above, with arbitrary choices of BOOM ALU lane and ambient inputs.
