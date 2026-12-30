# Rocket fetch, execution and recovery on one clock

Run `make verify-sail`. The [coupled induction](CoupledSail.lean)
connects the [frontend](Advance.md) to the integer pipeline. For every
finite prefix of the resulting execution, `SailBridge.Coupled.refines`
proves that the generated Sail program executes the retired instruction
count and agrees on all 32 architectural register reads. As in the
pipeline proof the physical observation for a prefix of length `n` is
at `n+3`, accounting for EX, MEM and WB. The theorem allows arbitrary
stalls and speculative redirects subject to the stated profile.
`Coupled.agrees` combines this result with the [BOOM allocator](Provenance.md)
for two machines with equal initial reads and equal retirement counts.

## Which connections are derived

[The binding](../../tests/sail_coupled.py) sends the mixed product's
`RocketTile.sv` through the shared CIRCT translator. The generated views
are in `build/rvfi/CoupledViews.lean`.

1. [Coupled](Coupled.lean) follows the fetch queue output through the
   actual tile to both the MEM comparator input and the IBuf, including
   instruction expansion. `fanout` proves agreement with the separate
   IBuf translation, even with stale partial data. `operands` checks
   the two source fields and destination against the expanded word on
   every valid decode. A second translation inverts response valid
   in the tile. `fault` proves the mismatch for every response.
2. `independent` verifies that the current offered packet is independent
   of the same-cycle redirect. `fanout` also holds for arbitrary stall
   and squash controls. The [joint step](Coupled.lean) therefore computes
   the current decode once, obtains the comparator, redirect and
   writeback decisions, then applies the actual controls to the
   next frontend state. `stateHW`, `front` and `attached` identify
   the old recurrences inside this one for every clock. In particular,
   the caller no longer supplies `Advance.sockets`. The four ID fields
   and the comparator response are determined even before imposing the
   integer program assumptions.
3. [CoupledControl](CoupledControl.lean) adds 16 EX and MEM registers
   to the feedback loop. Together with the translated EX retry and
   MEM replay equations they track interrupt, exception, replay,
   pipeline flush, compression, branches, JAL, division, load-use and
   SFENCE state. `preserve` proves the flags remain clear when live EX
   and MEM slots are integer operations and each accepted ID word
   belongs to the supported subset. A killed ID word may be arbitrary
   in this lemma. Cache and divider readiness are symbolic.
4. `reachable` proves the queue and buffer invariant, live-stage
   conditions, blank control registers and zero replay simultaneously.
   The proof uses the I-cache image only at enabled S2 responses.
   `boundary` then derives the hypotheses of `Advance.refines`.

## Concrete execution

[CoupledWitness](CoupledWitness.lean) supplies an initially occupied
fetch queue and a partial instruction before reset. An I-cache miss
delays the first response. At clock 4 the first word stalls. At clocks
5 and 6 the pipeline accepts `addi x1,x0,1` and `add x1,x1,x1`.
The two instructions retire at clocks 8 and 9. A missing successor
triggers a MEM redirect at clock 8. Lean checks the environment for
all clocks, proves the final x1 value is 2 and derives agreement for
the whole register file after both generated Sail steps. There is
no input retirement trace. The finite clock checks use native
evaluation. The symbolic proofs also use Lean bit-vector certificates
and the external declarations of the pinned Sail model.

## What remains assumed

* The pipeline starts empty in normal control, with blank side flags and
  cleared MEM replay. The frontend takes a reset edge with arbitrary
  queue and buffer contents. Establishing the initial core state from
  the complete implementation's reset sequence is still open.
* `Profile` restricts interrupt, trigger, fault, replay-next, FPU nack,
  data-cache nack and return controls, fixes the ISA status and
  requires no competing late or integer data-cache writes. The
  isolated-write condition is inherited from these input constraints.
  Decode uses the no-debug, no-fetch-fault and no-CSR-error settings.
  Stalls, stale operand latches and other unprojected pins remain inputs.
* Enabled S2 responses must have ordinary metadata and deliver complete
  aligned, supported integer words from the immutable image, including
  speculative responses. The I-cache implementation and translation
  machinery have yet to establish this contract.
* The proof covers the 28-operation integer profile. It leaves memory
  instructions, traps, compressed execution and progress outside this
  recurrence. The BOOM side retains its own allocation, issue and
  code conditions. Full unrestricted whole-core refinement is open.
