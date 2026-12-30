# Progress for the Rocket integer pipeline

Run `make verify-sail`. [RocketReady](RocketReady.lean) proves
`SailBridge.RocketLive.executes`. Take any finite region of `k`
consecutive, aligned words starting at the reset vector, in the
supported 28-operation uncompressed integer profile. Under the service
and device conditions below, the coupled Rocket execution reaches
exactly `k` retirements by clock **5k + 3**. At that boundary all
32 architectural reads agree with the generated Sail execution.
The bound is conservative. It includes the three-clock offset in the
[physical register-file observation](Coupled.md).

The earlier coupled theorem takes a clock horizon and computes the
retirement count. This theorem starts with an instruction count and
proves that a suitable physical observation clock exists. No premise
specifies an issue schedule, a retirement time, a per-word stall count
or eventual retirement.

## Why the bound holds

1. [RocketLive](RocketLive.lean) uses the mixed product's
   [scoreboard write and hazard equations](PipeRTLHazard.lean).
   The starting score is zero, as in `PipeRTL.resetScore`. Starting
   from this value, `clearScore` and `idleScore` show the translated
   write port never sets a busy bit in the integer profile. The
   `ready` theorem shows the ID hazard output is clear, including
   when older stages have matching destination registers. It leaves
   the dependency bits and register numbers symbolic.
2. [RocketProgress](RocketProgress.lean) supposes there is a gap
   in retirement. A quiet WB clock excludes a valid MEM stage on the
   preceding clock. This excludes a redirect. Two consecutive empty
   MEM stages imply an empty EX, and a third implies no ID instruction
   because the hazard logic allows issue.
3. In such a gap, the [pending address proof](Advance.md) locates
   the required PC in the queue or in the frontend. A valid head
   would reach ID. A serviced S2 lookup at that address would also
   reach ID. In the remaining cases the translated frontend clears
   retry and advances S1 to S2. `moves` proves this directly from
   `AdvanceViews.front`. Three consecutive silent opportunities at
   the same PC are impossible.
4. `progress` concludes that some retirement occurs in clocks
   `t+1` through `t+5` whenever the current oldest PC is mapped to
   a supported word. `prefixCount` takes the first such event and
   advances the architectural cursor exactly once. Induction gives
   the bound for any finite contiguous prefix.
5. `RocketLive.system` constructs an execution using an immutable
   instruction memory. Each response refers to the actual pre-edge
   S2 PC, including speculative requests. `fixed` proves agreement
   between the recursive construction and the existing coupled
   trajectory. `running` verifies the chosen stall value against
   the translated hazard output on this same trajectory. `executes`
   applies the register agreement theorem at the derived clock.

The [two-word example](RocketReady.lean) uses ADDI followed by a
dependent ADD. It proves that x1 reaches 2 by physical clock 13.
The register result also agrees with the independently checked
[delayed-response execution](CoupledWitness.lean) of the same image.

## Service conditions and limits

* `Running` requires the ID stall wire to equal the projected hazard
  output and a valid I-cache response whenever an enabled S2 lookup
  addresses the current mapped PC. The constructed execution discharges
  both conditions. It uses hit service for supported instructions.
  The proof does not establish refill liveness or a cache hit bound.
* `available` selects scalar integer side controls without division,
  vectors or floating-point operations. The packed resource field
  `0x1028` sets divider readiness, FPU CSR readiness and ordered
  data memory. The remaining side bits, including CSR stalls, pause
  and fence controls, are clear. These are assumptions on the
  [translated cut pins](../../tests/sail_pipe_rtl.py).
* The coupled startup and external-channel assumptions still apply.
  Initial fetch contents and predictions can vary. The program and
  service restrictions exclude arbitrary control flow, compressed
  instructions, memory operations, exceptions and asynchronous events.
  This is conditional forward progress of the projected Rocket
  integer path. BOOM and unrestricted whole-tile liveness remain open.
