# Rocket memory arbitration, retirement and instruction hazards

`make verify-sail` uses [these bindings](../../tests/sail_pipe_rtl.py)
and [observation wires](PipeRTLProbe.sv) to generate
`build/rvfi/PipeRTLViews.lean` from the linked mixed product. The
`request`, `stageOne` and `returnBus` views start at `RocketTile`.
They cross the instantiated core, PTW/data arbiter and DCache pins.
The clocked DCache and core views use their emitted module definitions.
The bindings describe ports and widths. CIRCT translates the logic.

## Request and response ownership

[PipeRTL](PipeRTL.lean) proves the following for cached scalar memory
operations with reset deasserted.

* `launched` derives loss of PTW priority, request ownership and S1
  capture from a valid integer EX memory operation and core ready.
  The outgoing tag concatenates the five destination bits, the integer
  class bit and the owner bit. The old S1 tag and data controls are
  unrestricted.
* `moved` tracks the arbiter owner and S2 capture. It excludes a kill
  and simultaneous uncached data grant. `returned` derives the response
  owner, core tag, read flag, replay bit, nack and returned data.
  `rejected` covers a first-stage nack even when the stale S2 tag
  belongs to somebody else. `wrongOwner` distinguishes an RTL mutation
  that routes the response by its integer/FP bit instead of its owner.
* `retryOnMiss` proves CSR retirement iff the cache hits and S1 did
  not nack. On a retry the RF enable is zero and the scoreboard is
  unchanged. `hitLoad` and `hitStore` prove the actual WB effects.
  `deliveryLoad` and `deliveryStore` derive the register transition
  required by [Interleave](Interleave.lean), including the suppressed x0
  write and the inverted physical address.

[PipeRTLHazard](PipeRTLHazard.lean) uses this result in `loadStep`
and `storeStep`. The retired CSR flag forces a hit. A load's sample
must still be present under the EX token and expected word key.
These theorems construct the memory alternative of
[the mixed schedule](MixedSchedule.lean). They retain the decoded image,
address range, alignment and platform conditions described in
[MemoryTrace](MemoryTrace.md).

## Reachable scoreboard and control histories

`wired` supplies the translated stall and EX replay signals to the
[stage recurrence](Reach.lean). `linked` checks agreement on ID
acceptance, CSR retirement and physical write pins. `blocks` proves
an accepted ID cannot conflict with a writing EX memory instruction,
must mark a dependency on a MEM writer, and needs response-valid for a
WB memory conflict. `loadUse` proves EX replay for a marked consumer if
the producer advances to WB and the response is absent.

`resetScore` derives the initial empty scoreboard at reset.
`scoreboard` proves the bit update for each logical register, including
the priority of a new reservation over a concurrent clear. `tracks`
inducts over any finite input history after that reset. `protectedRead`
shows that when ID accepts a conflict with an outstanding writer,
the selected writer actually wakes the register and drives the RF
port for it. For a replayed integer cache response, the physical
write data equals the response data.

## Limits

The hazard recurrence takes source-use and side controls as inputs
and supplies the I-buffer fields from the ID word. It does not establish
all upstream decoder or fetch relationships. The cache transaction
proof assumes the fault-free WB slot is the corresponding instruction,
no competing long-latency source, ordinary cached routing, and the
specified control cuts. It does not derive a cache hit from tag-array
contents, prove the selected data word fresh, or prove store visibility.
The separate scoreboard induction allows competing writers. It proves
structural scheduling and register delivery, without establishing that
each response reflects the youngest architectural producer. The
transition proofs do not cover arbitrary whole-core clocks.
