# BOOM tag lifetime and cancellation

Run `make verify-sail` from the repository root. The proofs are in
`SailBridge.Lifetime` and operate on the clocked [Whole](Whole.md)
projection of the generated mixed product. The ownership argument uses
all three ROB banks, 32 rows per bank and the five physical write ports.
It has no trace length, latency or branch distance bound.

## What survives a redirect

[Lifetime](Lifetime.lean) reads the linked ROB valid and busy equations
at each edge. The most recent dispatch time distinguishes two occupants
of the same physical row and bank. `openAt` identifies every earlier
live state of the current occupant. `during` recovers its survival
conditions at the allocating edge and all later edges up to retirement.
`cancelled` and `noReturn` prove that after a rollback or a misprediction
that marks a younger slot, any later live occupant or retirement at that
slot must have a strictly newer allocation. They cover same-row younger
banks, wraparound, simultaneous enqueue and completion, and arbitrary
subsequent wakes. These results have no tag allocation, scheduling or
ISA premises. They say nothing about whether the upstream branch
decision or index was correct.

`pending` means a live busy integer producer whose matching completion
is absent on the current pins. The physical ALU write precedes its
registered ROB notification by one clock. `origin` proves that a
pending tag must either have had a pending producer at the previous
edge or have been newly reserved. Once a tag is ready, writing it
again as an outstanding producer requires a new allocation. This
claim about the pending predicate follows directly from the two
translated recurrences. Applying it to the physical writes also
requires the local producer rule below.

## From one-cycle checks to Sail

[LifetimePorts](LifetimePorts.lean) uses per-clock conditions on
allocation, dispatch, grant and write pins. `unique` derives disjoint
live destinations from reset using the same-cycle and already-live
allocation exclusions. Every delivered ALU grant must come from a live
slot that survives the issue edge. Since dispatch requires a vacant
slot, `aligned` excludes notifications coinciding with a replacement
dispatch or issued by a new allocation on the same edge. `killed`
derives notification suppression from the actual prior flush and
three branch-mask tests.

`matched` derives source and destination survival over the entire
interval from winning issue through pre-retirement. For a source, the
initial ready condition and exclusion of fresh reservations preserve
readiness. For the destination, `noticeClears` identifies the port that
actually clears the slot. Uniqueness excludes competing producers, and
the translated busy transition prevents a cleared producer from
returning. The suffix of the physical writes on the winning edge is
handled by the same-cycle priority condition.

[LifetimeHistory](LifetimeHistory.lean) starts with no pending
producers. Every retiring slot is ready, so its newly committed tag
cannot have an outstanding writer. `switch` proves this even when
other lanes of the packet also change the map. The post-packet check
excludes new reservations of committed tags. `restore` then derives the
original `Whole.domain` conditions over any number of clocks. The
result `refines` executes the generated Sail decoder and dispatcher,
relating its PC and all architectural registers to the final mapping
and preserving memory on the ordinary integer subset.

## Concrete execution and limits

[LifetimeWitness](LifetimeWitness.lean) checks the four-clock
`addi x1,x0,1` execution. It matches p32 to the first grant of the
translated [free list](FreeList.lean), checks the real dispatch pins,
discharges all local obligations and derives one Sail step. In a
second stream only the flush pin entering the ALU result register
changes. The physical write to p32 still supplies one. The registered
notice is suppressed, and `cancelledWrite` proves no lane retires on
any of the four clocks.

The local hypotheses in `Rules` and `alignedCode` still need proofs
from the complete generator for an unrestricted result.

* The allocation projection treats each enqueued slot as having an
  individual physical destination. Allocations avoid occupied ROB
  slots, live destinations, live readers' source tags and post-packet
  committed tags. The concrete free-list match does not establish
  these exclusions for arbitrary rename and deallocation histories.
* A surviving grant must be attached to the current live dispatch,
  carry its opcode and physical tags, and read ready sources. The
  dispatch tags of retiring slots must correspond to the committed
  logical sources. The remaining decoder and static program premises
  are the same ordinary integer subset as in Whole.
* Each enabled write must name a pending producer, and a winning
  ALU's physical cell must be free of later same-edge overwrites.
  External clears may target only live noninteger slots. These
  conditions exclude some legal implementations with unused tags,
  bypassing, other integer units or concurrent late writes. The
  proof does not infer them from the entire issue or rename pipeline.
* Eventual progress, exceptions, memory instructions, other ISA
  extensions and inter-hart consistency lie outside this result.
