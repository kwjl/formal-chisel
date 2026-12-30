# BOOM physical register allocation through retirement

Run `make verify-sail` from the repository root. The Lean namespace is
`SailBridge.Provenance`. The allocator uses the same generated
`FreeListViews.transition` as the existing integer free-list checks.
It has 100 physical tags, three request lanes and 16 branch snapshots.
The argument is specific to this generated circuit.

## What makes a tag available

[Provenance](Provenance.lean) feeds back all the allocator registers.
Its input bus includes the three allocation requests, three branch
marks, misprediction and rollback controls, three deallocation pins and
three despeculation pins. A tag in one of the three valid grant registers
is available even if its bit has already left the free mask. `good`
says that each available tag occupies at most one of those four places.

`resetPool` proves that exactly tags 32 through 99 are available after
reset, for arbitrary initial register contents. `pool x 0` starts with
a reset edge and one idle edge with all input pins low. The latter
prepares the registered grants before the first dispatch clock.
`update` isolates the selection circuit, proving conservation of any
watched tag when return inputs to the mask are suppressed.
[ProvenanceReturn](ProvenanceReturn.lean) then proves how the actual
return terms change the result, including simultaneous returns.
The composition uses the same hardware transition for both facts.

Under `Healthy`, an actual return must concern a tag currently outside
the whole available set. For every clock in the checked prefix,
`supplies` proves that the next available set consists exactly of
previously available tags that were not granted on a requesting lane,
plus the tags returned on that edge. This covers stalls and concurrent
request and return traffic. `maintained` proves uniqueness of a tag
across the holders and mask, and bounds every available tag below 100.
Initial architectural tags can eventually return, so no permanent lower
bound of 32 is used.

## Connecting the allocator to the ROB

[ProvenanceROB](ProvenanceROB.lean) uses the allocation timestamps
and live bits from [Lifetime](Lifetime.md). `Driven` requires each ROB
enqueue to consume the matching valid allocator grant for its physical
destination in the same lane on that clock. Under this wiring condition
and `Healthy`, `issuedAgain` proves that two different dispatch clocks
assigning the same tag require a return strictly between them. For a
return at clock `k+1`, `originOfReturn` identifies one of three causes.

- One of the three deallocation pins presented that tag at clock `k`.
- The current redirect selected a branch snapshot containing the tag.
- The current rollback selected the speculative mask containing the tag.

The theorem gives a disjunction because causes may coincide. It does
not need assumptions about issue arbitration, instruction semantics
or eventual retirement.

For the ISA argument, `locked` tracks the destination and both source
tags of every live ROB occupant. `heldMap` tracks all architectural
mappings, including intermediate mappings as each lane retires.
`publish` transfers ownership from a retiring slot to a new mapping.
`advance` preserves both invariants across the next physical clock,
using two local contracts.

- `Sources` requires every dispatched reader to refer to a post-packet
  committed tag, a live producer or a same-cycle allocation.
- `Returns` requires every tag actually returned on an edge to be
  absent from the post-packet map and all next-state live destinations
  and readers.

[ProvenanceHistory](ProvenanceHistory.lean) uses this induction over
arbitrary finite frame lists to derive the allocation clauses of
`Lifetime.Valid` and `Lifetime.alignedCode`. In particular it proves
same-cycle grant uniqueness, exclusion of live destinations and readers
from new allocations, exclusion of committed mappings, and the bound
on physical destinations. `refines` passes these facts into the existing
Sail proof, yielding event order, register agreement, PC agreement and
unchanged memory for the supported integer subset.

## Examples and remaining assumptions

[ProvenanceWitness](ProvenanceWitness.lean) checks a four-clock
`addi x1,x0,1` stream against the clocked allocator and Sail. It reuses
the earlier witness's scheduling and decode facts. The tag bound and
ownership obligations come from the allocator induction. A separate
allocator test consumes p32 through p34 together, presents all three
deallocations on the next clock, checks the delayed mask, and verifies
the same three tags reappear in the grant registers after p35 through
p37 are consumed.

General executions still require `Healthy`, `Driven`, `Sources` and
`Returns` from the renamer and surrounding pipeline. The same-cycle
binding is a restriction on the combined streams. A pipelined wrapper
with intervening buffering would need its own connection proof.
`Side` retains ROB slot vacancy, issue identity and readiness, external
completion routing, producer and write-port conditions. `OperandsOK`
retains the instruction, PC, decode and architectural source conditions.
The theorem does not establish these for unrestricted BOOM executions,
non-integer dispatches, traps or memory operations.
