# What survives speculation

Run `make verify-sail` to build the mixed Rocket and Large BOOM v4 product
and check the projections against the generated Sail model in Lean 4.29.
The strongest common conclusion here is equality of **all 32 architectural
register reads** after the same surviving integer program. Execution time,
physical register numbering and discarded instruction words can differ.

## A write that must be discarded

[DiscardedIssue](DiscardedIssue.lean) connects a finite scheduler run to
[RecoveryAgreement](RecoveryAgreement.lean). The witnesses use the
following inputs and derived results.

| Stage | Supplied | Derived from translated hardware and Lean invariants |
| --- | --- | --- |
| Allocation | Reset, then mark branch tag zero before any architectural write | Integer allocation ports hold p32, p33 and p34. The speculative map checkpoint holds the initial map. |
| Wrong path | Dispatch an ALU payload on lane one with branch mask 1, associate it with ADDI x1,x0,7 | The port is ready. Bank zero issues the masked operation. The accepting ALU receives the two operand tags and destination p32. The physical write is enabled at p32. |
| Redirect | Request the stored checkpoint, with no simultaneous allocation | The recovered map selects the original x1. The wrong-path data is still in storage. The next spare is p35. For this run the selected branch allocation mask and pending allocation mask clear. |
| Survivors | Two ADDI x1,x1,1 words in the image | Both committed results agree with the Sail execution. The physical register reads agree with the seven-clock [Rocket witness](Recovery.md) for any two discarded Rocket words. |

`Issue.afterRecovery` reads the actual scheduler-selected write from
`issuedWindow`. Its proof uses `Issue.reached` to relate that port to the
one consumed by the general speculative execution proof. The schedule
chooses dispatch inputs, ALU acceptance, instruction identity, checkpoint
and redirect controls. It composes projections across stages. There is
no claim that a whole tile drives all those inputs in one clock or that
the misprediction itself was inevitable.

## Arbitrary discarded words

1. [FreeList](FreeList.lean) feeds back the two 100-bit allocation
   bitmaps, 16 branch masks, three valid and selected pairs and three
   delayed return pairs. The [port list](../../tests/sail_freelist.py)
   specifies every current field and next-state output. Reset starts
   from arbitrary bits. Without ROB returns, despeculation, rollback or
   an intervening redirect, `safe` keeps the low 32 free bits zero and
   every valid output in p32 through p99. `held` proves that port zero
   retains a valid allocation across the final redirect without requests.
2. [Speculation](Speculation.lean) starts from the identity map and an
   arbitrary initial architectural file with x0 equal to zero. For each
   attempt the projection allocates on port zero if a tag is available
   and the destination is nonzero. Otherwise it skips the write.
   `address` shows that the write address equals the supplied spare.
   `untouched` inducts over the attempts and proves that p0 through p31
   still contain the initial values. No legality test is needed for a
   discarded word.
3. Each attempt also samples all three translated ROB architectural
   valid signals. The supplied head at index zero has a valid busy
   first bank. The other banks and observation data can vary at every
   attempt. `silent` proves the filtered list of these observations is
   empty. The theorem requires that head condition throughout the window.
4. `aligned` uses [checkpoint recovery](Checkpoint.md) to restore the
   map and derives a spare distinct from every restored tag. A valid
   grant is required immediately before the redirect. `refines` then
   proves the order sequence of the combined observations, a successful
   Sail run on the image and agreement of final architectural reads.
   Subsequent instructions use the [serial BOOM schedule](BoomOperands.md)
   with a rotating spare. Full allocator feedback ends at the redirect.

## Matching the two cores

`Reach.Recovery.files` derives the surviving list from the Rocket WB
pulses. The [Rocket proof](Recovery.md) supplies operand and retirement
provenance, including redirects and replay. BOOM runs that list after
its own wrong-path window. Determinism of the same Sail run connects
the register files. The theorem assumes the surviving words and PCs
match the image and the 28-operation `Mixed.legal` predicate. It does
not derive independently matching fetch streams.

The [issue queue](Issue.md) has separate symbolic arbitration proofs and
a reachable reversed completion example. Extending the results to the
entire ISA requires an inductive relation over all reachable pipeline,
allocator, scheduler, ROB and memory states, including late writes,
overlapping speculation and tag reuse. Fetch, prediction, exceptions,
privilege changes, memory effects and eventual progress remain open.
