# Fair progress of the BOOM probe and writeback path

Run `make verify-sail`. The [completion theorem](ProbeFairTail.lean)
`SailBridge.ProbeFair.complete` starts at **any manager B handshake**
for a watched BOOM client and proves that the collector accepts a
charged C beat on a strictly later clock. The collector counts a head
when its prior count is zero and opcode bit 1 is clear. When bit 0
indicates data, the next three acceptances for that client drain the
count. Exact opcode and transaction identity require separate proofs.
The theorem uses the translated prober, writeback, channel arbitration,
reservation counter and both two-entry FIFOs on each channel.

No bound is imposed on the stalls. The CPU can present arbitrary stage
two inputs to the BOOM reservation counter each clock. There is no
serialized ticket, fixed LR/SC offset, response value, retirement or
program-order assumption in `service`. The network and cache projections
must satisfy [Watch](ReservationNet.lean), the two B ready-pin equalities,
and the reset and transition equations in the linked path. The clocks
after initialization are reset-free.

## What requires service

* [Units](ProbeFairWB.lean) requires eventual paired data and metadata
  readiness for a sustained writeback read, LSU acceptance of a held
  notification, downstream C readiness for a sustained writeback beat,
  and a memory grant for an unacknowledged voluntary release waiting
  for one.
* [Resources](ProbeFair.lean) adds eventual metadata read, LSU release
  and metadata write readiness for sustained prober requests. Two
  opportunities may be intermittent. If the prober keeps retrying its
  hazard check, the MSHR and writeback hazard inputs must both allow it
  through on a check clock. If a clean reply keeps encountering an idle
  writeback unit, downstream C must be ready on such clocks arbitrarily
  late. Independent readiness pulses on disjoint clocks would not suffice.
* [FairC](ProbeFairPath.lean) requires recurring downstream readiness
  at the manager end of the C FIFOs. The collector accepts transfers
  using the same clocks as these buffers. None of these conditions
  prescribes the response clock or assumes a prober returns to idle.

## How the proof works

1. `history` proves from reset that a fill count of four still in the
   fill state has a read in flight. `draining` and `stuck` check a
   decreasing measure against the actual writeback register update.
   It counts the last two pipeline clocks, LSU notification, all four
   C beats and the optional delayed grant. A permanently busy unit
   would eventually have a constant measure and deny a held request.
2. `available` applies the same reasoning to the prober, assigning
   the metadata read, wait and hazard states a common rank. A stalled
   retry loop must revisit the hazard check. On a dirty path the
   writeback progress result supplies both request and completion
   readiness. On the clean path the C lock and arbitration equations
   expose a reply opportunity whenever writeback is idle and C is ready.
3. `unblock` proves that from any idle prober clock, the live reservation
   cannot suppress B forever. While it suppresses B, the prober stays
   idle and the count strictly decreases. `immediate` also proves that
   an unsent manager probe finds empty B FIFOs by the network's debt
   invariant, independently of service.
4. `receive` handles the one-cycle gap between the two FIFOs. Once B
   reaches the cache, `issued` follows its outstanding obligation through
   the prober and nonvoluntary writeback. If neither produced a charged
   C beat, the debt bound would prevent further B arrivals while both
   units eventually shed their obligations, a contradiction. `drain`
   inducts on the queued prefix in front of a charged beat. Arbitrary
   later arrivals cannot displace it.
5. [`service`](ProbeFairSystem.lean) connects a manager B handshake to
   the charged C head. [`nextBeat`](ProbeFairTail.lean) shows that a
   nonzero collector count must eventually decrease. If there are no
   more transfers, the next idle writeback clock must find the C FIFOs
   empty by downstream fairness. Alignment would then force the
   collector count to equal the idle writeback lock, which is zero.
   This contradicts the unchanged positive count.
6. `collected` inducts over the count. `Tail` records the very next
   acceptance for this client at each step, allowing other clients to
   interleave. A clean head gives count zero. A data head gives three
   more acceptances, ending with no slot collecting for this client.
   `parallel` instantiates the counter transition from the same
   [parallel S2 history](Parallel.md) used by the memory proof.

This proves completion of the counted transfers. It leaves response
address and payload matching and instruction retirement open. Separately,
`flow` discharges the recurring-idle premise in [the reservation
progress proof](ReservationProgress.lean). `retirement` uses the stronger
`immediate` result with [external service](ExternalProgress.md) to
prove manager slots become free. It requires no serialized bus or
CPU schedule. The remaining client contracts include matched reply
offers and competing release quiescence.
