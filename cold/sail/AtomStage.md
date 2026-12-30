# Private DCache control and probe exclusion

`tests/sail_atom_stage.py` selects pins on the mixed product's
`BoomNonBlockingDCache` and `Rocket_DCache`. It creates observation ports
and passes their cones to the generic CIRCT translator used by
`AtomCounter`. The resulting `AtomStageViews.lean` includes the B-channel
ready outputs, stage-two command handling, response-valid and all 64
response bits. The BOOM latch view also reads three next-state equations
with the same previous-cycle nack input. `AtomStage.stage` composes those
outputs with the counter cut on a common address, command and state.

## What Lean checks

* `coherentCuts` establishes the hit/miss consistency required by the
  counter. `decoder` proves the consume signal on an accepted access and
  both directions of the LR and SC command tests (6 and 7).
* `result` proves valid and the full SC word, including all upper bits,
  for arbitrary RAM data. BOOM needs a hit routed for a reply.
* `blocks` proves B ready is low while the reservation is live, regardless
  of probe address. `expired` inducts over any number of local clock
  transitions beginning with B ready and containing no accepted LR.
  `window` rules out that history at a successful SC. In particular, B
  cannot handshake strictly after the last accepted LR through the
  successful SC. An LR on the B-ready edge itself can begin a new window.
* `observe` takes address, size, command and response from stage two. A
  ticket supplies hart, rank, time and source operand. `connected` derives
  the legal, acquire, consume and result fields of `AtomSchedule.Link`.
  `stall` and `admission` extend an online path. The latter also gives
  its global order check and the LR pairing for a successful SC.

## Boundaries

These are local bit-vector and conditional schedule results. The extracted
cones stop at registers and specified internal wires. The caller still
needs a valid ticket assignment, one serialized accepted access per
issuing edge, the ordinary command profile and a fixed LR/SC address and size
per hart and line. Mapping AMO commands to operations is a specification
table. Operand provenance, the AMO write datapath, rank, event shape,
alignment and read freshness need separate proofs.

B-ready exclusion alone cannot establish ownership. A probe accepted
earlier may be in flight. The [BOOM reservation proof](ReservationNet.md) discharges
`Edge.shared` and `Edge.exclusive` under explicit probe, tag and
fabric connections. Connecting every
retired instruction to these events under arbitrary speculation,
backpressure and simultaneous accesses also remains open.

The axiom audit exposes Lean's native `bv_decide` certificate checks,
as in `AtomCounter`. The RTL translation and the choice of cut pins are
part of the trusted boundary.
