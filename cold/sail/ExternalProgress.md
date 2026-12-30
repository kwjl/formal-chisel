# AXI and manager progress under external service

Run `make verify-sail`. The proofs use the generated mixed system with
eight outstanding AXI IDs. They quantify over infinite clock histories.
Only the negative example fixes the requests and the latency.

## Why unrestricted progress fails

[ExternalStall](ExternalStall.lean) constructs a concrete reset-started
memory controller and response mux, including the connections required
by `AXI.Memory.Wiring`. At clock zero the port accepts a read of
`0x80002000` with tag 5. At clock one the AXI address transfers.
The environment keeps every ready input high and never supplies R.
From clock two onward ID zero is live, the address has been sent,
the done bits are clear and the fault bit is clear.

`fixed` proves stationarity of the full controller state. `silent`
uses `memory_step` to project the actual CIRCT translation's output
for every clock. `impossible` refutes universal eventual response under
the wiring obligations alone. This is a counterexample at the generated
external memory interface. It does not establish a deadlock of a
booted tile with a responsive RAM.

## Sufficient service conditions

[ExternalProgress](ExternalProgress.lean) replaces both AXI reply
premises of the existing manager proof with conditions on the
environment. No global stall bound is required.

* **Requests.** A continuously valid AR, AW or W sees ready eventually.
  Addresses and write data can transfer independently.
* **Read responses.** The R pins are driven by the [two-beat RAM
  model](External.md). An external response slot that stays occupied
  must eventually be selected. [ExternalService](ExternalService.lean)
  proves that the AR handshake installs the requested sector in the
  slot and the controller's ID guard accepts its selected response.
  The slot stays occupied until acceptance. A second application of
  the selection rule delivers the high beat with RLAST. Neither response
  timing nor a final R transfer is an input to the proof.
* **Write acknowledgements.** An ID continuously eligible for B must
  eventually receive a B with that ID. Eligibility requires an active
  write, both the address and final data marks, and an unset done bit.
  [ExternalAck](ExternalAck.lean) starts at either transfer. With no
  subsequent B the ID stays live. Its allocation is recovered from
  the reset history. Both independent rings eventually serve that
  allocation and the marks persist. This forces eligibility and gives
  a contradiction. The argument handles IDs reused across epochs.
  The Lean elaborator reuses the generated ring proofs by narrowing
  their inputs to the single ready condition they use. The kernel
  rechecks both proof terms without the reply hypotheses.

The `rotating` theorem offers one concrete choice of external scheduler.
Ticket `k` selects ID `k mod 8`. Each ticket must eventually appear at
or after clock `k`. This allows unbounded pauses. A free-running counter
satisfies this property by `running`. On a selected turn the R bank
drives its pins and an eligible write receives its B acknowledgement.
The latter is an external device contract.

## What follows

* `response` proves eventual tagged response to every accepted cache
  command, including hits and misses. `value` adds the sector contents
  at acceptance for successful RAM reads under the existing manager
  and memory coupling.
* `progress` proves that for every starting clock and manager slot
  there is a later or equal clock when that slot is free. This uses
  the actual ring, rotating response arbiter, cache hit interlock and
  TileLink phase progress theorems. The [client obligations](../../formal/Fabric.md#assumptions-and-limits)
  still include eventual acceptance on B, invalidation and D, eventual
  E, eligible reply and collection offers, and eventual quiescence of
  competing releases of the disputed line. For one BOOM client the
  [reservation and FIFO induction](ReservationNet.md#when-can-the-manager-send-another-probe)
  derives B readiness from the two ready wires and recurring idle
  prober state. `ReservationNet.retirement` uses this result in place
  of that client's B readiness assumption.

The positive proofs need a reset-free suffix and the stated hardware
connections. They establish no general instruction admission, core
retirement, LR/SC retry progress or starvation freedom for arbitrary
software. Unrestricted whole-core reachability and memory ordering
remain separate obligations.
