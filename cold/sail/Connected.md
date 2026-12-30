# Rocket redirect delivery and instruction order

Run `make verify-sail` at the repository root. The namespace is
`SailBridge.Connected`. [The CIRCT bindings](../../tests/sail_connected.py)
produce `build/rvfi/ConnectedViews.lean` from the mixed product's
`RocketTile.sv` and the [observation harness](ConnectedProbe.sv).

## Request path

[Connected](Connected.lean) checks three slices from the same tile.
`request` uses the actual core's redirect priority network, including
the exception and return vector, nack, replay, flush and RoCC controls.
`link` follows both request signals through the instantiated tile. The
third view follows the frontend PC mux into the next value of `s1_pc`.
The `priority` theorem proves the address actually captured for a MEM
redirect when WB allows it, and the higher-priority return and nack
cases. The receiver observes an aligned address even with arbitrary
predictor and replay candidates. `crossed` proves a counterexample
after changing bit two on the real connection. The frontend then
captures `0x80000000` instead of `0x80000004` for that request.

The proof composes these views with the translated MEM comparator,
ALU, register file, and pipeline transitions from
[Recovery](Recovery.md). The physical and logical clocks coincide
inside these projections. `motion` and `preserve` handle arbitrary ID
stalls and MEM redirects in the ordinary integer profile. `resolvePC`
proves that if the comparator accepts the speculation, the next address
is PC+4. A live EX token takes precedence over the instruction buffer
address. If EX is empty, suppressing the redirect requires a matching
presented address. Otherwise a wrong-path EX instruction and any ID
word are canceled. `step` proves the next address in all of these cases.

## From fetch requests to Sail

[ConnectedTrace](ConnectedTrace.lean) tracks the oldest unconsumed
address. Its `debt` value records a redirect captured at S1 or a
presented but stalled fetch. It holds across idle edges. A live MEM
instruction takes precedence, followed by EX. With neither token, the
next presented address must satisfy that outstanding request. This is
the remaining frontend delivery condition.

`active` derives retirement one clock after a valid MEM token.
`sourcePC` identifies the surviving decode and its address.
`fetched` iterates the address invariant to derive
`Recovery.imageOK` for any prefix. The caller supplies no list of
retiring PCs or schedule of cancellations. `refines` runs the generated
Sail decoder and execution actions for the resulting retirement count.
All 32 physical register observations agree with the architectural
image at the end of each prefix.

The `Example` section discharges the input conditions on a concrete
stream with arbitrary initial register data, stale operand latches,
predictor candidates and a symbolic discarded ID instruction. At
clock 1 a speculative ADDI targeting x2 enters EX at PC
`0x80001000`. At clock 2 the MEM comparison detects the mismatch
and the frontend captures `0x80000004`. The request is delivered at
clock 3. Retirement occurs at clocks 3 and 6. No wrong-path write to
x2 survives. `Example.two` derives both generated Sail steps and the
final register agreement.

## Limits

* The initial pipeline is empty with normal control. The initial
  address must be even. A sequential increment may not cross the
  signed 40-bit address boundary. The proof excludes the two even
  MEM addresses just before that discontinuity.
* The integer profile excludes traps, compressed instructions,
  branches, fences, long-latency writes and integer memory responses.
  ID stalls, bubbles, wrong predictions and frontend response timing
  remain symbolic. Retry and fault controls are clear in the induction.
  The request priority theorem itself permits them.
* Accepted instructions, including those later squashed from EX,
  must match immutable instruction memory at their presented PC and
  belong to the supported integer subset. An ID word killed before
  acceptance need not satisfy those checks. The assignment of ordinary
  side controls, the path from frontend S1 through the instruction
  cache and buffer to decode, and eventual delivery remain obligations.
  The proof makes no claim about a precise trap or speculative side
  effects outside the projected register and control state.
