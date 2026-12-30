# Atomic instructions at a global memory cut

Run `make verify-sail`. The bridge uses the pinned Lean RV64D model.
Its atomic instruction theorems cover naturally aligned 32-bit and
64-bit memory operations with arbitrary register indices and both
ordering bits. The register and memory contexts must satisfy the
conditions below. The concrete retirements use a smaller set of
instruction words.

## AMO execution

[SailAtom](SailAtom.lean) supplies the executable update in
[AtomOrder](AtomOrder.lean). It supports AMOADD, AMOSWAP, AMOAND,
AMOOR, AMOXOR, AMOMIN, AMOMAX, AMOMINU and AMOMAXU.
The five-bit selector maps all other values to the excluded AMOCAS
case. The guard must be checked before using the total function.
The `codes` theorem in [AtomExamples](AtomExamples.lean) checks all
accepted selectors against the generated Sail encoder.

For an AMO at one position in a global order, [AtomRAM](AtomRAM.lean)
builds the Sail memory reached after the preceding operations. Its
`amo` theorem uses the old value from that memory and the updated
memory at the very next cut. There is no intervening memory position
between the read and write.

[SailAtomISA](SailAtomISA.lean) connects these two cuts to
`execute_AMO`. The `rmw` theorem proves agreement on the actual
store payload, including the conversion between the two bit-vector
width expressions used by Sail. `executeAMO` unfolds the generated
instruction and uses this equality for the write. Lean checks the
effective address, source read, arithmetic and old value returned to
the destination. Word operations truncate the inputs to 32 bits,
update just four bytes and sign-extend the old word to XLEN. The
destination register uses Sail's `wX_bits`, including x0 behavior.

## Reservations and address translation

[SailAtomPort](SailAtomPort.lean) derives the zero-offset address and
the machine-mode pointer transform. It also proves that a physical
Sail RAM read or write used in the global witness supplies the same
byte operation for the generated reserved or conditional access kind.
This fact concerns the sequential byte map. The global order and
reservation monitor have their own proofs.

[SailAtomLR](SailAtomLR.lean) unfolds the generated `execute_LOADRES`
and `execute_STORECON`. A successful SC writes the source bytes and
returns zero. A failed SC returns one and retains the previous memory.
The physical write in the failure proof computes the hypothetical
successful state. The generated instruction discards that state.
Both SC outcomes call the external cancellation hook.

[SailAtomRoute](SailAtomRoute.lean) gives sufficient conditions for
the virtual-memory ports used in those instruction proofs.

* `mapped` derives Sail alignment and the single-page split from the
  checked bit-vector alignment and supported width. `flat` derives
  bare physical translation for ordinary data under the machine
  profile with zero mstatus. `atomicFlat` specializes this result to
  the AMO path.
* `lrPort` follows a reserved physical read through generated virtual
  memory and the call to `load_reservation`. `scPort` follows a
  successful physical access check on a reservation miss or the
  conditional write path on a match. The match input must agree with
  the separately computed reservation at this cut.

The pinned model declares `load_reservation`, `match_reservation`
and `cancel_reservation` externally in `RiscvExtras.lean`. In particular,
`match_reservation` takes only a physical address and returns a Boolean.
It has no hart or state argument. A single fixed interpretation cannot
change its answer for the same address over time. These are **pointwise
instruction theorems**. They do not instantiate one stateful reservation
implementation in the generated Sail model across a run. The global
[paired LR/SC proof](AtomPair.lean) computes reservation history without
the Sail hooks. The port conditions describe when an instruction at
a particular cut agrees with that history.

## Supplying reservation history to the generated SC

[SailHooks](SailHooks.lean) exposes the match function as a parameter
of the generated address check, virtual write, SC action and dispatcher.
The Lean elaborator replaces the named call in each definition and fails
if the call disappears. The kernel checks all four definitions.
`SailAtom.restore` proves by definitional equality that passing the
original hook restores each original function.

[AtomStateful](AtomStateful.lean) instantiates that parameter anew at
each SC.D in an [accepted history](AtomOrder.md). Its response uses the
issuing hart, address and preceding events. The probe is constant within
one instruction. The decoded base register, zero offset and bare
translation fix the physical address for this lookup. `stateful` proves
the result register and successor RAM without assuming the answer to
`match_reservation`. `consumed` rules out using the old reservation again
even after failure. The `SCBus` premises still cover machine state,
operands, the physical memory port and cancellation. This explains
different outcomes at the same address using a parameterized dispatcher.
It does not change the upstream external declaration.

A second [instantiation](AtomScheduleSail.lean) uses the hardware
counter and reserved line at an issuing edge. It proves the generated
SC action for either width under the [controller schedule
conditions](AtomOrder.md#from-a-sequence-of-controller-clocks-to-a-global-order).
Early expiration can fail an SC even if the preceding memory events
alone would allow success.

## Dispatch, examples and limits

[SailAtomDecode](SailAtomDecode.lean) checks the complete generated
`ext_decode` and `execute` path for the three atomic words below.
The generated extension check needs `misa.A` in addition to the
existing machine-mode profile. The [trace dispatcher](AtomDispatch.lean)
passes in the per-hart register context and the memory from that cut.

| Word | Operation |
| --- | --- |
| `0x00b2b62f` | `amoadd.d x12, x11, (x5)` |
| `0x1002b62f` | `lr.d x12, (x5)` |
| `0x18b2b62f` | `sc.d x12, x11, (x5)` |

[AtomExamples](AtomExamples.lean) uses kernel reduction for positive
and negative checks. Each AMO runs at both widths with a subsequent
reader on a different hart. Cases include overflow, stale data, a
wrong upper half, preservation of neighboring bytes, overlapping
equal-value swaps, an overwritten reservation, a previous failed SC
and a successful pair with an intervening disjoint AMO. The symbolic
AMO arithmetic proof also uses Lean's bit-vector decision procedure.

The remaining conditions include register provenance, machine
profile, successful ordinary RAM routing through physical protection
and memory attributes, and the external reservation interface.
The symbolic execution functions support both widths and all nine
AMOs. The three concrete decoder words and these finite examples
do not establish that every BOOM or Rocket execution meets the
conditions, or that every extension and ordering mode executes
correctly on the generated tiles.
