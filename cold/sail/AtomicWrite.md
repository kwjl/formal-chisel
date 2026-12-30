# From an AMO hit to the physical update

Run `make verify-sail`. The [view selector](../../tests/sail_atomic_write.py)
sends the mixed product's cache modules to the generic CIRCT translator.
The BOOM ALU and SRAM functions already come from the checked
[private data proof](../../formal/Data.lean.in). The selector adds the
BOOM S3 capture and Rocket request, pending-store and ALU cones.
The proof shares the response path and command table with
[AtomStage](AtomStage.md).

## Arithmetic and byte placement

[AtomicWrite](AtomicWrite.lean) quantifies over every aligned AMO.W
and AMO.D input, including both word positions in a doubleword. The
`commands` and `matching` lemmas enumerate the AMO encodings used by
the [memory event](AtomOrder.md). The `sail` theorem identifies their
updates with [SailAtom.amo](SailAtom.lean). This is the same operation
used in [the generated execute_AMO proof](AtomRAM.lean). It covers
SWAP, ADD, XOR, OR, AND, MIN, MAX, MINU and MAXU.

* `same` equates the two translated ALU paths including BOOM mask
  formation. `active` separates the selected subword update from the
  rest of the old doubleword. In particular an upper-word add cannot
  receive a carry from the lower word.
* `oldData` derives the actual returned data from aligned cache inputs
  and the extension pin. `lanes` requires agreement with the source
  operand only on selected bytes. `event` and `data` connect this to
  the update used by the order checker. This arithmetic is independent
  of the unselected input bytes. Architectural AMO.W readback still
  requires the signed extension setting.

## Capturing the result

[AtomicWritePath](AtomicWritePath.lean) follows the parent registers.

* BOOM `starts` derives S3 valid and all five data and control fields
  from a routed hit accepted by the cache. `bankStep` uses the physical
  SRAM update for any selected way. It proves that the addressed
  doubleword receives the merged update, the other doubleword stays
  unchanged and the concurrent refill is backpressured. The input to
  the AMO may come from bypass and differ from the old SRAM contents.
* Rocket `physical` proves that a valid, un-nacked S1 request without an
  uncached override retains its command, size, sign and page offset in
  S2. `captured` follows S1 into the first pending-store register.
  `pending` composes that capture, the ALU and the second pending-store
  update for the matching S2 hit. It proves the address, mask and all
  eight byte registers. The second entry must be empty without a drain
  or occupied and draining on that edge.

## Remaining obligations

An AMO event here starts at accepted cache pins. Its register operand
must already be positioned on the selected bytes. The proof still
needs a mapping from the retiring instruction to those pins, correct
selection of the old doubleword and tag way, and the shared history
of other harts. For Rocket the request correspondence and the eventual
drain to the data array are separate obligations. These local results
do not imply the [global transfer rules](ReservationNet.md) for an
arbitrary speculative schedule or establish AMO progress.
