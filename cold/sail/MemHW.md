# BOOM and Rocket memory datapaths

Run `make verify-sail` to derive `build/rvfi/MemHWViews.lean` from the
mixed product using [the bindings](../../tests/sail_mem_hw.py). The
[Lean proof](MemHW.lean) constructs RVFI observations for every LD or
SD encoding and proves `Sequence.matchesEffect` from the hardware
functions. The base and effective address must both fit in the low
38 bits and the effective address must be aligned to eight bytes.

* BOOM uses the decoded packed immediate and the memory unit's next
  immediate register to compute the address. Both store data units
  must translate identically. The S2 to S3 register transfer and the
  store ALU produce a full byte mask, two copies of the word and the
  correct bank enable from address bit three.
* Rocket uses decode through the EX control registers and the integer
  adder. The EX to MEM store operand capture, integer store selector,
  DCache pending store buffer and store ALU preserve the word and full
  mask. The probe exposes the stage-one nack wire to model acceptance.
* Load observations use the selected word through the BOOM response
  format or Rocket's low and high read latches. The Rocket response
  and bypass agree. The projection supplies the selected word to
  `loadEventFrom`. The specialized `loadEvent` reads the reference
  memory at the effective address.

The tests cross the data halves in one BOOM store unit and require
the replica check to reject it. `crossedBase` proves that using rs2
instead of rs1 at Rocket's adder changes the address for a concrete SD.

These projections supply architectural operands, normal decode and
capture controls, the BOOM immediate-file response, an accepted
store and corresponding cache-stage metadata. They do not prove
fetch, issue order, queue ownership, translation, load freshness,
store visibility or retirement. [Memory.lean](Memory.lean) separately
relates matched architectural effects to the generated Sail byte map.
