# Doubleword loads and stores in Sail's byte map

Run `make verify-sail` to check these results with Lean 4.29 and the
pinned generated RV64D model. All four modules use `SailBridge.Memory`.
The claims distinguish physical RAM, virtual access, instruction bodies
and retirement. A result about physical RAM alone says nothing about
which address a tile selects.

## Physical effects and initialization

[MemoryRAM](MemoryRAM.lean) reasons over the actual `State.mem`, a partial
map from natural-number byte addresses to 8-bit values.

* `write_word` reduces Sail's `write_ram .Write_plain` through the
  concurrency interface to eight little-endian inserts. The post-state
  preserves every other field. `bytes_here` and `bytes_away` identify the
  new contents and prove that every address outside the write is unchanged.
* `read_word` runs `read_ram .Read_plain` through the generated request
  and runtime byte reads. It reconstructs the word and preserves the
  entire state if all eight bytes have the indicated values.
* `read_written` composes these actions without assuming the initial
  contents, the existence of any byte before the write, or a read result.
  At this level the runtime indexes bytes by unbounded naturals. The
  architectural proof uses aligned addresses, so the last byte of a
  doubleword still fits within the 64-bit address space.

[MemoryImage](MemoryImage.lean) gives arbitrary initial contents to
any finite list of 61-bit word indices. Duplicates are harmless.
`setup_bytes` checks the contents of every lane, including absence
outside the list. `setupRead` proves a physical read directly on this
state. For virtual execution use `seed s m keys`, which replaces just
the memory of a separately configured Sail state. `seed_ok` carries
its register relation through the initialization. The minimal
`setupState` register profile alone lacks the full platform CSR setup.

## Relating bytes to architectural words

[Memory](Memory.lean) uses two independent predicates.

| Predicate | Meaning |
| --- | --- |
| `Coherent m s` | Every present Sail byte equals the corresponding lane of `m.mem`. This is a representation relation, independent of multicore cache coherence. |
| `Initialized s k` | All eight Sail bytes at word index `k` are present. |

`base_ok` relates the address lanes and word index to the byte address.
`stored` proves the updated architectural word, the frame for other
words, preservation of initialization and full coverage of the new
word. `get_word` derives the read result from those predicates.
`agree` shows that two architectural memories related to the same Sail
state agree at every initialized word.

`preserve` takes a checked retirement effect, the starting register and
memory relations, and the access conditions. It produces the `Stage`
needed by [Sequence.retire](Execution.lean), plus the memory relation
and coverage after the register and PC update. `step` projects the
parts needed for a single retirement. Loads need initialized bytes.
Stores can initialize a word. A non-memory event preserves the map.

## Where virtual translation enters

`Access` requires an aligned doubleword operation through the event
check and size guard. Its `FlatRead` and `FlatWrite` hypotheses say
that a successful plain physical RAM call at the computed address
also supplies the result and state of Sail's virtual call. They are
explicit assumptions about routing and side effects, quantified over
results and post-states. The physical word value and updated map follow
from the byte proofs.

[MemoryAddress](MemoryAddress.lean) proves this reduction from a lower
boundary. Under the machine-mode profile and zero `mstatus`, `source`
checks the real Sail source register read, addition of the sign-extended
immediate, and pointer-mask transformation. `access` derives `Access`
from `Plain`, whose platform conditions `AddrRead` and `AddrWrite`
start at `vmem_read_addr` and `vmem_write_addr`. For matching effective
addresses, `store_load` composes the generated SD and LD instruction
bodies. It identifies the store's exact physical post-state and the
destination register update, including x0. This result concerns the
instruction bodies before PC advancement.

The platform must still justify these virtual-address conditions,
including translation, permissions, successful completion, absence
of MMIO and absence of other platform side effects. The word proof
covers ordinary aligned LD and SD. It does not establish subword or
misaligned access, faults, atomics, concurrency, or the origin of a
retired event in an arbitrary whole-tile pipeline.


## Related results for the simulated tiles

[Clock replay](ClockReplay.md) handles all four aligned scalar widths
using [physical RAM](ByteRAM.lean), [byte updates](ByteMerge.lean) and
[prefix execution](ScalarExecution.lean). The clock theorems specialize
to the eight simulations. The mixed schedule induction still uses LD and SD
at the memory boundary. See the separate [BOOM queue](QueueRTL.md) and
[Rocket pipeline](PipeRTL.md) results for the translated RTL rules and
the assumptions needed to apply them.
