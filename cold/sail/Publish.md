# BOOM publication from private stores to a rival load

Run `make verify-sail`. [Publish](Publish.lean) and [PublishBus](PublishBus.lean)
use the mixed product's CIRCT-derived SRAM, permission, store, writeback,
probe, C arbiter, FIFO, manager and refill equations. They import the
product's `Writeback` and `Eviction` modules in addition to the earlier
[concurrent grant](Concurrent.md) dependencies. The only new product
imports are prefixed with `BR` by the same [binding helper](../../tests/sail_boom_refill.py).

The proof watches one naturally aligned 64-bit word within a 128-bit
sector of an arbitrary 64-byte line. The two private caches may select
different ways. Both acquisitions refer to the same address. The
controller histories have no fixed clock or stall bound.

## How the data travels

1. `handoff` starts from a successful AcquireBlock refill. The
   [external device](External.md) and [refill](BoomRefill.md) theorems
   supply the first serialized memory issue, selected bytes and actual
   SRAM installation. That installation initializes a resident interval
   of ordinary scalar stores. Lean executes the corresponding generated
   Sail `write_ram` actions, including writes to other words.
2. The private [store pipeline](BoomFresh.md) and writeback engine use
   one SRAM history. `History.shared` proves agreement by induction.
   The write pins are taken from S3 on every clock. `History.sampled`
   includes a simultaneous S3 write on the synchronous read edge.
   A later store cannot retroactively change the captured beat.
3. Given the first invalidation attempt of a dirty probe, `sent` derives
   four accepted ProbeAckData beats and locates the selected beat. The
   product's `Eviction.dirty_response` supplies the issued read, the
   two-cycle capture delay and the C payload. `Source.current` and
   `Source.bytes` relate this payload to the masked stores and to the
   private Sail memory at the derived sample. The additional theorem
   `Source.complete` extends that result through the invalidation attempt
   if subsequent accesses to this word are invalid, blocked or nacked.
4. `receiveC` follows a packet with a ghost local launch time through
   both FIFO stages. The destination slot sees the source's actual
   address, size, opcode and data. For a continuation beat, the input
   contract identifies the partially collected write and beat index.
5. When that C acceptance precedes a successful D transfer on a
   different manager slot, `releaseFirst` derives that the rival's
   memory issue is later than the C acceptance. An already issuing
   read cannot return to the probe phase in the same live slot.
   `drain` uses same-line exclusion and the dirty payload register's
   transition to prove a full-sector shared write strictly between C
   acceptance and that issue. This argument needs no fairness or
   assumed waiting schedule. It does not guarantee eventual delivery.
6. `Published.privateBytes` equates all eight watched bytes of the
   private Sail state with shared Sail memory immediately after that
   write. `Published.change` identifies each lane's intervening last
   writer, including a write of the same value, or preserves the
   published byte. `Published.visible` proves the receiving word equals
   the source word if no intervening write touched those eight lanes.
   Stores to the adjacent half-sector are allowed. `Published.load`
   composes those results with the receiving cache's own private store
   sequence, a queue hit, generated Sail `read_ram`, and, under
   `BoomFresh.Maps`, the generated `execute_LOAD` result.

## Proof boundaries

* The private interval starts at a refill with an empty store pipeline.
  The caller supplies BOOM's resident tag history, normal store controls,
  alignment, conflict exclusions and the correspondence between that
  refill and the selected probe interval. The proof starts the probe
  controller at a dirty lookup for the watched way, with the writeback
  engine idle and the C arbiter locked according to its invariant.
  The stronger result through invalidation requires the local
  `Sealed` condition. These are separate hardware reachability obligations.
* `CPort` relates FIFO launches to the local output pins at the specified
  clock offset. The caller identifies receipt of the selected beat on the
  manager pins, a distinct source hart, the ingress control and a
  distinct slot before the rival D transfer. The theorem derives the
  stored data, serialized issue order and matching memory images. It
  does not derive every inter-module connection from a single netlist.
* Both private paths quantify over the BOOM projection. The mixed
  verification product supplies one BOOM implementation and the
  shared manager. The separate [two-BOOM replay](Concurrent.md#replay-with-two-real-boom-tiles)
  exercises two actual instances on synchronous command RAM.
* These results relate accepted ordinary stores and loads in a specified
  address interval. Instruction retirement, publication of every
  architectural store, MMIO, faults, unsupported request types and a
  global RVWMO order over all cores still need additional proofs.
