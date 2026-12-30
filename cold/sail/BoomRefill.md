# Fresh BOOM sectors from the shared manager

Run `make verify-sail` to check the proof on the linked mixed product.
The theorem [fromAcquire](BoomRefillPath.lean) connects a successful
128-bit D transfer to [a later resident load](BoomFresh.md). The load
may use any aligned scalar width. Each of the 16 bytes captured by the
refill arbiter comes from the last covering shared write before the
sector read, or from initial RAM if that byte has never been written.
The load also reflects subsequent ordinary stores in its private
residency interval.

## Which moment supplies the bytes

For a selected sector and manager slot the proof recovers these events.

| Clock | Event |
| --- | --- |
| `a` | Last fresh allocation of the slot before the observed transfer |
| `t` | Shared read command for this sector |
| `n` | First matching response after that command |
| `d` | Successful D handshake with the selected beat |
| `received` | Beat leaves the two FIFO stages |

The order is `a < t < n < d` and `d + 2 ≤ received`. The data snapshot
is taken at `t`, even when the response is delayed. This allows unrelated
traffic from other clients and arbitrary stalls. No fairness premise
or limit on the time between these events is required. This is a
safety result for observed transfers. It does not guarantee a reply.

[The manager proof](BoomRefillBus.lean) starts with the translated
scheduler and the actual D handshake. `epoch` derives the allocating
edge and a continuous non-free interval from reset. `once` and
`notEarlier` exclude an earlier emission of the same buffered beat
inside that interval. `observed` traces this transfer back to the
sector command. A hit in the shared cache replies on the following
edge. On a miss, `first` uses the held AXI ID and the manager tag
to exclude another transaction as the source of the response. If
the ID had been released earlier, the waiting slot would already
have received its first matching reply.

[The memory proof](BoomRefill.lean) treats an accepted masked
write as a sequence of generated Sail `write_ram` byte actions
in increasing lane order. `serialized` proves their execution,
`mirror` tracks the watched sector for an arbitrary number of
commands, and `latest` identifies the last writer separately for
each byte. Other sectors may change freely. `seeded` constructs a
suitable initial state from an arbitrary initial sector. The bytes
of the returned sector are never supplied as the initial condition.

[The receiving proof](BoomRefillPath.lean) uses a packet carrying
the manager slot and ghost issue information through the FIFO
model. The packet records the D handshake time. `receive` recovers
the launch pins and payload. `arbitrate` uses the translated MSHR
counter, four-beat line buffer and competing refill arbiters to
prove the value, row and way at the data bank write. It excludes
an S3 conflict on that edge. `fromManager` then supplies the Sail
byte agreement previously required by `BoomFresh.fromHistory`.
`fromAcquire` continues through the SRAM pipeline, store bypasses,
ordinary stores and the load queue to Sail's generated load action.

## Rechecking the hardware definitions

[The import helper](../../tests/sail_boom_refill.py) takes the dependency
closure of the product's `Coherence`, `Transit`, `Refill`, `Global` and
`Eviction` modules. The latter includes `Writeback` for the
[dirty publication proof](Publish.md).
The normal product checks run with Lean 4.19. The Sail suite rechecks
the same declarations on Lean 4.29. It prefixes the module file names
and import paths with `BR` to distinguish the product's AXI `Memory`
from the Sail proof module of the same name. The declarations retain
their namespaces and bodies. The field name `meta` is quoted for the
new parser in `Hazard` and `ProbeClock`. The helper suppresses the cross-version
lint for unused simp arguments in those product copies. `Data` is
already imported by the BOOM proofs. The suite checks the original
files against their product manifest.

## What remains external

* The platform provides aligned requests, the linked manager and
  memory trace, and a functioning AXI slave. On a successful external
  read the slave supplies the two ordered 64-bit beats for the owned
  ID from the serialized RAM image. The theorem checks matching and
  response selection inside the SoC. [External](External.md) proves the
  read contract for a modeled AXI device. [Concurrent](Concurrent.md)
  applies it to two acquisitions and a receiving load. Global
  architectural memory order remains a separate obligation.
* The last allocation must be a legal read of the watched line.
  The D FIFO launch must be wired to the specified manager output.
  The observed successful packet supplies the selected beat of the
  receiving MSHR burst. The burst, request association and final
  arbiter handshake remain interface conditions. Proving that every
  refill has this association from unrestricted whole-tile execution
  remains open.
* The read snapshot at `t` and the private store sequence are two
  parts of the serialization. The private interval inherits the
  resident-hit, metadata, queue and ordinary address-routing
  conditions of [BoomFresh](BoomFresh.md). Ownership changes,
  conflicting replacements, and private writes in other caches
  outside that interval require a separate coherence argument.
