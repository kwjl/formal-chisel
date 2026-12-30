# BOOM cache hits after overlapping scalar stores

Run `make verify-sail` to check the `SailBridge.BoomFresh` theorems.
[The view bindings](../../tests/sail_boom_fresh.py) import the linked
mixed product's `BoomTile.sv` through CIRCT, with [passive observation
wires](BoomFreshProbe.sv). The proofs also use the translated `Data`,
`Permission` and `Load` modules from the same product, plus the
[load queue](QueueRTL.md).

## What the theorem says

`fromHistory` in [BoomFreshQueue](BoomFreshQueue.lean) follows one
resident 64-bit word in any of eight ways, any of 256 SRAM rows and
either half of the 128-bit beat. Starting at an accepted refill, take an
arbitrary finite list of pipeline steps, ending in a returning aligned
integer load from that word. Scalar accesses can independently be 1, 2,
4 or 8 bytes. Under the conditions below the theorem proves all of the
following.

* The selected request was accepted by the DCache arbiters and read the
  correct SRAM row.
* Every enabled scalar store executes a generated Sail `write_ram`.
  At the end, each of the eight watched bytes agrees with the resulting
  Sail memory. This includes bytes left unchanged by partial stores.
* The generated `read_ram` returns the bytes selected from the refill
  after folding the store effects in pipeline order. No read value is a
  hypothesis. The selected LDQ entry succeeds and the LSU integer port
  delivers a response. With ordinary RAM routing, Sail's `execute_LOAD`
  commits the value on that physical response port, including extension.

## How the steps compose

[Operand and metadata proofs](BoomFresh.lean) follow the replicated LSU
store payload through the tile connection and S1/S2 registrations.
The S3 ALU merges the enabled bytes into the forwarded old operand.
`crossed` checks an altered tile with payload bit 8 inverted. An SB of 1
at byte offset one would instead store 0 there. `unique` starts with the
metadata reset sweep and MSHR install, then follows competing MSHR and
probe writes through their priority mux. The permitted writes can
upgrade the watched way or change other ways while preserving uniqueness.
`chooses` derives the one-hot selection from the resulting tag comparisons.

[The pipeline induction](BoomFreshTrace.lean) maintains a rolling SRAM
sample and three store ages. `fresh` identifies the S3 old operand with
the current logical contents of the word. A store on the original SRAM
read edge is visible through both the memory and S5 bypass. Applying
that same full word twice cannot affect the answer. `progress` therefore
models a new partial store as a merge into the latest word even when
successive overlapping stores have no bubbles. `writes` relates each
step to Sail's byte map. `consume` uses the queue's actual arbitration
and integer data logic.

## Remaining obligations

The interval begins with an empty store pipeline and a refill whose
watched bytes agree with initial Sail RAM. The data before that refill
is arbitrary. A conflicting accepted refill of that physical sector ends
the interval. The metadata histories are local witnesses at the relevant
samples. They need to be tied to one continuous whole-tile execution and
the same refill epoch. The theorem requires a low 32-bit watched address,
ordinary tag lookup for stores in that set, aligned ordinary scalar stores
and a final ordinary load hit. It assumes that the S2 operations identify
the accepted queue operands and that their execution order is the order
to simulate. It does not derive program order, kill behavior, refill data
or replacement policy from all core clocks.

The response connection, load classification, low-five-bit LDQ ownership,
integer selection and absence of a kill are premises at the queue cut.
The virtual routing condition `Maps` equates the effects of the Sail
virtual action and a plain physical action for any data and post-state.
Neither address translation nor whole-system freshness under competing
harts follows from this single residency argument. Replays of the watched
set, exceptions, atomics, speculative cancellation and retirement remain
separate proof obligations.
