# A global memory order for two BOOM harts

Run `make verify-sail`. The [two-hart test](../../tests/boom_competing.sv)
runs the generated Large BOOM v4 tiles against a shared manager and
command RAM. Both harts update two conflicting lines. Lean checks a
single global order for all 42 ordinary memory operations observed
before the test stops. A store can retire before another hart can see it.

For the extension to AMOs and LR/SC see the [global atomic
order](AtomOrder.md). It checks four additional executions, including
both mixed BOOM and Rocket arrangements.

For example, hart 1 retires a store of 6 at clock 624. Hart 0 reads 5
nine times between clocks 651 and 683. The next primary-line dirty
transfer from hart 1 begins at clock 743. Sorting by retirement clock
would make the nine reads stale. The proof checks that this merge fails
and constructs a different order that explains every byte.

## What Lean checks

The [RVWMO specification](https://docs.riscv.org/reference/isa/v20250508/unpriv/rvwmo.html)
requires a global memory order consistent with preserved program order,
a per-byte load value rule, atomicity for qualifying LR/SC pairs and
progress. Here the events are finite, naturally aligned, ordinary
scalar loads and stores to regular memory. There are no LR/SC pairs.
A finite order cannot establish forward progress of an infinite run.

* [RVWMO](RVWMO.lean) represents an event by hart, program rank, clock,
  physical address, width, direction and data. For a cut at any load,
  a store is eligible if it precedes the load in global order **or** in
  the same hart's program order. `Candidate` describes the last eligible
  store covering one byte. It identifies the write, rules out a later
  eligible write and specifies the byte. If no write covers that byte,
  the value comes from the supplied initial RAM. Separate bytes of one
  load may come from different writes.
* `accept` requires that every same-hart pair respects program order. This
  suffices for any preserved subset of program order, including all
  fences in this test. The list can interleave harts arbitrarily.
  [RVWMORam](RVWMORam.lean) proves `certify` for every successful check.
  It installs just the touched bytes into an arbitrary Sail state,
  then runs the generated `write_ram` and `read_ram` actions sequentially
  in the proposed order. The proof identifies the resulting memory.
* [RVWMOBuffer](RVWMOBuffer.lean) also admits a plain store followed by
  a younger load in program order appearing in reverse in memory order.
  The caller must separate ordering fences into distinct epochs. No
  other reversal is accepted. `reordered` and `distinct` prove these
  restrictions for every cut. `loadValue` includes same-hart pending
  stores in global order after the shared prefix. `read` derives the
  corresponding Sail RAM read without publishing this private view.
  `stronger` proves any strict witness works for every choice of epochs.
* The kernel checks the example where two harts each store 1 then read
  0 from the other's address. This order passes the buffered test,
  fails with separating fences and fails the strict test. Another
  example forwards a local byte over a remote word. A stale byte or
  forwarding from a different hart fails.

These are sufficient checks for the indicated classes. Rejection of one
candidate does not rule out a different order or a more general RVWMO
execution. The buffered example exercises a relaxation outside the
strict test. The two-hart RTL run admits the stronger strict order.

## From RTL retirements to Sail

The [observer](../rvfi/pair.svh) instantiates the same [BOOM tap](../rvfi/boom.svh)
for each tile, with its own ROB allocations, physical writes, queue
indices and `RVFIOrder` counter. It records FENCE even though the STQ
entry has no store data. The files below live under
`build/rvfi/regression/boom/`.

| File | Recorded data |
| --- | --- |
| `hart0.rvfi` and `hart1.rvfi` | Decimal clock, rank, PC, instruction, destination, result, load flag, store flag, address, size code, store data |
| `Competing.pins` | [Slot, C, memory command and D transfers](Concurrent.md#replay-with-two-real-boom-tiles) on the same clocks |

[RVWMOLitmus](RVWMOLitmus.lean) checks 66 and 54 contiguous ranks,
including the startup code. It accepts only the expected instruction
words and recognizes hart 0's single MMIO completion store separately.
It tracks register destinations and checks the latest local x5 or x6
for each RAM address and x11 for each store. It checks the complete
sign-extended x11 result for each LW. This leaves 26 LW and 16 SW on
`0x80002000` and `0x80003000`. Both lines start at zero.

The order key uses retirement clocks for loads. Both stores of a turn
use the next first C beat of that hart's primary line. Ties use hart
then rank. Each store needs such a later beat. No load data enters the
sort key. This choice witnesses an order for the test, without fixing
the linearization point of arbitrary stores to C traffic.

The generated [Lean check](../../tests/sail_refinement.py) includes the
following results in `build/rvfi/GeneratedCheck.lean`.

| Theorem | Result |
| --- | --- |
| `pairGrants` | The bus checker follows 60 dirty beats and checks 84 returned beats against matching memory reads. |
| `pairOrder` | The concrete audit succeeds. It checks 15 dirty line transfers, eight on the primary line and seven on the alias. |
| `pairMemory` | The witness permutes exactly the collected operations, satisfies the strict check and all fence epochs, and runs on shared Sail RAM. Each first C beat equals the latest earlier local store to that line. At cutoff, exactly one store lacks a later matching line transfer, hart 1's alias store of 8. |
| `pairISA` | [RVWMOISA](RVWMOISA.lean) uses each prefix of that same order for the issuing hart's Sail memory. Given its register inputs, machine profile, zero mstatus and flat address routing, the generated `execute_LOAD` commits the observed x11 or `execute_STORE` succeeds with the proved memory update. |
| `pairDecoded` | [RVWMODecode](RVWMODecode.lean) proves the generated `ext_decode` and `execute` actions for the instruction bits checked in the retirement log. The result is the same complete register commit or shared-memory update. |

Negative checks change a return beat, remove a clock, substitute LWU
for LW, corrupt the low or high half of a retired result, change a
store operand and change the producer of the alias base while
preserving bus traffic.

## Limits

The observer, simulation and native decision procedures are trusted.
The pairing is a finite check of this workload. The two-hart log is
separate from the ten single-hart Sail simulator runs. The memory
instruction theorem takes a per-hart Sail register context at each cut.
It does not step the other instructions, prove their control flow and
register updates, or derive that context from arbitrary execution.
The symbolic [dirty publication proof](Publish.md) follows data through
the private and shared controllers under explicit connection and
residency hypotheses. This trace does not instantiate every hypothesis.

Open obligations include deriving a witness for every reachable BOOM
and Rocket schedule, all preserved program order rules and interactions
with atomic operations, dependencies, overlapping accesses, address
translation, devices and infinite executions. The full machine and ISA
refinement problem remains open.
