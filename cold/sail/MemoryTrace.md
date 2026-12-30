# From speculative samples to Sail memory

Run `make verify-sail` from the repository root. The target builds the
mixed SoC, translates hardware from both tiles and checks these modules
in a fresh Lean 4.29 module directory. See [the verification guide](../../formal/Sail.md)
for the simulator, generated model and trusted components. The 64-hart
product benchmark times a separate set of 67 Lean modules.

## The comparison

[Interleave.agree](MixedSchedule.lean) compares two single-hart executions
from a common architectural image and initial state. One uses BOOM's
committed rename map and physical file. The other uses Rocket's physical
file and inverted addressing. Each picks its own finite sequence of
steps. Equal retirement counts imply equal PC, all 32 mapped register
reads and the visible contents of every word known to either execution.
Their backing RAM can differ when stores have yet to drain.

[Interleave.refines](MixedSchedule.lean) proves each side separately by
induction on its path. Each block contributes its actual retirement
count. The proof concatenates runs of the generated Sail decoder and
executor and preserves a joint invariant. Matching the two runs then
uses determinism. There is no hypothesis that their event streams,
final files, selected store order or load data agree.

The relation in [Interleave](Interleave.lean) keeps five facts at each
boundary.

1. The committed physical register reads equal the architectural file.
   BOOM also carries the invariant for unfinished jobs.
2. Sail represents the PC, next PC, registers and machine-mode profile.
3. Every present byte in Sail's map equals its byte of the architectural
   word obtained by overlaying pending stores on the backing RAM.
4. A known word has all eight bytes present. The initial list of keys
   can be empty. A retired SD makes its word known.
5. Every live tag identifies a word and its current value.

## Which schedules are covered

| Step | Choices and checks | Preserved state |
| --- | --- | --- |
| BOOM integer block | Any finite [window path](Schedule.md), including replay, suffix squash, issue of ready jobs, delayed responses and in-order retirement | The map, physical file and any remaining jobs carry into the next block. |
| Rocket integer block | An initially empty integer pipeline, a stream satisfying the [recovery guards](Recovery.md), and the wired feedback recurrence | Surviving instructions update the file. The next block starts with that file and a fresh empty integer pipe. |
| Memory sampling | Wait, sample a chosen key into a tag, replace a tag, discard any subset of tags or drain an eligible store | Architectural values and retirement count are unchanged. |
| Memory retirement | Aligned LD or SD at a checked image word, with an empty BOOM integer window or a Rocket block boundary | SD enqueues a write. LD consumes a live tag for the computed address and delivers its result to a fresh BOOM physical destination or the Rocket file. x0 is preserved. |

The [BOOM history](RetireTrace.lean) and [Rocket recovery](Recovery.lean)
frame theorems prove that both architectural memory and Sail's byte map
survive integer blocks unchanged. This allows a speculative sample or
pending store to span an arbitrary number of such blocks. The 28
`Mixed.legal` operations use the integer proofs. Each memory word needs
its own `Decoded` certificate. The full image need not be accepted by
the smaller `Sequence` integer decoder.

## Why a load sees the latest store

[StoreBuffer](StoreBuffer.lean) overlays writes in program order. To
drain a write from the middle of the queue, it must commute with every
older pending write. Different words qualify, as do disjoint footprints
on the same word. The footprint includes mask and data bits. For SD,
two pending writes to the same word must drain in order. A checked
counterexample shows a stale result if the younger one drains first.

[InFlight](InFlight.lean) stores the actual sample, including its key.
An SD invalidates every live tag for that key, even when the new value
equals the old value. The LD rule requires a live tag for the computed
key and byte coverage. It does not test the returned value against
Sail. The invariant proves that value is current. [MemoryTrace](MemoryTrace.lean)
then proves the [translated datapath](MemHW.md) produces the right
effect and derives [Sail's byte updates](Memory.md). Its independent
event-based `simulate` theorem also permits already checked non-memory
events. The mixed schedule uses integer execution proofs for those
operations and restricts the memory step to LD and SD.

## Executable checks and proof witnesses

[MemoryWitness](MemoryWitness.lean) uses any aligned address below
2^38 and any initial and stored 64-bit values. In both projections
tag 7 is sampled before SD and invalidated at the store. It is sampled
again either from the store overlay or after the drain. With the
platform conditions below, Sail ends with the stored value in x3 and
a physical RAM read at that address returns the same value.

[MixedWitness](MixedWitness.lean) constructs a three-retirement path
on each side for the same image.

```asm
sd   x2, 0(x1)
ld   x3, 0(x1)
addi x4, x3, 1
```

BOOM resamples before the drain, puts x3 in p32 and allocates p33
for the consumer. Rocket resamples after the drain and issues the
consumer from its updated file. These witnesses establish admission
by the schedule rules. Applying the comparison theorem also requires
matching initial file contents and a platform satisfying the RAM contract.

## Remaining whole-core obligations

* `permits` requires zero `mstatus` and successful identity routing of the
  particular virtual accesses to ordinary physical RAM. The conditions
  apply at reachable Sail prefixes. They leave translation, permissions,
  MMIO, faults and exceptions to the platform. Instruction lookup uses
  an immutable program image.
* The window, register delivery, sampling, cancellation, same-key
  invalidation and drain rules are modeled. No induction yet proves that
  every reachable ROB, LSU, cache or interconnect transition implements
  them. Rocket blocks do not preserve a live integer pipe across LD or
  SD. The proof assumes no late writeback from a canceled BOOM job.
* Both base and effective address must fit in the low 38 bits. The mixed
  proof excludes subword and misaligned accesses, AMOs, LR/SC, traps,
  interrupts, other ISA operations, self-modifying code and concurrent
  harts. Arbitrary finite stalling is allowed. Progress is separate.


## Related results for the simulated tiles

[Clock replay](ClockReplay.md) handles all four aligned scalar widths
using [physical RAM](ByteRAM.lean), [byte updates](ByteMerge.lean) and
[prefix execution](ScalarExecution.lean). The clock theorems specialize
to the eight simulations. The mixed schedule induction still uses LD and SD
at the memory boundary. See the separate [BOOM queue](QueueRTL.md) and
[Rocket pipeline](PipeRTL.md) results for the translated RTL rules and
the assumptions needed to apply them.
