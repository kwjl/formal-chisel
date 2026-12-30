# BOOM schedules from a clock stream

Run `make verify-sail` at the repository root. The namespace is
`SailBridge.Whole`. The proof reuses the linked RTL translations for
[issue](Issue.md), [register reads and writes](BoomOperands.md),
[completion](WindowRTL.md), and [ROB allocation and retirement](RobReach.md).

## Unrestricted results on the connected projection

[Whole](Whole.lean) starts with one ROB reset edge, any physical file,
an arbitrary issue-bank state and no pending ALU notification. Each input
clock drives all three 16-slot issue banks. The translated rotation,
collapse and arbitration logic supplies grants and physical tags.
`cacheEq` proves that sharing the three bank expressions preserves every
index. This sharing is local to an expression in the Lean model.

Each winning grant feeds the translated register reads and ALU. Both
source values come from the same pre-edge physical file. The next file
applies five writes, in load, three ALU and other port order. The
translated ALU response register uses the previous flush and the three
branch masks. A physical write can occur even if its ROB notification
is killed. The three registered results replace the three corresponding
external response inputs at the next edge. The other seven completion
and clear inputs remain arbitrary. The translated ROB transition updates
all 96 entries, including the compact RAM and bypasses. Architectural
effects are sampled in physical bank order before updating the file.

* `classify` finds a surviving dispatch timestamp, the actual compact
  destination and an explanation for retirement. An ordinary non-fence
  entry requires either an external completion or an earlier ALU result
  with a surviving notification to that slot. This classification
  deliberately includes same-index alias cases.
* `stamped` identifies the allocating tail. `freshAfter` proves that
  after a retirement any subsequent live occupant of that slot must have
  been allocated strictly later. `distinct` rules out retiring the same
  dispatch clock and lane twice, even after row reuse, a simultaneous
  enqueue, a redirect or a rollback. These claims require no scheduling,
  instruction, tag-allocation or data premises.
* `won` proves that any such ALU response used a valid grant with a
  nonempty set of eligible requests from the corresponding issue bank.
  [Witness.execute](WholeWitness.lean) checks an ADDI dispatch on an
  initially empty scheduler. Bank two issues at clock one, p32 becomes
  one, and a notification for index zero arrives at clock two. This
  tests the connected issue and response path.

## One dispatch through Sail

[WholeWitness](WholeWitness.lean) follows `addi x1,x0,1` from the
dispatch inputs at clock zero through all four frames. `reached` checks
a candidate busy word for each bank against all 32 next-state bits on
every edge, including reset. The check uses the actual registered
responses and [ClockControl](ClockControl.lean)'s equivalence theorem.
All other ROB state comes from the normal transition functions.
`retired` derives an empty packet on clocks zero through two and a
single retirement in lane zero on clock three.

`guarded` discharges the entire `domain` predicate on this stream.
`winner` and `writer` rule out conflicting grants and writes.
`packet` identifies the emitted RVFI event. `one` uses `fromReset`
to prove a single Sail step, the next PC, x1 equal to one, agreement
on every mapped register, and unchanged memory. The concrete checks
use Lean's `native_decide`, which trusts the Lean compiler. The input
provides the instruction and matching ROB and issue admissions. This
example proves the domain is inhabited with a real retirement. The
general theorem still has the conditions below.

## When the stream refines Sail

[WholeTrace](WholeTrace.lean) relates a cursor to a physical file.
`Guard` and `Match` describe the remaining obligations for an active
architectural lane. They constrain instruction and tag identities and
the lifetime of physical cells. They supply no result, operand data,
retirement mask, selected issue lane, completion time, or schedule of
abstract operations. `completion` identifies a winning grant. `reads`
uses the bank request and read circuitry. `operands` follows both source
tags through intervening writes to other cells. `value` derives the ALU
write and final cell data. `attempt` and `shifted` establish the event
and the next logical mapping. `connected` relates each mapping update
to a single application of the translated committed-map logic.

[WholeHistory](WholeHistory.lean) visits every slot of the packet in
bank order, including bubbles, then applies the physical clock.
`history` derives a retirement history from these observations.
`fromReset` executes the generated Sail decoder and dispatcher for the
observed retirement count. It proves consecutive ranks, PC and all 32
mapped register reads, with unchanged memory on this integer subset.
`agreeRocket` gives equality of physical register observations after
independently timed BOOM and [Rocket](Recovery.md) runs sharing a program,
initial logical image and retirement count.

## Remaining obligations

* The integer theorem requires the 28-operation `Mixed.legal` subset,
  static fetch and sequential PC agreement at surviving dispatches,
  a supported initial Sail profile, an identity initial register map
  and a zero physical x0. It excludes exceptions and side effects.
* The queue uses the ordinary integer controls of `Issue.step`, including
  its restricted wakeups. The issue inputs, ROB allocation inputs and
  instruction words at the ALU are separate cuts. Issue, register reads
  and calculation share one modeled edge, without operand forwarding.
  A complete proof must derive the latency and intervening controls
  from the whole pipeline, including stalls and bypassing.
* A surviving integer slot must have no foreign completion while live.
  Matching ALU notices must come from after allocation, carry the
  correct word and tags and respect source and destination lifetimes.
  Both encoded sources must remain undisturbed from issue up to the
  retirement edge. The result must survive later same-edge ports and
  subsequent physical writes up to that edge. `protect` requires writes
  to leave the committed tags after that packet alone. Deriving these
  constraints from rename, cancellation and hazard control remains open.
* `domain` quantifies these obligations on each observed packet.
  The unrestricted classification allows streams outside that domain.
  The proof leaves other ISA classes, eventual progress, full tile
  equivalence and shared memory consistency open.
