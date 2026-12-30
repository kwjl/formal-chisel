# BOOM integer issue arbitration and reachability

Run `make verify-sail` to regenerate `build/rvfi/IssueViews.lean` from
the mixed product. [The view declarations](../../tests/sail_issue.py)
name input cuts and current or next output pins. CIRCT translates every
bank and rejects differing implementations under a shared function
name. [Issue.lean](Issue.lean) uses those functions directly.

## Quantified results

* `priority` proves that the grant mask is the low set bit of the
  eligible mask. Eligibility includes slot validity, previous issue,
  both source busy bits, predicate readiness and the ALU function bit.
  At most one slot gets a grant in each bank. Squash suppresses output
  validity, although the grant wire can still be high.
* `payload` proves that whichever slot wins supplies the ROB index,
  physical destination, both physical sources and branch mask.
* `direct` checks payload broadcast to all three banks from every
  dispatch lane. The rotating selector controls validity separately.
* `capture` follows the issued payload into the corresponding ALU
  arbitration registers in BoomCore. With no resource stall or matching
  rebusy, kill and misprediction suppress acceptance and resolved branch
  bits clear. `accepted_eq` specializes this result to an idle ALU with
  all ports ready.

## Reachable dispatch states and readiness

[Dispatch.lean](Dispatch.lean) closes the feedback loop around the
three dispatch selectors. `reachable` starts with arbitrary selector
and bank states. An asserted reset followed by any finite input sequence
leaves the selectors in one of exactly three cyclic permutations of
the three one-hot masks. Further resets are allowed. The result does
not assume that every bank accepts new work.

`allRoutes` uses this invariant to show that a valid dispatch lane
targets exactly one bank and no bank gets two valid lanes. For each
lane, a valid offer at a ready bank is equivalent to seeing valid and
ready at the dispatch input. This checks both the nine forward signals
and the return path through the ready multiplexer.

Without an intervening reset, `visits` proves each selector visits every
bank over three observations. `withinThree` proves a conditional bound
on seeing ready. If a lane is valid at all three observations and at
least one bank stays ready for that lane, the lane sees ready at least
once. This condition concerns dispatch only. It does not establish that
a ready bank always exists or that an accepted instruction eventually
issues, executes or retires.

A separate negative check changed the reset assignment for
`col_sels_2` from `3'h4` to `3'h2` in a temporary copy of the emitted
tile. This makes two selectors target the same bank. Regenerating the
issue views changed only `rotateHW`. Lean rejected both the reset
clause in `rotation` and the concrete `reversed` schedule. The default
proof command uses the original tile.

## Finite reachability witnesses

The state projection covers 16 slots per bank and three banks. Each
bank feeds back 16 fields per slot, eight availability bits and three
ready registers, giving 267 state fields. Four separately translated
output groups per bank share the same pre-edge inputs to bound Lean's
tuple elaboration cost. Three rotating dispatch selectors complete the
projection. The concrete tests use Lean's `native_decide`, so their
trust boundary includes the native compiler. The universal bit-vector
proofs use `bv_decide`.

`reversed` starts from a chosen zero seed and applies reset plus two
empty dispatches. The dispatch pins are ready for the following sequence.

| Edge input | Visible result before the next edge |
| --- | --- |
| Dispatch the first contender to bank 0 | The bank has a request. |
| Squash grants and dispatch writers p32 and p33 | Bank 0 grants the contender ahead of p32. Bank 2 grants p33. |
| Advance without dispatch | Bank 0 grants p32. |
| Advance without dispatch | No bank issues. |

`scheduled` passes the actual accepted writer tags to the read and write
cuts of [the two-writer proof](BoomReorder.lean). The witness associates
the older writer with ADDI x1,x0,1 and the younger with ADDI x1,x0,2.
The writes occur in reverse order and retire in program order. The
mapped x1 value agrees with two generated Sail executions.

`speculation` separately demonstrates an operand waiting across a
mismatched wakeup, a matching wakeup that permits issue, branch
resolution that clears its mask, and simultaneous misprediction and
wakeup that removes the entry.

[DiscardedIssue](DiscardedIssue.lean) uses a different scheduler winner
to drive a speculative physical write. See [recovery](Speculation.md)
for the register equality after the redirect.

The selected instruction association, ALU environment, squash and wakeup
inputs, other pipeline traffic and ready retirement observations are
explicit boundaries. The unrelated contender has no modeled effect on
the two writers' architectural state. These witnesses establish reachable
states of the translated scheduler projection under the supplied inputs.
A full tile proof still needs the origin of these inputs, speculative
history and control fields, all external effects, and an invariant for
arbitrary executions.
