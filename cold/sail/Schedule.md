# BOOM integer schedules and Sail

Run `make verify-sail` to regenerate the hardware views and check
[Schedule](Schedule.lean) and [ScheduleIssue](ScheduleIssue.lean).
The namespace is `SailBridge.Retirement.Schedule`.

## What changes when instructions overlap

`fromReset` covers every finite path of the integer reorder window
described below. The path may stop with unissued jobs, outstanding
results and younger writes still in the physical file. The theorem
proves consecutive retirement orders, a successful execution of the
program image by Sail for the observed number of retirements, agreement
of the architectural PC and all 32 mapped register reads, and the
invariant needed to continue from the final state.

`agreeRocket` compares that path with an independently chosen [Rocket
execution](Recovery.md) with retries and redirects. Both start with the
same logical file, PC and image. Comparing at the same retirement count
is sufficient for register agreement. Neither core is given the other
core's issue order, write data or list of surviving instructions.

## The scheduling relation

`Path` is a list of `Edge` actions. The order of jobs represents program
order. The list may grow, shrink and grow again. The model supplies a
single physical file and committed map throughout. An individual action
is a projection of a pipeline operation. Several actions may be needed
to describe concurrent work.

| Action | Selection and effect |
| --- | --- |
| Append | Assign a tag below 100 outside the committed map and all outstanding destinations. Append a waiting job. |
| Issue | Pick any waiting job whose two selected source tags are ready. The current file and the older remaps supply the inputs to the translated integer operand and execution cuts. Save the entire response port. |
| Replay | Discard any pending response and return that job to the waiting state. |
| Write back | Pick any issued job, use its saved response to drive the translated physical write and mark it done. |
| Squash | Cancel any suffix, including waiting, issued and completed instructions. Physical writes remain in storage. Cancelled responses cannot write back later. |
| Retire | Remove a completed head. It must match the image at the committed PC and satisfy `Mixed.legal`. Sample the translated retirement path from the current file. Update the committed map and increment PC and order. |
| Idle | Leave all state unchanged. |

For example, an instruction can have its operands read, wait for an
older instruction to retire, see its old source tag reallocated, then
write back safely from its saved port. A younger writer to the same
architectural register can finish first. A wrong-path job need never
match the image.

## Why the results follow

`Invariant` keeps the committed map injective, all live tags in range
and every outstanding destination distinct from all other outstanding
destinations and committed tags. Its proof-only `pending` predicate
computes the sequential effect of each unretired prefix. It relates each
issued port and completed physical cell to that computation. The
scheduler has no access to these reference values.

* `prefixOK` folds the older jobs to reconstruct the source mapping
  for any chosen job. A mapped register is ready if its most recent
  producer has finished or it comes from the committed file. `result`
  derives the port's destination, enable and data using the translated
  file reads and ALU. `issued` preserves all later obligations.
* `written` splits at the chosen job. Physical isolation protects
  all older and younger completed writes, including jobs waiting to
  retire. `advance` handles suffix removal by restricting the invariant
  to the surviving prefix.
* `retired` uses the selected tag to show that sampling the current
  file gives the same observation as the single-instruction RTL proof.
  `historyOf` constructs a [retirement history](RetireTrace.lean) from
  these observations. `refines` applies that history to a Sail state.
* `appendPins` and `commitMap` check the map updates against the
  translated speculative and committed rename circuits. `granted`
  connects matching valid issue payloads through ALU acceptance to the
  issue action. `witness` uses both bank winners of the
  [reversed issue example](Issue.md) to construct a path with two
  instructions, reversed issue and writeback, and two ordered
  retirements.

## Remaining boundaries

The general result quantifies over schedules permitted by `Edge`.
A whole-core proof still needs to derive those guards from each clock
of RTL, including the actual allocator, all scheduler grants, response
ownership, cancellation before tag reuse, the ROB head and fetch.
Retirement uses the bank-zero ready-head metadata of
[BoomReach](BoomReach.lean). Source selection requires both encoded
fields ready, even for an immediate instruction, and uses no bypass.
All jobs reserve distinct destinations including writes to x0. Actions
serialize physical writes and do not establish equivalence with
arbitrary simultaneous multiport operations. The abstraction excludes
memory operations, exceptions and noninteger pipelines and makes no
eventual-progress claim.
