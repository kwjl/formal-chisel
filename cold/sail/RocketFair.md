# Rocket progress under fair instruction service

Run `make verify-sail`. For the coupled 28-operation integer profile,
[RocketFair.executes](RocketFair.lean) takes a region of `k` supported
words at the reset PC. It finds a physical observation clock at which
the first `k` retirements have occurred and all 32 register reads agree
with the generated Lean Sail execution. ID resource stalls and ICache
misses may last arbitrarily long and can occur independently. There
is no uniform latency bound. For immediate service the
[earlier result](RocketProgress.md) gives a bound of `5k + 3`.

## How the proof rules out starvation

* The reset scoreboard remains empty under arbitrary resource changes
  with the WB divider and vector control bits clear. Only recurrent
  availability of the scalar resources is required. The translated
  hazard logic therefore permits issue arbitrarily late.
* Suppose no further retirement occurs. The translated pipeline
  equations force MEM and EX empty, with no redirects. Any valid ID
  instruction must be stalled. The actual five-entry queue and
  instruction buffer keep this word available through every such
  stall. The next resource opening contradicts permanent blockage.
* An empty ID leaves the oldest PC pending. The translated retry and
  S1 transitions prevent three consecutive silent edges without an
  enabled S2 lookup of that PC. Hence there are arbitrarily late
  lookups. The service contract requires recurrent valid responses
  for a repeatedly visited, mapped PC. One such response contradicts
  ID silence. Occasional service of unrelated PCs would be insufficient.
* Taking the first subsequent retirement and inducting over program
  length gives the exact count. [Coupled.refines](CoupledSail.lean)
  then supplies Sail execution and register equality. `matchBoom`
  derives the Rocket observation clock for a qualifying BOOM prefix
  given the BOOM allocation, program, initial register and region
  conditions. It does not require a preselected matching Rocket rank.
  It leaves BOOM forward progress open.

## Two ways to discharge the service premise

[ICache.executes](RocketFairCache.lean) uses the mixed product's
`Rocket_ICache`. The [observation binding](../../tests/sail_rocket_fair.py)
submits lookup, response and refill transitions to the generic CIRCT
translator. Lean follows the four tag comparisons and valid bits,
registered hit and data fields, word and way selection, error bit and
response mux. It proves that a successful final beat sets the selected
valid bit and clears the beat counter. An interval without reset,
invalidation or a write to that set and way retains the bit. Once a
matching tag and enabled lookup are supplied, the following S2
response is derived. This requires the register and output wires in
`Linked`, one-hot clean matched rows carrying supported immutable
instruction bytes, and `Supply`. The latter asks for recurring
matched SRAM reads after completed fills for repeatedly queried
mapped PCs. It allows eviction between visits. It leaves the upstream
refill scheduler, virtual translation, SRAM contents and physical
wire correspondence as proof obligations.

[Delayed.executes](RocketFairWitness.lean) instead constructs a
coupled trajectory directly from two schedules. A resource schedule
uses physical clock numbers. An independent instruction supply
schedule uses the number of earlier enabled visits to each PC.
Both schedules must permit service arbitrarily late. `numbered`
proves that repeated requests cannot skip a visit number. The
instruction source returns the immutable word on selected visits.
The model feeds the pause bit into the translated hazard function and
checks stall equality on every clock. `Delayed.cold` realizes any
finite startup delay and any per-PC number of initial misses. This
trajectory witnesses the response-level theorem. It does not
instantiate the physical ICache refill contract.

Both results retain the [coupled pipeline](Coupled.md) restrictions
on reset, legal instruction bytes, channel isolation, frontend
metadata and absence of interrupts and faults. They do not cover
arbitrary control flow, compressed instructions, loads, stores or
system software.
