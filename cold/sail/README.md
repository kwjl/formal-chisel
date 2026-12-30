# Sail RISC-V and Lean 4

The integration uses two independent artifacts. The executable oracle
produces instruction observations for the JVM-free simulator tests. The
generated RV64D model supplies Lean definitions for the
[bridge proofs](Bridge.lean). The models are pinned separately. Passing
the trace check does not certify equivalence between these snapshots.

For the full [hardware workflow and trace format](../../formal/Sail.md),
run `make verify-sail`. Use `make verify-rvfi` for the executable model
and standalone Lean certificates. The setup commands below are useful
for independent model development. The [clock replay guide](ClockReplay.md)
maps the raw BOOM and Rocket pins to the generated prefix theorems.

The [allocator history](Provenance.md) and [Rocket frontend](Advance.md)
supply the tag and fetch premises of [allocatedAgreement](Joint.lean).
It compares all 32 architectural reads at equal retirement counts under
the remaining pipeline conditions. The [dirty transfer](Publish.md)
proof follows a resident writer's stores to a rival load. Separately,
[the two-hart test](RVWMO.md) checks the combined order, byte sources
and Sail instruction effects of the 42 regular memory operations in
one concrete execution.

The [coupled Rocket induction](Coupled.md) derives the frontend, operand
and redirect connections for a restricted integer pipeline. The
[atomic histories](AtomOrder.md) check a further 165 memory instructions
across four BOOM and Rocket pairings. They link both SC decisions per
run to [translated cache logic](AtomTrace.md) and supply the reservation
history to the [Sail dispatcher](SailAtom.md#supplying-reservation-history-to-the-generated-sc).
The [BOOM reservation induction](ReservationNet.md) derives grant
exclusion and a prefix order under local service rules. The
[Rocket progress proof](RocketProgress.md) bounds retirement for a
serviced integer region. The [AXI proof](ExternalProgress.md) gives
both a fair-service result and a concrete indefinite wait.

The [parallel order](Parallel.md) includes simultaneous BOOM and Rocket
S2 events, derives byte exclusion and uses the [masked update
proofs](AtomicWrite.md). [Fair instruction supply](RocketFair.md)
allows unbounded finite stalls in the coupled Rocket profile.
[BOOM probe service](ProbeFair.md) derives recurring prober availability
and delivery of the C head and tail beats under resource and channel
fairness.
Unrestricted RTL reachability, full ISA
coverage and general RVWMO refinement remain open.

## Setup

Run from the repository root with Bash, curl, tar and either sha256sum
or shasum. The Lean installation also needs zstd. The setup script
supports arm64 macOS and x86-64 or arm64 Linux.

```sh
cold/sail/setup.sh
.tools/sail/bin/sail_riscv_sim --version
.tools/sail/bin/sail_riscv_sim --print-default-config
cold/sail/setup.sh --lean
```

The first command downloads the native simulator. The last command
downloads an isolated Lean toolchain, prepares a local Lake dependency,
builds the entire generated model and checks the bridge. Allow about
3 GiB of installed space and several minutes for the initial Lean build
on an Apple M4 Pro. Setup checks SHA-256 before extracting archives.
Installed tools and the translated ISA library remain under
`.tools/sail/` for reuse. Local RVFI and bridge proofs are always checked
afresh, in a temporary module directory under `build/sail/`.
The driver sets `LEAN_ABORT_ON_PANIC=1` so an internal Lean panic fails
the check even if the affected tactic could recover.

| Dependency | Pin and purpose |
| --- | --- |
| [riscv/sail-riscv](https://github.com/riscv/sail-riscv/releases/tag/0.17.1) | Native simulator 0.17.1, [BSD-2-Clause and dependency notices](https://github.com/riscv/sail-riscv/blob/0.17.1/LICENCE). |
| [opencompl/sail-riscv-lean](https://github.com/opencompl/sail-riscv-lean/tree/51c635c460125ac87955d061fcd902ce03b8011f) | Generated Lean RV64D definitions. The upstream workflow translates the official RISC-V Sail model. |
| [rems-project/lean-sail](https://github.com/rems-project/lean-sail/tree/079463134b9c50450b8393e1566a09fc492a34d9) | Sail runtime at the model's locked revision. The setup script points Lake at this local copy. It leaves generated Lean sources untouched. |
| [Lean 4.29.0](https://github.com/leanprover/lean4/releases/tag/v4.29.0) | Compiler pinned by the generated model. The core build keeps its own [toolchain](../../lean-toolchain). Only source files cross the version boundary. |

This path downloads generated definitions. It requires neither OCaml
nor a local compiler for the Sail specification language. It compiles
those definitions with Lean. The generated model and its runtime are
external dependencies kept separate from the generated hardware.

## What is checked

The [shared retirement contract](../../formal/RVFI.lean) defines ordered
events, canonical inactive bytes, instruction fields and trace agreement.
The [bridge](Bridge.lean) adds the following results.

* For ADD, SUB, XOR, OR and AND the corresponding RTL ALU equality
  implies equality of register actions in the generated
  `execute_RTYPE`. ADDI uses the same adder in `execute_ITYPE`. The
  equations preserve Sail's operand reads, x0 behavior, register writes,
  exceptions and return value. They take a decoded instruction and
  correct ALU control selection as their starting point.
* `extension` proves the RVFI value conversion against the generated
  `extend_value` for every input, sign mode and width. `load_value`
  applies this result to any non-x0 load in an agreed trace.
* `load_step` ties the generated `execute_LOAD` to the observed register
  update, including x0. The hypothesis is a successful Sail virtual
  memory read of the active bytes. `store_step` ties `execute_STORE`
  to the active byte mask and resulting state given the source register
  read, matching active bytes and a non-exceptional return from the virtual write (either Boolean in `.Ok`).

[Exports](Exports.lean) compares every Icarus and product ALU output.
[Refinement](Refinement.lean) instantiates the six instruction lemmas
on the actual BOOM and Rocket ALU functions. [LoadPort](LoadPort.lean)
connects BOOM's valid aligned load response to `extend_value` and
`execute_LOAD` without requiring a recorded trace. The execution lemma
requires a successful read of the corresponding bytes.

[Addresses](Addresses.lean) independently checks that effective addresses
in each trace follow from prior base register writes and the instruction
immediate. It requires that every base has a prior write or is x0.

## ISA refinement from program words

Run `make verify-sail` for the complete regression or
`python3 tests/sail_refinement.py` after the mixed product and both RVFI
simulation profiles have been generated. The latter checks the product
manifest, re-translates the ALUs and checks their equivalence to the
simulation ALUs. It emits ten program theorems in `build/rvfi/GeneratedCheck.lean`.

| Workload | Retirements per core, including boot | What it exercises |
| --- | ---: | --- |
| Loads | 16 | Signed and unsigned loads, partial overwrite, dependent arithmetic |
| Cold | 13 | Initial zero data, all five binary ALU operations |
| Wrap | 166 | Forty store/load iterations, taken and untaken BNE, reused queue slots |
| Overlay | 19 | Overlapping byte, halfword, word and doubleword stores, then loads from two lines |
| Pressure | 193 | Dirty evictions and reloads across 13 congruent lines |

For example, `BoomWrap_refines` has type
`ProgramRefines BoomALU.alu programWrap RVFI.BoomWrap.rtl RVFI.BoomWrap.sail`.
Each theorem combines four checks.

1. The ordered RVFI list equals the native Sail observation list.
   Lean checks the length separately and compares each instruction with
   the three-word ROM or the static program image indexed by PC.
2. [Sequence](Sequence.lean) checks the observed effects independently
   with Lean's `decide`. It starts at `0x10000` with zero integer registers
   and a zero-initialized data memory. The upper 61 address bits select a
   doubleword and the lower three select the byte lane. Stores preserve
   unselected bytes and `untouched` proves every other doubleword is
   unchanged. The replay predicts register values, jumps, branch outcomes,
   addresses and memory bytes before using the checked event to advance.
   These finite checks have no platform hypotheses.
3. [Decode](Decode.lean) checks each static word with the actual generated
   `ext_decode` (Sail's `encdec_backwards`) and `execute`. The proof
   quantifies over every Sail state satisfying `Profile`. The
   `sail_decode` tactic uses kernel reduction. Three shared monadic bind
   factorizations avoid repeatedly checking the decoder's large residual
   expression. Each factor includes an equality to the imported definition
   proved by reflexivity. A changed instruction, earlier alias or changed
   dispatch must still satisfy that equality and the word proof.
4. [Execution](Execution.lean) executes the program without supplying
   expected events to `step`. It reads the Sail PC, looks up the word,
   calls the generated decoder and dispatcher, requires successful
   retirement and advances PC from nextPC. `execute_trace` proves
   agreement with all intermediate commits and the final register and PC
   state. The product action replaces ADD, SUB, XOR, OR, AND and ADDI
   arithmetic with the translated core ALU. The remaining operations use
   Sail on both sides. The all-index read and write proofs cover x0 and
   propagate all 32 integer registers.

Supported encodings include SLLI, AUIPC, BNE, JALR with destination x0,
the terminal JAL x0,0, and naturally aligned integer loads and stores in
addition to the six ALU instructions. New programs must pass both the
replay and the word proofs. [Regression](Regression.lean) checks a wrong
ADD/SUB decode, stale data from an adjacent doubleword and a spurious
x0 write. Further tests mutate the two observed lists identically. Their
agreement survives a bad ADD, wrong SD data, a stale LD and a wrong branch
successor. Lean proves each fails architectural replay.

### Arbitrary trace length and stuttering

[Stuttering](Stuttering.lean) states the integration contract as
`LocalMap`. A silent transition must preserve its architectural relation.
An emitting transition must fetch the current image word, expose exactly
its architectural effects and reestablish the relation. `Path.simulates`
then relates every finite path to a run of the generated ISA model, one
Sail instruction per event. It puts no fixed bound on clock cycles or
retirements. The sparse-lane theorem below composes several such
transitions per clock edge.

A small two-instruction loop exercises this contract. `Loop.any_path`
handles arbitrary stall placement. `Loop.arbitrary_length` constructs a
path for every requested retirement count from any accumulator value.
The generated decoder executes ADD x1,x1,x2 with x2=1 and BNE x2,x0,-4.
The projected counter uses each emitted core ALU for both the event data
and the next value. This is an ALU-level instance. Establishing the
local obligations for all cycles of a BOOM or Rocket tile remains open.
The generated `*_boot` proofs separately execute the first four events of
every real trace, including the ROM jump and AUIPC, from a constructed
Sail state with no memory, fetch, jump or register hypotheses.

To check the generic proofs without product files, run

```sh
cold/sail/setup.sh --lean cold/sail/Regression.lean \
  cold/sail/Sequence.lean cold/sail/Decode.lean cold/sail/MachineState.lean \
  cold/sail/Execution.lean cold/sail/Stuttering.lean
```

### Register instruction programs

The mixed product supplies twelve [integer views](IntegerViews.json). Run
`make verify-sail` to generate `build/rvfi/IntegerViews.lean` from the two
linked tiles. The [hardware lemmas](IntegerHW.lean) check operand and
control selection, and [IntegerStep](IntegerStep.lean) connects each
result to the generated Sail register actions. [IntegerDecoder](IntegerDecoder.lean)
checks dispatch through the generated backwards decoder, including
the four Zihintntl encodings that overlap ADD.

[`register_program`](IntegerChecks.lean) quantifies over any finite list
of these ten RV64I register-register operations and initial register
values with x0 fixed at zero. It feeds instruction words directly to
the decoder and uses architectural operands. It checks the result and
PC updates. The pipeline and retirement proofs below build on this
register-level result.

[`mixed_program`](MixedChecks.lean) extends this to 28 operations by
including nine full-width immediate operations, five register word
operations and four immediate word operations. [PipelineHW](PipelineHW.lean)
composes the BOOM arbitration, register-read and execution registers,
the unforwarded operand selection and the enclosing ALUExeUnit response.
[ImmediateHW](ImmediateHW.lean) and [WordHW](WordHW.lean) check signed
immediate construction, both shift widths, bypasses and the actual ALU
responses. The generated Sail decoder is checked at every step. Its
Zicbop prefetch aliases of ORI-to-x0 are excluded from mixed dispatch.
See [coverage and assumptions](../../formal/Sail.md#register-instruction-refinement)
for the exact guard and harness. The same test translates two operand
routing faults and a broken BOOM sign extension, then checks concrete
counterexamples in Lean.

[RocketHW](RocketHW.lean) checks control transfer and hold on kill.
The [retirement views](RetireViews.json) and the three instantiated
BOOM ALUs feed [RetireHW](RetireHW.lean) and [RetireStep](RetireStep.lean).
The runner generates both the true and mutated circuits from the linked
product, then compiles them in the isolated Sail environment.
[RetireTrace](RetireTrace.lean) proves execution of the fetched image and
agreement of equal-length architectural prefixes, allowing different
numbers of quiet observations. [RetireLanes](RetireLanes.lean) constructs
a paired BOOM commit and Rocket retry for any supported word under the
[retirement conditions](../../formal/Sail.md#retirement-histories).

### Pipeline and physical register proofs

[The reachability proof](Reach.md) tracks Rocket's pipeline and register
file over overlapping issues. [The BOOM proof](BoomOperands.md) tracks
operand reads, physical writes and both rename maps for a serial schedule,
plus two instructions completing out of order. [CoreAgreement](CoreAgreement.lean)
compares the final physical registers of both projections through the same
Sail run. See [the theorem boundaries](../../formal/Sail.md#pipeline-reachability-and-operand-provenance)
before applying these results to a different configuration.

### Speculation, issue and recovery

[The recovery proof](Speculation.md) relates BOOM checkpoint recovery
to the [Rocket retry and redirect path](Recovery.md). The [integer issue
proof](Issue.md) covers all three ALU banks. [Checkpoint allocation](Checkpoint.md)
covers 16 branch tags and 512 map registers. A scheduler-selected BOOM
write to p32 survives in storage across a redirect while the restored
map keeps it out of the architectural register image.

[The BOOM view generator](../../tests/sail_boom_views.py) imports the
tile once for the operand, issue, checkpoint and free-list declarations.
Each projection has its own inputs. The translator checks replicated
expressions before grouping them by name. The runner rejects missing,
reordered or duplicate definitions. [The module scheduler](check_modules.py)
starts independent Lean checks as soon as imports are available. The
default limit is three processes. Use `FC_SAIL_JOBS=1 make verify-sail`
to run them serially. This is separate from `FC_LEAN_JOBS` for product
verification. A failed dependency prevents its dependents from starting.

[Audit.lean](Audit.lean) uses Lean's own kernel dependency traversal
once for the combined set of requested theorems. The check fails if
a declaration is missing or depends on `sorryAx`. Run
`FC_SAIL_INDIVIDUAL_AXIOMS=1 make verify-sail` to also print the
per-declaration reports. Native decision procedures still rely on
Lean's compiler. The audit lists assumptions from Sail's platform
model and the native proofs. It does not discharge them.

### Buffered memory and mixed schedules

[MixedSchedule](MixedSchedule.lean) composes the [integer window](Schedule.md)
and Rocket recovery with [translated memory logic](MemHW.md) and
[Sail byte effects](Memory.md). See the [mixed schedule guide](MemoryTrace.md)
for the state relation, SD/LD witness and remaining restrictions. The
[BOOM completion](WindowRTL.md), [queue](QueueRTL.md) and
[Rocket control](PipeRTL.md) proofs derive individual guards of these
schedules from linked RTL. [Clock replay](ClockReplay.md) separately
uses the retirement logic at every clock in the ten simulations.
See [ROB reset histories](RobReach.md), [resident BOOM hits](BoomFresh.md)
and [Rocket data and tag histories](RocketFresh.md) for the corresponding
unbounded results at specific RTL boundaries. [LastStore](LastStore.lean)
connects each checked load return to the prior stores and the contents
of Sail memory at that retirement boundary.

### Sparse retirement and 64-bit order

[Cycles.simulates](Lanes.lean) lifts `Path.simulates` to a list of physical
clock edges. A packet carries three raw payloads and three valid bits.
The BOOM monitor uses the ROB architectural-valid bits. Rocket drives
only lane zero from `csr_io_retire`. The proof discards invalid payloads
and concatenates active events in increasing lane order. A zero mask can
account for an internal step that leaves the architectural state unchanged.

The `ClockMap` interface requires two local hardware facts.

* `tapped` connects the three sampled order fields when valid and the
  next counter register to the outputs of the translated `RVFIOrder.dut`.
* `split` supplies two intermediate states for each physical edge. Every
  valid slot must emit its payload through the local edge relation. Each
  hole either preserves state or takes a silent step. This includes the
  obligation to expose the effects of earlier lanes to later lanes.

`Tapped.ranked` derives the ranks from `RVFIOrder.ranks`. For every
zero-based position `i` in the flattened list it proves
`order = (initialCount + i) mod 2^64`. The final counter advances by
exactly the list length modulo 2^64. A reset ends the interval.
`reset_counter` proves the next count is zero for any prior count and
mask. For example, mask `101` starting at 2^64−1 assigns that rank to
lane 0, skips lane 1, assigns zero to lane 2 and leaves the counter at one.
The finite trace checker still uses contiguous, zero-based natural order.
Its simulation limits keep it far below hardware wraparound.

[PacketLoop](PacketLoop.lean) constructs an instance from the ADD/BNE
loop for every list of masks, including stalls and holes.
[PacketChecks](PacketChecks.lean) instantiates the BOOM and Rocket
product ALUs, checks the Rocket single-lane restriction, and rejects
duplicate or skipped wraparound ranks and a wrong terminal count.
`python3 tests/sail_refinement.py` checks these with the translated
hardware orderer. The whole-tile obligations still include `ClockMap`,
`LocalMap` and the memory conditions below.

### Platform conditions and remaining proof obligations

[MachineState](MachineState.lean) constructs a Sail register map for any
architectural register file with x0=0. The profile uses machine privilege,
mseccfg=0 and misa.C=1. It proves the landing-pad update is inert, proves
the generated `jump_to` succeeds for even targets, and advances the
architectural and link PCs using Sail register operations. The proof uses
an immutable program image and a separate architectural data memory.
It does not simulate instruction-side translation or self-modifying code.

The original `*_refines` results use `MemoryReady` to assume successful
virtual memory operations with the predicted bytes and preserved register
profile. `pure_ready` eliminates this requirement for memory-free paths.
The additional `*_clocks` theorems derive the data and preserved state
for every retirement prefix of all ten runs. [ScalarExecution](ScalarExecution.lean)
initializes the tracked physical words and requires successful ordinary
RAM routing through the prefix, with zero `mstatus` at memory operations.
The initial register profile alone cannot discharge this condition.
See [the exact platform assumptions](ClockReplay.md#from-memory-observations-to-bytes).

The [transfer proofs](ClockReplay.md#refill-and-writeback-observations)
track grants, installations and dirty sector data on the same edges.
[BOOM issue histories](Whole.md), [BOOM manager reads](BoomRefill.md)
and [Rocket miss handling](RocketRefill.md) specify the translated
control and memory assumptions for unbounded symbolic histories.
[BOOM cancellation](Lifetime.md) separates successive occupants of a
reused slot. [Rocket redirect delivery](Connected.md) follows the actual
tile link into frontend S1. [External memory](External.md) derives the
slave read contract from an AXI device model. [Concurrent acquisitions](Concurrent.md)
connect that model to grant exclusion, recall, refill byte histories
and a receiving Sail load.

Full ISA coverage, precise exceptions, asynchronous events, pipelined
RTL decode and operand selection, virtual translation, RVFI observation
wiring and cross-hart freshness remain separate obligations. See the
[fabric proof boundaries](../../formal/Fabric.md#assumptions-and-limits).

To validate a new two-instruction image against the pinned decoder, load
`Execution` and supply the words directly. The tactic also checks the
three ROM words.

```lean
import Execution
open SailBridge.Sequence

def increment : Image := [0x00108093, 0x0000006f]
example : DecodedImage increment := by sail_image increment
```

The general bridge prints its axiom dependencies. The integer equations
use standard Lean axioms. The original load/store lemmas also depend on
the external platform declarations for reservations, configuration and
terminal writes. Referencing the full generated dispatcher additionally
brings in external floating-point and other model declarations, including
branches unused by these integer programs. Core specializations also use
the printed native `bv_decide` axioms of their ALU certificates. The
word-specific decoder proofs and architectural effect checks use kernel
reduction. The pin parser and clock replay use `native_decide`.

## Composing a generated proof

An optional main file imports `Bridge` and any generated source modules.
Pass modules after the main file, in dependency order, with simple module
names and a `.lean` suffix. The script compiles these inputs individually,
then checks the main file. For example, given a generated
`BoomALU.lean`, a check file can contain

```lean
import Bridge
import BoomALU

def boomAdd := SailBridge.add BoomALU.alu BoomALU.add_ok
#print axioms boomAdd
```

Run `cold/sail/setup.sh --lean Check.lean BoomALU.lean` from the directory
containing these example files, adjusting paths as needed. Preserve the
generated files' original imports so the model's additional simplification
rules do not change the RTL proofs. No simulator test or model provisioning
cost should be silently included on one side of a cold-build comparison.
