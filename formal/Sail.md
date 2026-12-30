# Checking BOOM and Rocket with Sail, RVFI and Lean 4

Use `make verify-sail` to compare retirement from generated tiles with
the RISC-V Sail simulator and check program execution against the
generated Lean RV64D decoder and dispatcher. The ten single-hart runs
cover 814 retirements. The [program proof](../cold/sail/Execution.lean)
relates each checked sequence to Sail under explicit virtual memory
conditions. The [local simulation theorem](../cold/sail/Stuttering.lean)
covers arbitrary finite paths of a transition system satisfying its
retirement contract. The supplied unbounded instance uses the emitted
BOOM and Rocket ALU functions inside a two-instruction loop. Full-tile
proofs of that contract remain open. A separate [integer
proof](#register-instruction-refinement) connects decoder and execution
logic from the mixed SoC to generated Sail actions for 28 RV64I
ALU operations, with the Zicbop dispatch exception detailed below.
The [retirement proof](#retirement-histories) composes the translated
pipeline observations with Sail for this subset. The
[clock replay](#checking-the-whole-tile-observations) derives retirement
from sampled control pins on 3,573 real tile clocks and proves a
conditional Sail result at every retirement boundary in the ten runs.

A separate [global memory witness](../cold/sail/RVWMO.md) uses two
simultaneous BOOM observers. It explains 26 LW and 16 SW among 120
retirements with one order and one shared Sail RAM. The generated
decoder and dispatcher consume each recorded LW and SW word. The
actions use each preceding memory prefix and a local register context.
Retirement time alone fails to explain the data.
The entire two-hart run is counted separately from the 814
single-hart ISA steps.

Four further [two-hart simulations](../cold/sail/AtomTrace.md) pair BOOM
and Rocket in all combinations. They add 410 retirements, including
165 memory instructions and four failed SC attempts. Lean constructs a
[global order](../cold/sail/AtomOrder.md) for each pair and proves the
byte sources, indivisible AMO updates and matching LR for each successful
SC. These checks use the generated Lean model for the memory instructions.
They use a separate predictor for arithmetic, control flow and hart IDs.
The finite witnesses do not extend the count of full-program Sail replays.

The following symbolic results quantify over histories of the indicated
parts of the translated RTL. The last column identifies the missing link
to arbitrary execution of the whole tile.

| Result | What Lean derives | What remains open |
| --- | --- | --- |
| [Parallel BOOM and Rocket requests](../cold/sail/Parallel.md) | All accepted requests on the selected S2 ports enter one prefix-stable order. Manager grants imply exclusion. Local byte transfers give load values and atomic updates. | Other ports, misses, speculation, retirement correspondence, offset agreement and deriving the copy and transfer contracts for every writer. |
| [Atomic updates](../cold/sail/AtomicWrite.md) | The nine AMO.W and AMO.D computations agree with Sail, including lane selection. The proofs follow a BOOM update to SRAM and a Rocket update to pending registers. | All arbitration, forwarding, stalls and eventual publication to other clients. |
| [Rocket fair service](../cold/sail/RocketFair.md) | A supported integer region eventually retires with all register reads matching Sail under recurring instruction and resource service. | General reset, program image, other instructions and BOOM retirement progress. |
| [BOOM probe service](../cold/sail/ProbeFair.md) | Under fair resource and channel service a manager B handshake leads to a charged C head and all required tail beats even with arbitrary S2 inputs. | Matching the response address and payload at the manager. |
| [Rocket progress](../cold/sail/RocketProgress.md) | A serviced region of k supported words reaches k retirements with Sail register agreement by physical clock 5k + 3. | General instruction supply, resource stalls, traps and other instructions. |
| [DCache stage two](../cold/sail/AtomStage.md) | Both tiles derive LR and SC control, SC result and B-ready exclusion from their translated cones. | Mapping arbitrary retirements to accepted physical requests. |
| [BOOM reservation history](../cold/sail/ReservationNet.md) | Linked grants, probes, tag comparisons and counters imply write exclusion. Local byte transfer rules give one order for all stream prefixes with finite predecessors and Sail AMO, LR and SC actions. | Serialization, rank and operand origin, hit routing, LR/SC slots and implementing the byte transfer rules across all writers. |
| [External progress](../cold/sail/ExternalProgress.md) | With fair service the AXI rings complete and manager slots become free under the client contract. The BOOM reservation gate and both B FIFOs eventually admit probes under recurring prober availability. A translated controller read can wait forever without R. | Deriving service from a concrete RAM and clients, core admission and software progress. |
| [Coupled Rocket pipeline](../cold/sail/Coupled.md) | The translated frontend, decode, execution and redirect loop refines the 28-operation program at every finite prefix. | Core reset, supported I-cache image, side controls and absence of conflicting writes. |
| [Atomic actions](../cold/sail/SailAtom.md) | Sail executes nine AMOs at both widths, LR and SC under explicit port conditions. The three observed atomic words pass the generated decoder. A parameterized match hook uses the history at each SC. | Whole-core register and permission invariants, arbitrary translation and fault behavior. |
| [Reservations](../cold/sail/AtomTrace.md) | On accepted pin histories every successful SC has a live same-line LR within the counter lifetime. In four simulations the global reservation and hardware decision agree at both SC instructions. | Observation mapping for arbitrary schedules, all conflicting probes and progress. |
| [Controller induction](../cold/sail/AtomSchedule.lean) | Any finite serialized schedule satisfying the controller and permission links yields an order with valid byte sources and paired SC successes. The [Sail action](../cold/sail/AtomScheduleSail.lean) uses the translated counter and line test. | Obtaining that serialization, permission and response contract and LR/SC mapping from the implementation. |
| [Atomic order](../cold/sail/AtomOrder.md) | For validated histories each AMO reads and updates one position. Successful SC pairs with a matching LR without intervening writes to the reserved bytes. Failed SC consumes the reservation without changing memory. | Existence of orders for all RTL executions, general preserved program order, devices and external writers. |
| [BOOM issue and retirement](../cold/sail/Whole.md) | A reset-based stream through three issue banks and five physical writes determines completion sources and prevents retiring a dispatch twice. The guarded integer history executes Sail. | Dispatch to issue wiring, operand forwarding and fetch. |
| [BOOM allocator](../cold/sail/Provenance.md) | Three lanes, delayed returns and 16 branch masks imply tag exclusion and grant bounds. Reissued tags have an intervening return. | Correct map connections, no spurious frees, issue and operand conditions. |
| [Rocket instruction delivery](../cold/sail/Advance.md) | Redirects, retries, backpressure, the fetch queue and IBuf preserve the next PC and deliver the uncompressed instruction. | I-cache contents and response contract, projected signal connections, decode and pipeline side conditions. |
| [BOOM lifetime](../cold/sail/Lifetime.md) | A killed ROB occupant cannot retire. Local allocation and port conditions imply lifetime and writeback guards in the integer Sail proof. | General free-list safety, grant identity, source readiness and foreign write exclusions. |
| [Rocket redirects](../cold/sail/Connected.md) | The translated priority mux, tile connection and frontend register capture the correction. The resulting integer retirements execute the program in order under delayed delivery. | Frontend delivery through the I-cache, decode profile and side controls. |
| [External memory](../cold/sail/External.md) | Accepted AW, W and B transfers explain physical updates. A scheduled two-beat read engine satisfies the shared cache's AXI read contract. | Device implementation, fault behavior, external writers and progress. |
| [Dirty publication](../cold/sail/Publish.md) | A resident store history determines the probed bytes. The matching C acceptance forces the shared write before a rival read. Under word stability the receiving load executes with those bytes and its own subsequent updates. | Source residency, probe and FIFO alignment, receipt before the rival transfer and progress. |
| [Memory order](../cold/sail/RVWMO.md) | Accepted finite orders obey the per-byte load value rule. The two-hart trace admits an order preserving every same-hart pair. The relaxed checker also covers buffered stores with explicit fence epochs. | A witness for each reachable RTL execution, general dependencies and atomics, full per-hart ISA histories and infinite progress. |
| [Concurrent acquisitions](../cold/sail/Concurrent.md) | Linked caches exclude competing ownership. Two acquisitions force a probe sample, revocation and per-byte agreement with intervening writes through a subsequent Sail load. | Per-client links, unconditional store publication and architectural memory order on arbitrary traces. |
| [BOOM grant path](../cold/sail/BoomRefill.md) | A successful manager read selects the matching command. Serialized writes determine the response bytes through installation and a later hit. | MSHR lifetime, arbitration and coherent serialization. |
| [Rocket refill](../cold/sail/RocketRefill.md) | A four-beat burst with arbitrary waits determines the new tag and data, the first matching LD and its writeback. | Stable miss identity, coherent memory snapshot, response routing and competing writers. |
| [BOOM ROB](../cold/sail/RobReach.md) | From a reset clock, every architectural commit has an allocating edge, a surviving slot, matching compact payload and a busy-bit explanation. | Correct source of completion and association of the original dispatch with a Sail action. |
| [BOOM resident data](../cold/sail/BoomFresh.md) | An aligned, resident word after installation and a sequence of masked stores agrees with the corresponding Sail RAM through a successful integer hit. | Refill value, residency, execution order and queue conditions for unrestricted cores. |
| [Rocket data path](../cold/sail/RocketFresh.md) | Each byte of an aligned LD hit comes from the latest enabled write to the selected physical cell or its initial contents. | Joint tag and data history, a unique match, store visibility and coherence. |

[`SailBridge.allocatedAgreement`](../cold/sail/Joint.lean) composes the
BOOM allocator and Rocket frontend proofs with `commonRegisters` for
the supported 28-operation integer image. For any two
prefixes with the same retirement count and initially equal architectural
reads, all 32 committed register values agree. The clocks, issue times,
and cancellations can differ. The local BOOM rules and Rocket delivery
and instruction conditions in the table still apply. The theorem does
not assert that either machine eventually reaches a given count.

[ClockControl](../cold/sail/ClockControl.lean) checks the ROB controls,
validity and busy transitions on the five BOOM intervals.
[ClockPipe](../cold/sail/ClockPipe.lean) proves a reachability
result for the sampled Rocket pipeline. [LastStore](../cold/sail/LastStore.lean)
checks the architectural origin of the bytes at both cores' actual return
buses for the recorded runs. For each load it derives the physical
Sail RAM read from the state reached just before that instruction. These results do not imply that arbitrary
core inputs meet the single-cache premises above.

## Reproduce the checks

Start from a checkout with the [native generator tools](../cold/chipyard/GENERATORS.md),
Icarus Verilog including `vvp`, Python, Rust and project Lean available.
Use `make bootstrap` to provision the base tools. Both targets below include
`hybrid-tools`. The first run needs the public source archives and pinned
[Sail dependencies](../cold/sail/README.md). The complete check also needs
zstd and about 3 GiB for the separate Lean 4.29 environment.

| Command | What it runs |
| --- | --- |
| `make verify-rvfi` | Compile one `ChipyardSystem` archive. Elaborate and simulate one Large BOOM v4 and one Big Rocket independently. Run the native Sail model and project Lean on each ISA trace. Record a two-hart BOOM handoff and four atomic handoffs. Inject two RTL faults and exercise 21 input failures. |
| `make verify-sail` | Run the above, elaborate [mixed.yaml](../examples/products/mixed.yaml) from the same archive, compare the simulation and product ALUs in Lean, compose the ten witnesses with the generated model and check the ordinary and atomic two-hart orders, DCache reservations and Sail actions. |
| `make verify-fabric-proofs` | Exercise the native graph translator, including rejected graphs, and mutate the manager, shared cache and interconnect. |
| `make verify-private-cache` | Generate the 64-hart BOOM product and run the private-cache RTL mutation tests. |

The generator lives at `build/generators/rvfi.fcgen`. Reuse that file
for another program without recompiling any Scala or native generator.
Run from the checkout root after either retirement target.

```sh
for core in boom rocket
do
  python3 tests/rvfi.py --generator build/generators/rvfi.fcgen \
    --core "$core" --hex examples/rvfi/loads.hex --count 13 \
    --out "build/rvfi/$core.txt"
  target/release/fc verify-rvfi --program examples/rvfi/loads.hex \
    --trace "build/rvfi/$core.txt" --count 13 \
    --out "build/rvfi/$core.lean"
  .tools/lean/bin/lean -DwarningAsError=true "build/rvfi/$core.lean"
done
```

Use one 32-bit little-endian instruction per line as eight hexadecimal
digits in ordinary word notation. The dynamic count excludes the three
boot instructions. Set it explicitly for branches or loops. The checker
defaults to the number of image words. The program and requested count
must each fit within 16,384 words or steps. The simulation additionally
has a 20,000-cycle timeout. Large witnesses can reach Lean resource limits.

The [Rust checker](../src/rvfi.rs) constructs an ELF64 image containing
the same three reset instructions at `0x10000` and the program in 64 KiB
of initially zeroed RAM at `0x80000000`. It relocates the simulator ROM,
checks the simulator version, and runs with instruction, memory, register
and trap tracing enabled. It matches fetches to instructions, decodes
memory actions and writebacks, then compares every field. Failures report
the first discrepancy. A successful check atomically publishes a standalone
Lean source after Lean accepts it with warnings treated as errors.
Replaying that source verifies the embedded lists. Rerun both commands
to reproduce the lists from RTL and the oracle.

## Observation boundary

The [test harness](../tests/rvfi.sv) instantiates one native tile, a
negotiated TileLink fabric and a stalling RAM. The normal SoC retains its
own boot ROM. Simulation uses a small reset trampoline and deterministic
initialization. The taps are passive simulation code outside the synthesis
file list. They emit one line per valid retirement, in lane order.

```text
RVFI order pc_rdata insn rd_addr rd_wdata mem_addr mem_rmask mem_wmask mem_rdata mem_wdata
```

Each value is hexadecimal without a prefix. Order starts at zero and
includes reset. Read and write masks count bytes from the effective address,
data are right-aligned and inactive fields are zero. This is a subset of
RVFI. It omits source register values, next PC, privilege, trap and
interrupt reporting. The checker rejects exceptions, unknown observations,
compressed instructions, loads to x0 in the RTL taps, unaligned transfers
and unsupported opcode classes. It targets ordinary integer operations,
branches, jumps and scalar memory in machine mode. The [two-hart tap](../cold/rvfi/pair.svh) separately handles the atomic
test image, including AMOADD.D, LR.D, SC.D, fences and the hart ID read.
Floating-point, vector and general system instructions remain outside
these observers.

* [Large BOOM v4](../cold/rvfi/boom.svh) has a tied-off trace bus in
  this configuration. The tap saves dispatch PC, instruction and LSQ
  indices by ROB slot. It samples five physical integer write ports and
  checks live LDQ or STQ identity against each architectural commit lane.
* [Big Rocket](../cold/rvfi/rocket.svh) observes retirement and integer
  writeback in WB. It checks the physical register-file enable, index
  and data, latches S1 store data and rejects unmatched late writes. Both taps reconstruct active load bytes from the committed
  register value. That field provides no independent observation of the
  original cache response.
* [RVFIOrder](RVFIOrder.sv) assigns the three lane ranks. The
  [transition proof](RVFIOrder.lean.in) covers holes, simultaneous
  retirement, reset, and cumulative counts modulo 2⁶⁴. It starts with
  arbitrary register state and a reset edge.

[The regression](../tests/rvfi_regression.py) writes program, observations
and Lean evidence under `build/rvfi/regression/{boom,rocket}/`. Each tile
retires 407 instructions including reset. Each pair of runs must agree
with one another and with their respective Sail executions.
[Paired](../cold/sail/Paired.lean) independently derives prefix
agreement from the two replay proofs at any common retirement count.
It requires both logs to pass their own ISA checks, with ordinary
memory routing for the shared Sail state. The combined regression audits
1,047 declarations for unfinished proofs. This still relies on the Sail
platform declarations, native evaluation and bit-vector certificates
reported by the audit.

The [two-BOOM replay](../cold/sail/Concurrent.md#replay-with-two-real-boom-tiles)
uses the same generator's BOOM tile and an eight-slot manager. Lean
checks the successful dirty transfers through shared command RAM and
the receiving D payloads across 1,043 clocks. These are bus observations.
They add no retirements to the single-hart ISA counts.

| Program | Events per tile | Exercise |
| --- | ---: | --- |
| Loads | 16 | Doubleword store and load, signed and unsigned bytes, byte overwrite, unsigned halfword and register arithmetic |
| Cold | 13 | Cold load, register arithmetic and bitwise operations |
| Wrap | 166 | Forty store/load iterations, taken and fall-through branch, queue and ROB reuse |
| Overlay | 19 | Overlapping byte, halfword, word and doubleword stores, then loads from two lines |
| Pressure | 193 | Dirty evictions and reloads across 13 congruent lines |

The two corrupted designs flip Rocket store data and alter BOOM integer
writeback. The checker must reject them at orders 5 and 7 respectively.
[Input regressions](../tests/rvfi_contract.py) also require that a rejected
check preserve the previous certificate. The checker rejects output
paths that would overwrite the trace or program. Separate proof tests
require Lean counterexamples after changing either ALU output or
corrupting the first retirement-lane increment.

## Register instruction refinement

`make verify-sail` also checks the following scalar RV64I families on
arbitrary register contents. This part uses the mixed product directly
and needs no input trace.

| Opcode | Operations | Proof of RTL arithmetic and control |
| --- | --- | --- |
| OP `0x33` | ADD, SUB, SLL, SLT, SLTU, XOR, SRL, SRA, OR, AND | [IntegerHW](../cold/sail/IntegerHW.lean) |
| OP-IMM `0x13` | ADDI, SLLI, SLTI, SLTIU, XORI, SRLI, SRAI, ORI, ANDI | [ImmediateHW](../cold/sail/ImmediateHW.lean) |
| OP-32 `0x3b` | ADDW, SUBW, SLLW, SRLW, SRAW | [WordHW](../cold/sail/WordHW.lean) |
| OP-IMM-32 `0x1b` | ADDIW, SLLIW, SRLIW, SRAIW | [WordHW](../cold/sail/WordHW.lean) |

The [view definitions](../cold/sail/IntegerViews.json)
name the exact signals and widths. The generic CIRCT translator follows
the hardware between these boundaries and writes
`build/rvfi/IntegerViews.lean`. Python only supplies the view bindings
and RTL fault injections. The [Rocket observation wrapper](../cold/sail/RocketObserve.sv)
concatenates existing ID wires for inspection outside the core. Views
of an unchanged file and harness share a CIRCT lowering. Each slice
retains its own named cuts. Mutated inputs are lowered independently.

The hardware lemmas quantify over every legal encoding of the listed
operations. This includes register aliases, x0, shifts with high source
bits set and signed comparisons across the sign boundary. For word
operations the hardware must ignore the high 32 operand bits, use a
five-bit shift amount and sign-extend the result. The full-width shifts
use six bits. Both ADDI and ADDIW accept all 12-bit immediates.

| Boundary | Lean checks | Open integration obligation |
| --- | --- | --- |
| BOOM DecodeUnit | Required source indices, destination, ALU width and function, operand selectors and the ADD-from-x0 move flag | Non-interrupt, non-SFB input. The harness connects decoded fields to the arbitration register. Rename and issue remain open. |
| BOOM ALUExeUnit | `exe_imm_data.next` from the decoded short immediate or packed 20-bit field. The result must equal the sign-extended 12-bit immediate. | The harness returns the decoded packed field at the immediate register-file response. Allocation, storage and timing remain open. |
| BOOM ALUUnit | Actual response data including move selection and the instantiated ALU | Supply uncompressed, non-SFB micro-ops and architectural operand values. The proof uses the x0 invariant from the reference register file. |
| BOOM ALUExeUnit pipeline | Arbitration to register read to EX control transfer, unforwarded operand selection, ALU instance connections and enclosing response data | The harness sets integer operand types, disables the four forwarding lanes and supplies register data. Validity, replay, kill and physical register identity remain open. |
| Rocket ID | One source read for immediates, two for register operations, integer write enabled. CSR, FP, JAL/JALR, memory, divide and AMO controls clear. | The instruction buffer supplies an uncompressed word and its rs1 field. |
| Rocket ID to EX | On acceptance, the ALU width, function, operand selectors, immediate selector, instruction, compressed flag, valid and exception registers. On kill, payload hold and valid and exception clear. | The stall and kill decision, interrupt, replay and external faults remain explicit inputs. |
| Rocket EX | The operand muxes, immediate expansion, bypass choices (zero, MEM, WB, cache), ALU input pins and ALU output using the transferred EX controls | The mixed program supplies unforwarded architectural values at the EX operand registers. Dependencies and bypass selection remain open. |
| Rocket EX to MEM | Instruction, result, PC, control transfer and the next values of MEM valid, replay, exception and interrupt | The accepted EX instruction has no pending replay or interrupt. An older redirect and the status of a preceding load are supplied at the boundary. |

[IntegerStep](../cold/sail/IntegerStep.lean) proves that the generated
`encdec_forwards` encoder reproduces every word in scope. It reduces
the generated `execute` and `execute_RTYPE` actions to reads and a
successful write of the translated hardware result, including the
discarded write to x0. The `sequence_ok` theorem composes arbitrary
finite lists of these operations. It carries the register file forward
after each instruction, using a reference register-file harness for
BOOM and unforwarded EX operands for Rocket. The single-step Rocket
lemma separately permits forwarding when the chosen values equal
the architectural sources.

[IntegerDecoder](../cold/sail/IntegerDecoder.lean) factors the generated
backwards decoder using definitional equality. It proves dispatch for
every encoding in scope. Four ADD encodings with rd and rs1 equal to x0
and rs2 in x2 through x5 select higher-priority Zihintntl hints. The
proof checks that the generated hints retire without a register write,
agreeing with the discarded ADD result. For the other encodings the
decoder returns the exact R-type instruction.
The [register_program theorem](../cold/sail/IntegerChecks.lean)
covers every finite sequence of the ten operations. It starts from
`setupState` with arbitrary register contents subject to x0, runs the
generated decoder and dispatcher, and advances PC and nextPC by four
after each operation.
It feeds the words directly, so instruction fetch, hazard selection
and actual retirement are outside this proof. The same file checks
two freshly translated RTL mutations that route rs2 to the left
operand. Lean verifies that ADD(1,2) changes from 3 to 4 in both cores.

[ImmediateStep](../cold/sail/ImmediateStep.lean) and
[WordStep](../cold/sail/WordStep.lean) check the generated forward
encodings and the actions `execute_ITYPE`, `execute_SHIFTIOP`,
`execute_RTYPEW`, `execute_ADDIW` and `execute_SHIFTIWOP`.
[ImmediateDecoder](../cold/sail/ImmediateDecoder.lean) and
[WordDecoder](../cold/sail/WordDecoder.lean) identify their actual
positions in the generated backwards decoder. The proof checks
earlier guards, including load and store before the word operations.

For BOOM, [PipelineHW](../cold/sail/PipelineHW.lean) starts at the
arbitration registers. It composes two successive clock edges from the
translated next-state equations. `boomRead` transfers the control fields to
register read. `boomTransfer` and `boomSources` drive EX control, immediate
and operand registers. `boomResponse` follows the actual ALU instance to
`io_alu_resp_bits_data`. The mixed proof uses this path for every BOOM
step, including the cases where immediate and register operands have
different selectors. The result concerns the data carried by this path,
conditional on the harness inputs above. It does not establish that this
instruction survives arbitration or retires.

For Rocket, [RocketHW](../cold/sail/RocketHW.lean) uses the actual
next-state equations of nine EX payload and status registers. The [stage probe](../cold/sail/RocketStage.sv)
exposes the existing `ctrl_killd` net. The `transferR`, `transferI`
and `transferW` theorems quantify over every prior value of those
registers. They assume a clear kill signal, no interrupt, replay,
breakpoint, instruction fault or externally reported decode error, and
the low 32 bits of the reference ISA mask. They prove a valid,
exception-free EX payload including the function and selectors.
`killed` checks the other kill setting for arbitrary instruction bits
under the same external conditions. The mixed theorem uses the accepted
payload directly at the EX muxes. For the retirement proof,
`retireCtrl_ok` checks six more EX registers against ID for every
prior value and accepted integer encoding. They carry integer write
enable, memory, CSR, floating-point, JALR and divide controls.

The [MEM status proof](../cold/sail/RetireHW.lean) follows the next
values of four more registers into the WB transition. For an accepted,
nontrapping integer operation without an EX replay or interrupt,
`status` proves exactly when the instruction reaches MEM. An older
[redirect](../cold/sail/RocketRedirect.sv) clears both valid and replay.
Otherwise, a load-use dependency on a WB memory operation with no
response causes replay and clears valid. In all other cases valid is
set and replay is clear. Both exception and interrupt are clear.
`clearPath` excludes the redirect and load-use conflict when proving
retirement. The logic that produces the redirect and identifies the
dependency remains outside this slice.

The Rocket process retains control flow after standard CIRCT lowering.
The [clocked slice translator](../cold/direct/clocked_slice.h) checks
the single direct rising edge, the disabled initial and falling-edge
drives, and one nonblocking driver per selected register. It follows
branch arguments through acyclic control flow and builds multiplexers
for both value and enable. The previous register value is mandatory for
the hold case. The translator rejects hidden state across waits and
unsupported control flow. It does not prove embedded RTL assertions.
The regression changes the Rocket process to a falling edge and removes
one register input in separate runs. Both translations must fail for
the intended reason.

The [mixed_program theorem](../cold/sail/MixedChecks.lean) permits
arbitrary finite interleavings of all four families and a fresh BOOM or
Rocket environment for each instruction. It carries the updated register
file and both PC registers through every step. It also checks the Rocket
ID read and write controls and the canonical Sail forward encoding at
each step. As above, instruction words and architectural operands are
supplied directly. Mixing environments tests the same architectural
contract on either unit. It does not model inter-hart communication.

One opcode overlap matters. The generated profile dispatches ORI with
rd = x0 and immediate bits 4–0 equal to 0, 1 or 3 to Zicbop prefetch
before integer decode. The `prefetch_cases` theorem characterizes exactly
this guard. The ordinary ORI ALU and forward-encoding lemmas cover those
words. The mixed dispatch theorem excludes them because the prefetch
action can invoke address translation. Regression cases check this
boundary and the distinction between SLLI and SLLIW at shift 32.
Fault witnesses also expose the swapped operand on ADDI and ADDW,
and an independently mutated BOOM short-immediate sign extension that
turns −1 into 31.

## Retirement histories

The [retirement bindings](../cold/sail/RetireViews.json) describe the
three Rocket and three BOOM views used alongside the integer views.
The [runner](../tests/sail_retirement.py) expands each ROB bank into
its named one-bit inputs and checks the three instantiated execution
lanes against their standalone module views. CIRCT follows the selected
nets and register updates. The emitted functions are in
`build/rvfi/RetireViews.lean`.

### Rocket

[RetireHW](../cold/sail/RetireHW.lean) connects the EX result, decoded
control registers, instruction and PC through MEM and WB. `intact`
proves the WB tuple for an accepted integer operation under
`clearPath`. That condition excludes an older flush, redirect, unresolved
load-use conflict, replay request and exception return. The harness also
fixes the non-integer, fault and interrupt controls for this path.
`rocket_ok` checks CSR retirement and register-file arbitration for
symbolic WB side inputs, including competing responses. The physical
file has 31 cells and uses the complement of the destination index.

[rocket_step](../cold/sail/RetireStep.lean) excludes a competing integer
memory response and relates the sign-extended 40-bit PC to the reference
PC. A negative acknowledgement suppresses this observation. Otherwise
the retirement write agrees with Sail, including a discarded x0 write.
The result depends on the architectural operands at the EX register cuts
and the instruction acceptance conditions above. The proof leaves the
logic producing those operands, dependencies and external controls open.

### BOOM

[RetireLanes](../cold/sail/RetireLanes.lean) composes decoder and
register-read outputs with each instantiated ALU execution path.
`Attempt.fromExe` allows any execution lane and any commit lane.
It derives the response and physical write from the selected ALU
with a valid integer issue. The other two ALU responses are arbitrary.
`slots` checks all 32 ROB rows across three banks. It accounts for
busy, exception, predication, head position, earlier lanes, stalls,
mispredicts and commit blocking. `fields` checks the two levels of
destination bypass and the fallback row. `boom_step` tracks the written
physical value through an arbitrary list of intervening writes.

The caller identifies the surviving instruction and PC, provides the
correct architectural operands, relates the physical and logical
destinations to the ROB metadata and excludes overwrites of the live
physical cell. These conditions still need an invariant over allocation,
rename, speculative execution, recovery and reuse. The physical file is
modeled by a function updated from observed write ports.

### From observations to program execution

[History.refines](../cold/sail/RetireTrace.lean) applies to any finite
list of these attempts. A quiet observation leaves the reference state
unchanged. A visible event requires a legal word at the current image PC.
The theorem proves consecutive mathematical order numbers, executes
`Sequence.run` for exactly the visible count and relates the resulting
Sail PC, next PC and all 32 registers to the final reference machine.
Sail reads its own PC and immutable program image. It takes no event
values as inputs. `History.agree` proves agreement on PC and registers
for two such histories with equal retirement counts from the same image
and initial architectural state. Their quiet observations can differ.

The [paired witness](../cold/sail/RetireLanes.lean) constructs a BOOM
commit from a live ROB head and a Rocket negative acknowledgement
followed by a successful retry, for any supported instruction under
the stated Rocket conditions. The resulting register files agree.
This exercises the cuts without establishing reachability from reset.
One observation represents one lane. Simultaneous retirement still
needs a proof of instruction identity and lane ordering, and the
mathematical rank here is separate from the 64-bit RVFI counter.

[Six negative witnesses](../cold/sail/RetireFaults.lean.in) distinguish
mutated RTL from the original functions by evaluation. They alter Rocket
MEM data, WB instruction and RF address, plus BOOM physical write data,
ROB predication and the logical destination. No mutation changes a
published product.

## Pipeline reachability and operand provenance

Run `make verify-sail` to regenerate these cuts from the mixed product,
run the native Sail comparison, and check the Lean modules in a new
module directory. [The runner](../tests/sail_refinement.py) prints the
combined axiom set and rejects dependencies on unfinished proofs.
The proofs use two-state bit vectors, including native
decision procedures. Generic CIRCT translation, the choice and wiring
of cuts, RAM semantics and the generated Sail model remain trusted.

The following results use the 28-operation `Mixed.legal` predicate.
They strengthen the single-instruction contracts above.

| Lean result | Hardware statement | Remaining conditions |
| --- | --- | --- |
| [Reach.source](../cold/sail/Reach.lean) | A Rocket retirement at cycle t+3 came from an accepted decode at t with the same PC and instruction, including when other instructions stall or replay. | The integer writeback data claim also requires the legal word and no colliding response. |
| [Reach.generated](../cold/sail/ReachOperands.lean) | A Rocket stream with bubbles or consecutive issues agrees with the Sail register image after n+3 clocks. The transition feeds back 29 fields, the physical file and the translated execute result. | A clean empty start, regular inputs and the program image at decode. Four bubbles with a clean final edge establish the initial pipeline condition. Start the comparison with the post-drain file. |
| [BoomReach.refines](../cold/sail/BoomReach.lean) | The reset rename maps, a free tag and an initialized file suffice for a serial schedule of any finite length. The proof derives source values and maintains two map banks. | The schedule chooses tags and ready head metadata. No competing writes or recovery. |
| [BoomReach.reversed](../cold/sail/BoomReorder.lean) | Two independent reads can issue before the older write, with younger writeback first and both retirements in order. | Two distinct free tags. The younger source fields exclude the older destination. |
| [Reach.filesAgree](../cold/sail/CoreAgreement.lean) | Both physical files agree through their architectural read functions on the same prefix, with bubbles removed for BOOM. | The clean Rocket and serial BOOM conditions above. The retirement count is derived. |

See the [Rocket operands](../cold/sail/RocketOperands.md),
[clock induction](../cold/sail/Reach.md) and [BOOM operands and map updates](../cold/sail/BoomOperands.md).
The tests alter the Rocket bypass selector and physical read address
and cross BOOM source tags and register responses. The Rocket tests
establish changed behavior in Lean. The BOOM tests require the native
translator to reject unequal replicas.

These projections leave open the refinement from every reachable
whole-tile state, general speculation and memory ordering, instruction
fetch, traps, privilege changes, and the remaining instruction classes.

## Speculative execution and scheduler reachability

| Lean result | What is checked | Inputs that remain explicit |
| --- | --- | --- |
| [Issue.priority and Issue.payload](../cold/sail/Issue.md) | The least eligible slot wins and supplies the tags, branch mask and ROB index. The three 16-slot banks agree on the translated logic. | Slot contents, control and readiness. |
| [Issue.allRoutes and Issue.withinThree](../cold/sail/Dispatch.lean) | After reset and any finite input history every lane has a unique bank. A continuously offered lane sees ready within three observations. | The bound requires no intervening reset and one bank continuously ready for the lane. |
| [Issue.scheduled](../cold/sail/Issue.lean) | A reset and dispatch sequence reaches two writers that issue in reverse order. Their actual accepted tags drive the ALU and file proof against Sail. | Instruction association, unrelated traffic and ready retirement inputs. |
| [Checkpoint.delivered and Checkpoint.protectedTag](../cold/sail/Checkpoint.md) | Capture of all checkpoint rows, tag transport through stalls, protection against overwrites and restoration after younger requests. | Decode acceptance and branch resolution conditions. |
| [Speculation.refines](../cold/sail/Speculation.md) | After arbitrary discarded attempts, the filtered observations have consecutive orders and the recovered architectural file agrees with Sail. | A blocked oldest entry, the initial map, no concurrent returns, a valid held grant and serial survivors. |
| [Recovery.refines](../cold/sail/Recovery.md) | Rocket derives operand provenance through overlapping execution, replay and redirects. Only surviving words must be supported. | Empty start, isolation from other writers, valid image and PCs for survivors. |
| [Recovery.files](../cold/sail/RecoveryAgreement.lean) | Derive a program from projected Rocket retirements. Run that program on the recovered BOOM file. Both architectural read functions agree. | Both sets of conditions above. |
| [Issue.afterRecovery](../cold/sail/DiscardedIssue.lean) | A masked scheduler winner writes p32. Both files agree after recovery and two dependent ADDIs. | A particular dispatch and redirect sequence. Rocket's two discarded words are arbitrary. |

The general BOOM window and the finite scheduler examples have different
quantifiers. The induction permits any sequence of discarded words at
its input. The scheduler witness shows one such accepted write. Proving
that every reachable scheduling decision preserves the ISA relation
requires additional invariants and a full-tile transition relation.

## Mixed integer and memory schedules

[Interleave.agree](../cold/sail/MixedSchedule.lean) compares two
independently scheduled, single-hart runs. BOOM may carry unfinished
jobs between integer blocks. Rocket may retry or redirect. Both may
sample memory speculatively, cancel tags and drain eligible stores.
At equal retirement counts they agree on PC, all mapped register reads
and every word initialized or stored by either run. The induction
establishes agreement with the same generated Sail execution. See
[how blocks compose](../cold/sail/MemoryTrace.md) for the exact guards.

The [BOOM schedule proof](../cold/sail/Schedule.md) covers arbitrary
finite sequences of the window rules. The [memory datapaths](../cold/sail/MemHW.md)
use translated logic from the mixed product. The [Sail RAM proof](../cold/sail/Memory.md)
derives reads and updates of its byte map. Memory retirement uses a
quiescent integer boundary. The remaining work includes deriving the
rules from unrestricted tile clocks, proving physical access permissions,
handling other instructions and faults, and modeling concurrent harts.

## Checking the whole-tile observations

[Clock replay](../cold/sail/ClockReplay.md) uses raw post-reset clocks
from Icarus, including bubbles and cycles with no retirement. The mixed
product supplies the translated logic for BOOM ROB readiness and LSU
selection, Rocket decode through WB, and the retirement counter. Lean
checks each mask against the observed outputs, then checks state
continuity across adjacent edges in `*_rob` and `*_pipe`. Dispatch,
writeback, memory owner and store timing checks reconstruct the events
without consulting the ISA result. The generated `*_clocks` proofs cover
each prefix, including a cut between two active BOOM lanes. They derive
load data and the post-store byte map under a flat RAM routing condition.
Each `*_fresh` theorem connects the physical return to the most recent
covering store for each byte and Sail's pre-load RAM. The
[breakdown by source](../cold/sail/ClockReplay.md) counts all 206 loads.
[The refill proof](../cold/sail/ClockReplay.md#refill-and-writeback-observations)
uses separate samples of cache requests, writebacks, returns and data
array writes. Its `*_refills` theorems reconstruct the store history of
each beat and prove the effect of intervening stores on later loads.

The symbolic results behind the schedule rules have different scopes.

| RTL boundary | Result | Remaining input |
| --- | --- | --- |
| [BOOM ROB and integer ports](../cold/sail/WindowRTL.md) | All 96 busy equations, surviving ALU completions and tracked job readiness at commit | Index lifetime and association with the pending instruction |
| [BOOM LSU and DCache](../cold/sail/QueueRTL.md) | Success provenance for all 24 LDQ entries, response wiring, conflict detection and sticky failure through reuse | Valid lifetime, forwarding selection, response freshness and later squash |
| [Rocket pipeline and DCache arbiter](../cold/sail/PipeRTL.md) | Owner routing, retry, WB effects and scoreboard hazards after reset | Upstream control, matched WB instruction and hit data |

These proofs and simulations leave a gap between reachable whole-core
states and the local schedule hypotheses. For example, the LSU projection
cannot distinguish two response tags differing only in bit 5. A lifetime
invariant must exclude an old response after reassignment. Replay checks
all six pointer bits and rejects a wrap-bit mutation. This stronger
check succeeds on the recorded intervals. The alias result alone does
not demonstrate a failing execution.

## Proof chain and assumptions

1. The [generic translator](../cold/direct/README.md#translating-circt-modules-to-lean) imports SystemVerilog
   through the CIRCT C++ API or reads HW MLIR. It works on typed operations
   in memory. [The module registry](modules.json) fixes complete input,
   output and register interfaces. Order matters for positional bindings.
   Both ALUs, the retirement counter and BOOM's registered forwarding
   selector enter as whole modules. The same translator also checks
   [cache and interconnect hierarchies](Fabric.md#direct-hardware-translation).
   Some other proofs still use Python to select and connect smaller graphs.
2. [IntegerALU](IntegerALU.lean.in) proves the full-width scalar ALU
   equations. [Exports](../cold/sail/Exports.lean) compares every output
   for arbitrary inputs across the Icarus and mixed-system lowerings.
   [Refinement](../cold/sail/Refinement.lean) specializes Sail's decoded
   register and immediate instruction actions for ADD, SUB, XOR, OR,
   AND and ADDI. Register indices and operand values are arbitrary.
   The standalone ALU result assumes correct operands and control signals.
   The [register proof](#register-instruction-refinement) checks additional
   decoding and bypass logic in the mixed product.
3. [RVFI](RVFI.lean) checks nonempty, contiguous observations, field
   validity and exact list equality. Its `extend` function is also used
   by the BOOM hit, miss and forwarding proofs. The generated
   `build/rvfi/GeneratedCheck.lean` instantiates the
   [Sail bridge](../cold/sail/Bridge.lean) for each accepted witness.
   The extension lemma holds for all data, sizes and sign modes.
   `load_step` requires the matching successful virtual memory read.
   `store_step` requires the source register value, matching bytes and
   non-exceptional virtual write return (either Boolean in `.Ok`).
   The [BOOM port proof](../cold/sail/LoadPort.lean)
   also composes the hardware `format_full` lemma directly with
   `execute_LOAD`, independent of any trace. It proves the LDQ tag and
   formatted data for a valid aligned read. Executing the corresponding
   Sail instruction requires a successful virtual read of the selected
   bytes. The build prints the axiom dependencies, including the model's
   external platform operations and the native bit-vector certificate checks.
4. [Address replay](../cold/sail/Addresses.lean) starts with x0 known and
   all other registers unknown. For each load and store it recomputes the
   effective address from the latest preceding write to the base register
   and the sign-extended immediate. Each observed address also has to
   equal the native simulator's address. This check uses the register
   history in the trace.
5. The [architectural replay](../cold/sail/Sequence.lean) starts at the
   boot ROM with zero registers and a zero-initialized data address space.
   It checks the successor, register effects, computed addresses and
   selected bytes. The [decoder proof](../cold/sail/Decode.lean) checks
   every static word against generated `ext_decode` and `execute` in the
   machine-mode profile. The proof reuses three kernel-checked factors of
   the imported decoder to limit per-word cost. It rejects wrong decode,
   arithmetic, store bytes, stale loads, a wrong branch successor, an
   incorrect instruction image and writes to x0.
6. [MachineState](../cold/sail/MachineState.lean) constructs a Sail
   register map, sets PC and nextPC, and proves the extension checks and
   successful jumps. [ProgramRefines](../cold/sail/Execution.lean) combines
   the static image and dynamic observations. For any starting state with
   the specified profile, PC and register contents, each successful step
   agrees on all 32 registers and the successor PC. The instruction
   runner reads its word from the image using the Sail PC. It takes no
   recorded event as input. The generated `*_boot` proofs run the ROM
   and AUIPC without platform assumptions. The full programs retain the
   [virtual memory conditions](../cold/sail/README.md#platform-conditions-and-remaining-proof-obligations).
7. [Path.simulates](../cold/sail/Stuttering.lean) requires a local relation
   between a transition system and the architecture. A quiet transition
   preserves the relation. A retirement must fetch the correct word,
   match the predicted effects and preserve the relation to the successor
   state. Under those local hypotheses every finite path matches a Sail
   execution. `Loop.any_path` and `Loop.arbitrary_length` prove an instance
   with arbitrary stalls, starting accumulator, wraparound and retirement
   count. The transition computes its event and next state from the
   product ALU. The loop contains no memory operation. Applying this
   theorem to complete tile state requires separate proofs of the local
   obligations through decode, speculation, ordered commit and memory.
8. [Cycles.simulates](../cold/sail/Lanes.lean) combines the actual
   translated `RVFIOrder.ranks` with the local simulation theorem. It
   linearizes valid lanes 0, 1 and 2 across any finite list of post-reset
   cycles. Rank at list position `i` is `(initialCount + i) mod 2^64`.
   A zero mask emits nothing. The [clock interface](../cold/sail/README.md#sparse-retirement-and-64-bit-order)
   requires correct order wiring and a decomposition of simultaneous
   retirement into local architectural transitions. [PacketLoop](../cold/sail/PacketLoop.lean)
   discharges that interface for arbitrary masks on the emitted-ALU loop,
   with Rocket restricted to lane 0. The [checks](../cold/sail/PacketChecks.lean)
   exercise sparse rank wrap and reject bad orders. The proof does not
   establish lane independence or ordering for the complete physical ROB.
9. [ScalarExecution](../cold/sail/ScalarExecution.lean) separately proves
   the successful execution and matching bytes for every checked prefix.
   The initial data memory is seeded at the tracked words. At each memory
   operation the platform must forward plain physical RAM effects through
   the generated virtual address function. See [the routing contract](../cold/sail/ClockReplay.md#from-memory-observations-to-bytes).
10. Project Lean 4.19 checks the published product and standalone traces.
   [The isolated model build](../cold/sail/setup.sh) recompiles shared
   sources under Lean 4.29. No compiled module crosses toolchains. Native
   Sail 0.17.1 and the generated RV64D library are independently pinned.
   Their equivalence is unproved.

The trusted boundary includes CIRCT import and translation, ordinary
two-state RTL semantics, the observation taps, trace decoding, simulator,
model generation and the Lean toolchains. Raw log replay uses
`native_decide` and trusts Lean's native compiler. The full dispatcher's printed axiom set includes
external platform and floating-point declarations, even for these integer
programs. The instruction runner uses an immutable image and excludes
asynchronous traps, instruction-side address translation and self-modifying
code. Whole-processor refinement, all-hart RVWMO, unconditional latest-data
correctness and liveness remain open. See the separate
[fabric assumptions](Fabric.md#assumptions-and-limits).

## Extending coverage

For another supported hardware module, declare exact port widths, register names and a
Lean property template. Bind its emitted filename and any mixed-system
rename. Include the proof in the required manifest set and exercise a
semantic mutation. The translator follows static instances and
supports [restricted array and memory operations](../cold/direct/README.md).
Unsupported operations or clock patterns fail translation. For a new CPU, supply a tap that correlates actual
retirement, writeback and memory identities. Reuse the trace checker and
add a negative test that changes the RTL while preserving the observer.
For a new instruction class, extend the tap, parser and Lean field
contract together and identify the matching generated Sail action.

The [cold benchmark](../cold/chipyard/GENERATORS.md#measuring-cold-compilation-and-generator-reuse)
includes the fresh product proofs on both sides. The additional Sail
tool bootstrap, simulation and separate model composition are verification
regressions outside those timings.
