# Checking BOOM and Rocket with Sail, RVFI and Lean 4

Use `make verify-sail` to compare retirement from real, generated tiles with
the RISC-V Sail simulator and check selected instruction semantics against
the generated Lean RV64D model. The central distinction is the quantifier.
The retirement check covers the instructions that ran. The ALU equations
hold for all operands. The memory lemmas quantify over successful Sail
memory actions, with explicit hypotheses. The [sequence proof](../cold/sail/Sequence.lean)
connects the observed steps through all 32 Sail integer registers. Its
instantiations cover 390 retirements across six single-hart runs.

## Reproduce the checks

Start from a checkout with the [native generator tools](../cold/chipyard/GENERATORS.md),
Icarus Verilog including `vvp`, Python, Rust and project Lean available.
Use `make bootstrap` to provision the base tools. Both targets below include
`hybrid-tools`. The first run needs the public source archives and pinned
[Sail dependencies](../cold/sail/README.md). The complete check also needs
zstd and about 3 GiB for the separate Lean 4.29 environment.

| Command | What it runs |
| --- | --- |
| `make verify-rvfi` | Compile one `ChipyardSystem` archive. Elaborate and simulate one Large BOOM v4 and one Big Rocket independently. Run the native Sail model and project Lean on each trace. Inject two RTL faults and exercise 21 input failures. |
| `make verify-sail` | Run the above, elaborate [mixed.yaml](../examples/products/mixed.yaml) from the same archive, compare the simulation and product ALUs in Lean, and compose all six witnesses with the generated model. |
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
branches, jumps and scalar memory in machine mode. Floating-point, vector,
AMO, LR/SC and system instructions need separate observers and semantics.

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
retires 195 instructions including reset. The two runs must agree with
one another and with their respective Sail executions.

| Program | Events per tile | Exercise |
| --- | ---: | --- |
| Loads | 16 | Doubleword store and load, signed and unsigned bytes, byte overwrite, unsigned halfword and register arithmetic |
| Cold | 13 | Cold load, register arithmetic and bitwise operations |
| Wrap | 166 | Forty store/load iterations, taken and fall-through branch, queue and ROB reuse |

The two corrupted designs flip Rocket store data and alter BOOM integer
writeback. The checker must reject them at orders 5 and 7 respectively.
[Input regressions](../tests/rvfi_contract.py) also require that a rejected
check preserve the previous certificate. The checker rejects output
paths that would overwrite the trace or program. Separate proof tests
require Lean counterexamples after changing either ALU output or
corrupting the first retirement-lane increment.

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
   The result assumes the correct operands and control signals reach the
   ALU. The decode, bypass and commit networks still need their own proof.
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
5. [Sequence.refine](../cold/sail/Sequence.lean) uses an independent
   program image indexed by PC and a deterministic instruction replay.
   It starts at the boot ROM with zero registers and one zero data
   doubleword. It checks the computed successor, effects and bytes,
   including branches and stores. A second argument relates each step
   to the generated Sail action and preserves the register relation for
   the next step. ADD, SUB, XOR, OR, AND and ADDI use the emitted ALU
   correctness lemmas. Other supported actions use Sail on both sides.
   The induction applies to any witness satisfying the checks. It assumes
   the [platform conditions](../cold/sail/README.md#platform-conditions-and-remaining-proof-obligations)
   for inter-instruction fetch, PC control, virtual memory and jumps.
   There is no theorem that the whole RTL always emits such witnesses.
   The generated checks include wrong arithmetic, store bytes, load data,
   a branch successor and an instruction image mutation. Agreement of
   two equally corrupted event lists cannot discharge these checks.
6. Project Lean 4.19 checks the published product and standalone traces.
   [The isolated model build](../cold/sail/setup.sh) recompiles shared
   sources under Lean 4.29. No compiled module crosses toolchains. Native
   Sail 0.17.1 and the generated RV64D library are independently pinned.
   Their equivalence is unproved.

The trusted boundary includes CIRCT import and translation, ordinary
two-state RTL semantics, the observation taps, trace decoding, simulator,
model generation and the Lean toolchains. Existing Python projections
still select signals inside large cache, fabric and scheduler blocks.
The combination gives bounded differential evidence and universal local
lemmas. Whole-processor refinement, all-hart RVWMO, unconditional
latest-data correctness and liveness remain open. See the separate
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
