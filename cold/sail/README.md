# Sail RISC-V and Lean 4

The integration uses two independent artifacts. The executable oracle
produces instruction observations for the JVM-free simulator tests. The
generated RV64D model supplies Lean definitions for the
[bridge proofs](Bridge.lean). The models are pinned separately. Passing
the trace check does not certify equivalence between these snapshots.

For the full [hardware workflow and trace format](../../formal/Sail.md),
run `make verify-sail`. Use `make verify-rvfi` for the executable model
and standalone Lean certificates. The setup commands below are useful
for independent model development.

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

| Dependency | Pin and purpose |
| --- | --- |
| [riscv/sail-riscv](https://github.com/riscv/sail-riscv/releases/tag/0.17.1) | Native simulator 0.17.1, [BSD-2-Clause and dependency notices](https://github.com/riscv/sail-riscv/blob/0.17.1/LICENCE). |
| [opencompl/sail-riscv-lean](https://github.com/opencompl/sail-riscv-lean/tree/51c635c460125ac87955d061fcd902ce03b8011f) | Generated Lean RV64D definitions. The upstream workflow translates the official RISC-V Sail model. |
| [rems-project/lean-sail](https://github.com/rems-project/lean-sail/tree/079463134b9c50450b8393e1566a09fc492a34d9) | Sail runtime at the model's locked revision. The setup script points Lake at this local copy. It leaves generated Lean sources untouched. |
| [Lean 4.29.0](https://github.com/leanprover/lean4/releases/tag/v4.29.0) | Compiler pinned by the generated model. The core build keeps its own [toolchain](../../lean-toolchain). Only source files cross the version boundary. |

This path downloads generated definitions. It requires neither OCaml
nor a local compiler for the Sail specification language. It compiles
those definitions with Lean. The generated model and its runtime are
external dependencies, not vendored source or pre-elaborated hardware.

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

## Bounded ISA refinement

[Sequence.lean](Sequence.lean) proves `SailBridge.Sequence.refine` by
induction over retirement lists. [The regression](../../tests/sail_refinement.py)
instantiates it for each CPU and workload in
`build/rvfi/GeneratedCheck.lean`. Run `make verify-sail` to regenerate
everything. With the mixed product and RVFI regression artifacts present,
`python3 tests/sail_refinement.py` reruns just the composition and mutation
checks. Run `cold/sail/setup.sh --lean cold/sail/Sequence.lean` for the
general theorem alone.

| Workload | Retirements per core, including boot | What it exercises |
| --- | ---: | --- |
| Loads | 16 | Signed and unsigned loads, partial overwrite, dependent arithmetic |
| Cold | 13 | Initial zero data, all five binary ALU operations |
| Wrap | 166 | Forty store/load iterations, taken and untaken BNE, reused queue slots |

For example, `BoomWrap_refines` has type
`Refines BoomALU.alu programWrap RVFI.BoomWrap.rtl RVFI.BoomWrap.sail`.
Each such theorem combines three different checks.

1. The emitted ordered RVFI list equals the native Sail observation list.
   Lean checks the length separately and checks every instruction against
   the three-word boot ROM and the independent program image indexed by PC.
2. Lean's `decide` checks a deterministic architectural replay, starting
   at PC `0x10000` with zero integer registers and a zero data doubleword
   at `0x80002000`. From just the instruction and current state, `predict`
   computes register values, branches and memory effects. `matchesEffect`
   checks all observed fields except order, which the shared contract checks.
   `advance` applies the checked register and byte writes, preserving
   unaffected bytes. The next retirement must have the predicted PC.
   These finite checks require no hypotheses about Sail platform behavior.
3. Given the platform conditions below, every accepted step runs the
   corresponding generated Sail `execute_*` action successfully. It produces
   exactly the state of a Sail register commit of the observed result after
   the platform action. The same state is reached when the emitted core ALU
   replaces the arithmetic in ADD, SUB, XOR, OR, AND and ADDI. Other
   operations use the generated Sail action on both sides. `commit_eq`,
   `read_eq` and `advance_registers` connect every index, including x0, to
   Sail's concrete register map and propagate all 32 register values across
   steps. Register operands are derived from that invariant.

The local decoder also handles SLLI, AUIPC, BNE, JALR with destination x0,
the terminal JAL x0,0, and naturally aligned integer loads and stores
within that doubleword. Arithmetic and load destinations must be nonzero.
Unsupported encodings or out-of-window accesses fail the replay. The
negative tests change both observation lists identically. A wrong ADD,
incorrect SD data, a stale LD consistent with its recorded register value,
and an incorrect branch successor still pass list agreement. Lean proves
each fails the independent replay. A changed program word fails fetch.

### Platform conditions and remaining proof obligations

The instruction-action theorem quantifies over any starting Sail state
with matching zero registers and any inter-instruction fetch function
satisfying `Ready`. `Control` requires the architectural PC and link PC
to be set correctly and the landing-pad update to be inert. `Platform`
requires successful generated virtual reads of the independently computed
bytes, successful writes of the computed payload, and successful
`jump_to` on predicted targets. Those platform operations and the fetch
transition must preserve integer registers. The theorem carries the same
Sail state between instructions through that fetch function. It does
not construct a full platform instance satisfying these assumptions.

The proof starts at decoded instruction bodies. Full Sail fetch/decode,
precise exceptions, RTL decode and operand selection, virtual translation,
the RVFI observation wiring and cross-hart freshness remain separate
obligations. These six bounded executions do not establish behavior on
arbitrary programs or a whole-core simulation invariant over RTL cycles.
See [the fabric proof boundaries](../../formal/Fabric.md#assumptions-and-limits).

The bridge prints its axiom dependencies on every run. The generic ALU
theorems and `load_value` use only `propext`, `Classical.choice` and
`Quot.sound`. Through the generated virtual memory model, the load
and store steps also mention `plat_term_write`,
`sys_enable_experimental_extensions`, and respectively
`load_reservation` or `match_reservation`. These come from the model's
external platform declarations. Instantiating the generic ALU theorems
with RTL lemmas additionally uses the printed native `bv_decide` axioms
of the corresponding ALU certificate. The general sequence theorem
carries both sets of platform declarations. The trace replay uses kernel
reduction without a native decision axiom.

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
