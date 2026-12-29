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
immediate. The memory action theorems assume a Sail state. They do not
prove that consecutive states correspond to the observed register history.

These conditional steps do not independently prove address translation,
decode, precise exceptions, operand selection, load queue identity or
the origin of each returned byte across harts. A complete implementation
proof still has to discharge those obligations over RTL executions.
See [the fabric proof boundaries](../../formal/Fabric.md#assumptions-and-limits).

The bridge prints its axiom dependencies on every run. The generic ALU
theorems and `load_value` use only `propext`, `Classical.choice` and
`Quot.sound`. Through the generated virtual memory model, the load
and store steps also mention `plat_term_write`,
`sys_enable_experimental_extensions`, and respectively
`load_reservation` or `match_reservation`. These come from the model's
external platform declarations. Instantiating the generic ALU theorems
with RTL lemmas additionally depends on the tactics used for those lemmas.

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
