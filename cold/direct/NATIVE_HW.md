# When to bypass FIRRTL

Use `fc elaborate --backend hw` to qualify a new module and `auto` for
mixed products. Use `hw-only` when the generation process itself must
never construct FIRRTL. The default remains `fast`.

The operative distinction is the **dialect**. The existing direct compiler
already avoids printing and parsing FIRRTL. It constructs in-memory FIRRTL
operations, then lowers through CIRCT. The new [native builder](native_hw.h)
starts from the same freshly elaborated Chisel events and constructs HW,
Comb and Seq operations directly. The binary is still linked with CIRCT's
FIRRTL libraries for the other profiles. The generator archive contains
no elaborated circuit or equivalence result.

## Using a compiled generator

Install the [native tools](../chipyard/GENERATORS.md) and use one archive
for both configurations. The two invocations generate distinct hardware
and check distinct proofs.

```sh
make hybrid-tools
fc=target/release/fc
mkdir -p build/generators
"$fc" compile-generator --top RotatingXor \
  --sources examples/RotatingXor.scala examples/Lane.scala \
  --output build/generators/rotate.fcgen
"$fc" elaborate build/generators/rotate.fcgen --backend hw \
  --spec examples/products/xor-small.yaml --out build/products/xor-small-hw
"$fc" elaborate build/generators/rotate.fcgen --backend hw \
  --spec examples/products/xor-wide.json --out build/products/xor-wide-hw
```

For a stateful example, use the [masked register](../../examples/ProductRegister.scala)
and its [specification](../../examples/products/register.yaml). The
proof quantifies over the current register bits, reset, write mask and
all other inputs on every edge.

```sh
target/release/fc compile-generator --top ProductRegister \
  --sources examples/ProductRegister.scala --output build/generators/device.fcgen
target/release/fc elaborate build/generators/device.fcgen --backend hw \
  --spec examples/products/register.yaml --out build/products/register-hw
```

| `--backend` or `FC_BACKEND` | Product path | Comparison and failure behavior |
| --- | --- | --- |
| `fast` | Optimized FIRRTL in MLIR | Existing product checks. Default when neither selector is set. |
| `release` | Stock FIRRTL pipeline with pass verification | Reference export with existing product checks. |
| `hw` | Native HW/Comb/Seq | Require native support and a Lean comparison with a **separate fresh** release export. |
| `auto` | Choose per Chisel event stream | Require the same comparison for every native selection. Unsupported streams take `fast`. |
| `hw-only` | Native HW/Comb/Seq | Require native support. Retain ordinary product checks. Skip the reference export and equivalence theorem. |

An explicit option overrides the environment. The [product driver](../chipyard/generator.py)
writes `backend.json` and includes it in the manifest hashes. It records
the requested policy and the selection, top and any fallback reason or
comparison proof for each stage. Look here before attributing a speedup
to native lowering. A Chisel peripheral can use HW while its host tile
uses FIRRTL. The unit of selection is the entire event stream, including
its children. Supplied SystemVerilog and hand-written platform RTL are
outside this selection.

Automatic selection catches only a capability rejection while constructing
the candidate, before SV export. Verifier errors, failed reference builds,
incompatible transition signatures, unsupported proof translation and
failed proofs stop publication. The previous verified product remains
intact. A successful `hw-only` build carries **no equivalence claim**.
Do not transfer a proof between specifications.

## Design and risk assessment

CDE and Diplomacy resolve parameters, tile IDs, edges and device regions
before backend selection. No application of a Chisel constructor changes
when the backend changes. The native evaluator still implements a
[subset of Scala and Chisel](../meta/README.md) and uses some specialized
generator logic. Both branches share that frontend.

| Decision | Benefit | Cost or risk |
| --- | --- | --- |
| Keep in-memory FIRRTL | Existing inference, reset, annotation, memory and validation passes remain available. | Extra IR and traversals can be expensive when types are already final. |
| Construct HW directly | Explicit bit widths and straightforward register and mux graphs. Avoid intermediate FIRRTL assembly, inference and scalarization passes. | The native builder owns expression widths, directions and update priority. An error can produce legal SV with different behavior. |
| Keep a checked reference | Detect discrepancies after actual export, including differences introduced by optimizations. | Two exports, two imports and an additional Lean check cost time. Both translations can share bugs. |
| Select per event stream | Retain unsupported Chisel and third-party behavior on the established path. | One unsupported child can keep a large generator on FIRRTL. There is no automatic speed guarantee. |

### Implemented semantics

* Module ports are flattened recursively through bundles, field flips and
  statically indexed vectors. The builder keeps exact field and index paths
  separate from exported names and rejects flattening collisions. It emits
  real `hw.module`, `hw.instance`, constants and outputs.
* Explicit positive-width unsigned data supports concatenation, bit
  selection, padding, logical and reduction operations, comparisons,
  muxes, widening addition and subtraction, multiplication and static
  and dynamic logical shifts. Widening uses zero extension. A narrowing
  drive takes the low bits. Identical concatenation trees from `Fill`
  become one `comb.replicate` operation.
* Registers use `seq.to_clock` and `seq.compreg`. The current register
  value remains readable while next values are collected. A missing
  update holds the current value. Synchronous reset has priority.
  Child reset inputs may use the abstract type in this synchronous
  subset. An unbound abstract reset on the root is unsupported.
* Each `when` arm inherits the preceding assignments. The join emits
  muxes over destination-width values. A later enabled assignment wins.
  For example, a default hold followed by writes of `a` and then `b`
  yields `second ? b : first ? a : q`. Both enables may be high.
* Wires and child inputs must be fully driven before use. A drive after
  a dependent read is rejected. Static aggregate drives require matching
  leaf paths and compatible flow. Child definitions precede parents.
  The builder verifies the initial IR and enables pass verification.

Use FIRRTL for unresolved widths, zero-width data, signed types, memories,
dynamic subaccess, asynchronous resets, black boxes, invalidation,
verification statements, annotations and more general connection graphs.
The native subset also bounds data widths to 65,536 bits. The full
[pass contracts](https://circt.llvm.org/docs/Passes/) describe work such
as reset and width inference and conditional expansion. Supporting a new
case requires a lowering rule, positive differential tests and rejection
tests for neighboring unsupported cases.

## What Lean proves

For one event stream the two exporter processes share neither an MLIR
context nor an output directory. The [proof driver](../chipyard/hw_equiv.py)
reads both ordered file lists. The [CIRCT translator](circt-lean.cpp)
imports each top with `--transition --signature`, follows its hierarchy
and returns a typed function for every output and register next value.
It also returns a named signature. The comparison rejects different
clock names, data port names, directions, register identities or widths.
It allows declaration reordering. No internal cut points or user-chosen
output projections are allowed in this comparison.

The generated `HWEquiv.lean` (or `HWEquiv_<role>.lean`) includes the
signature, both SV digests and both independently translated functions.

1. `HWEquiv.transition` proves equality of all output and next-state
   bits for every assignment to input pins and current registers.
   It uses definitional equality or bit-vector decision procedures.
2. `HWEquiv.step` groups the results into an output and next state.
3. `HWEquiv.trace` uses induction on an arbitrary finite input list
   to prove equal output histories and final state from any common
   initial state. There is no finite test-depth bound.

This is per-product equivalence in the imported two-state synchronous
semantics. It assumes a common clock edge and corresponding initial
register bits. It does not prove four-state X/Z behavior, timing,
physical initialization, positional port compatibility, synthesis results,
source elaboration correctness, or correctness of the translator itself.
It also does not imply ISA refinement. The separate [Sail checks](../../formal/Sail.md)
address instruction behavior. The shared frontend and CIRCT import
remain trusted. Protection against common errors also depends on the
independent Scala reference, simulator tests and mutation tests.

## Reproduction and coverage

```sh
make verify-native-hw
make verify-generators
make verify-direct
make check-jvm-free
```

[Native HW regression](../../tests/native_hw.py) builds a priority register
with simultaneous writes, narrowing, extension and dynamic shifts. It
also freshly elaborates BOOM and Rocket under the 64-hart configuration.
It extracts leaf records with every body byte unchanged and binds their
abstract reset port to one synchronous bit on **both** sides. An inline
request for a leaf in its parent has no target when testing that leaf as
the standalone top. The fixture rejects other annotations on these
leaves. Production `hw` rejects annotated streams.

* BOOM covers `AMOALU`, `Arbiter4_WritebackReq`, `Arbiter3_UInt5` and
  `ForwardingAgeLogic`.
* Rocket covers `AMOALU`, `Arbiter4_DCacheDataReq` and
  `Arbiter8_DCacheMetadataReq`.

The tests check for actual HW/Comb/Seq operations in the native dump.
[Negative tests](../../tests/test_hw_equiv.py) include changed data,
state transitions, resets, child wiring, clocks and interfaces.
[Generator tests](../../tests/generators.py) cover parameter reuse,
unsupported strict requests, fallback, peripheral integration and failed
publication. The low-level command `.tools/cold/direct events.fcb hw --dump-hw`
prints the native graph to stderr. Like `hw-only`, this low-level command
does not launch a reference comparison.

The **complete** [64-hart benchmark](../chipyard/GENERATORS.md#verified-generation-and-archive-reuse)
selects `fast` for both the annotated BOOM hierarchy and the platform
with indexed data and memory. The tests above do not substitute any
leaf into that timed build. Benchmarking full native BOOM requires
additional coverage and a proof strategy for large stateful designs.

### Standalone lowering measurements

Run after the tools and Lean 4.29 are installed. The report includes
per-run seconds, event hashes and hashes of all split RTL files.

```sh
FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 python3 tests/native_hw.py \
  --report build/direct-hw.json --proofs build/native-hw
```

The [standalone comparison](../../benchmarks/direct-hw.json) uses all
six permutations of the three profiles. Each invocation gets a fresh
process and output directory. The timer starts with **existing events**
from this test run and ends with split SV. The tests separately check
HW against the stock reference and against the optimized reference if
the two reference exports differ. Every timed export must match its
profile's checked output. The table shows median wall milliseconds.

| Isolated top | Direct HW | Optimized FIRRTL | Stock FIRRTL |
| --- | ---: | ---: | ---: |
| `priority` | 71.71 | 72.66 | 74.19 |
| `boom-AMOALU` | 71.39 | 72.23 | 74.77 |
| `boom-Arbiter4_WritebackReq` | 70.76 | 72.88 | 74.48 |
| `boom-ForwardingAgeLogic` | 71.05 | 73.30 | 76.61 |
| `boom-Arbiter3_UInt5` | 70.07 | 71.56 | 72.75 |
| `rocket-AMOALU` | 70.90 | 72.09 | 74.46 |
| `rocket-Arbiter4_DCacheDataReq` | 70.79 | 72.56 | 74.03 |
| `rocket-Arbiter8_DCacheMetadataReq` | 72.96 | 73.98 | 76.55 |

Direct HW saved roughly 1–3% over optimized FIRRTL here. These small
designs include the same executable startup in every sample. They
exclude generator compilation, elaboration, linked import and all Lean
work. The checked `hw` CLI does both exports and a proof. These figures
cannot forecast its end-to-end latency or that of an entire CPU.
