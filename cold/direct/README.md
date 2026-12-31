# Direct CIRCT backend

Every product elaboration constructs a fresh hardware hierarchy. The
[frontend](../meta/README.md) writes its types, ports, annotations, instances
and statements into a temporary FCB1 event stream. FCB1 describes **one
resolved design**. Changing a product parameter requires elaborating the
generator again. The reusable generator artifact lives upstream of this step.

[The native HW builder](NATIVE_HW.md) can bypass FIRRTL entirely for
supported event streams. The checked product mode independently runs the
stock FIRRTL exporter to prove two-state equivalence in Lean. Use
`fc elaborate --backend hw-only` for generation without either FIRRTL pass.
For a complete 64-hart Large BOOM synthesis run without FIRRTL, use
[`fc elaborate --backend hw-synth`](NATIVE_HW.md#native-synthesis-of-the-64-hart-product).
It requires linked import and shared fabric and wiring proofs. Whole-tile
equivalence and the private BOOM checks are outside that profile.
The low-level direct command performs only the requested lowering.

[The default builder](ir.h) creates FIRRTL dialect operations through the CIRCT C++
API in one MLIR context. There is no textual FIRRTL pass between generator
and backend. It creates module signatures first, builds bodies in parallel,
and verifies the initial IR. The fast path shares eligible private definitions
within this process. It retains each instance and distinguishes annotations,
parent references, unresolved widths and mixed reset networks. No hardware
is reused across products.

## Pipeline choices

* `hw` constructs HW, Comb and Seq operations directly from fresh events.
  Unsupported streams fail before export. Add `--dump-hw` to inspect the
  initial graph. See [semantics and restrictions](NATIVE_HW.md).
* `hw-graph` explicitly selects the hierarchical event reader used by `hw`
  for `BoomTile`. This allows a standalone test to exercise the same
  lowering rules. `hw-icarus` selects that reader with simulation
  initialization and Icarus-compatible export options.
* `auto` tries `hw` and uses `fast` on a capability rejection. JSON
  output identifies the choice and fallback reason.
* `release` runs the stock FIRRTL pipeline with the pass verifier enabled.
  Use it as a correctness reference for the optimized path.
* `fast` runs the [specialized pass sequence](pipeline.h) for the supported
  FCB1 operation and annotation set. This includes width and reset inference,
  scalarization, combinational loop checks, constant propagation, dead code
  elimination and lowering through HW and SV. The initial verifier still runs.
  The release profile adds verification after individual passes.
* `icarus` preserves simulation initialization and emits RTL suitable for the
  Icarus regressions. Expect differences from synthesis output.
* `--separate-always` requests separate clocked blocks at export. The
  integrated Large BOOM v4 path uses this option for both frontends to
  [reduce the later linked Verilog import time](../../benchmarks/native-system-linked.json).

The product driver consumes the split files in `filelist.f` order. It handles
system assembly, linked verification and Lean outside the direct process.
[The native system guide](../chipyard/NATIVE.md) describes those checks.

## Width inference

Large tiles contain many fully typed bulk connections. Traversing all their
fields in the constraint solver is expensive even when both sides already
have fixed widths. [WidthSlice](width_slice.h) builds a private circuit
containing the original module interfaces and operations needed for the
width problem. Each worker collects one module's operations. It keeps all
producers with unresolved widths, the connections that constrain them,
and mux selector constraints. A missing concrete producer contributes
its exact type through a private wire. Both arms of a conditional contribute
constraints, independent of run-time selection.

CIRCT runs its own width solver and verifier on this graph. On success the
pass transfers inferred result and port types and applies implicit truncations
to the original operations, preserving signedness. Any diagnostic, unsupported
structure or unsized literal causes the pass to use stock inference on the
unmodified circuit. Subsequent passes consume the full original hardware.
[The preparation pass](prepare.h) interns declaration names and attribute
dictionaries concurrently, using snapshots taken before inference.

[The direct tests](../../tests/direct.py) compare fast and release output,
exercise signed and unsigned conditional narrowing across module boundaries,
and check rejection of unconstrained widths and combinational loops. Run
`make verify-direct` with the Scala reference toolchain available.

## Reproducing the direct measurement

Build the direct executable at commit `ee852e7` using the same SDK and retain
it at a separate path. From the current checkout with upstream inputs and
tools installed, run

```sh
python3 cold/direct/bench.py --system-tile --pairs 16 \
  --baseline /path/to/previous/direct \
  --baseline-commit ee852e79c113bbf99ee0474ce1fd29e764179653 \
  --out build/direct-widths.json
```

[The paired report](../../benchmarks/native-system-widths.json) covers the
Large BOOM v4 tile in the 64-hart configuration. Every process gets freshly
elaborated events and an empty output directory. The script alternates
order, compares every event digest and every emitted file name and byte,
and records all timings. Direct wall time includes process startup, MLIR
construction, verification, passes and split export. It excludes frontend
compilation, source extraction, system assembly, linked import and Lean.
Use the system benchmark to measure an end-to-end product build.

In these 16 pairs all 220 files matched. Width inference was quicker in
every pair, with median time falling from 97.25 to 41.60 ms. The direct
process median moved from 1,874.24 to 1,855.67 ms. Only eight pairs showed
a wall-time reduction, so the measured phase gain is more consistent than
the small change in total process time.

## Translating CIRCT modules to Lean

[`circt-lean`](circt-lean.cpp) accepts a closed hardware hierarchy with
integer and packed array ports. For SystemVerilog it invokes Slang with `SYNTHESIS` defined,
selects the requested top, then runs the Moore and LLHD conversion pipelines.
For verified hardware MLIR it can start directly at the HW graph. Both paths
traverse typed SSA values in memory and produce a Lean 4 definition. The
emitted definition is the circuit semantics. A separate theorem states the
property to verify.

```sh
make direct-tools
.tools/cold/circt-lean --transition --inputs reset:1,retire:3 \
  --outputs order0:64,order1:64,order2:64 --state count:64 \
  RVFIOrder retireStep formal/RVFIOrder.sv
.tools/cold/circt-lean --inputs io_dw:1,io_fn:5,io_in2:64,io_in1:64 \
  --outputs io_out:64 RocketALU alu build/products/boom64/BoomTile.sv
.tools/cold/circt-lean --transition TLBuffer_a32d128s4k4z4c bufferStep \
  build/products/boom64/BoomTile.sv
.tools/cold/circt-lean --transition --watch-row L1MetadataArray tagStep \
  build/products/boom64/BoomTile.sv
python3 tests/comb_lean.py
python3 tests/permission_proof.py build/products/boom64
```

Use `--mlir` for a graph of specialized `hw.module` definitions in an MLIR
module. For SystemVerilog, repeat `--parameter NAME=VALUE` to override
top-level parameters during elaboration. Omitting the
filename reads standard input. Each optional interface list fixes both
the complete name/width contract and the order of the corresponding
arguments or results. Without those lists the order comes from the
CIRCT module and its register operations. Use explicit interfaces in
proofs so an RTL port change cannot silently reorder the function.

* Arguments are the non-clock inputs followed by the current register
  values. Results are current outputs followed by next register values.
  By default each port is a `BitVec`. Internal one-bit logic may use `Bool`.
* `--transition` models one active edge on a single direct clock.
  The translator handles `seq.firreg`, `seq.compreg` and `seq.compreg.ce`
  with synchronous reset. All right-hand sides read the same old state.
  A proof supplies the reset history or quantifies over initial state.
* Each `hw.instance` gets independent state. For example,
  `nodeOut_a_q.ram_ext.mem` is the A queue storage inside a TLBuffer.
  Port aliases connect typed SSA results to operands. A child register
  cuts feedback through its parent. Uncut combinational cycles, unresolved
  children, parameterized HW instances and recursion are rejected.
* The combinational subset includes constants, extracts, concatenation,
  replication, comparisons, bitwise operations, muxes, addition, subtraction,
  multiplication and shifts. Packed arrays support bitcast, indexed reads
  and element replacement on a power-of-two domain. CIRCT index zero
  occupies the least significant bits. For ascending SV arrays the lowering
  reverses the source index. This reversal is visible in the Lean function.
* `seq.firmem` with combinational always-enabled reads and a single
  unmasked one-cycle write is packed into one `BitVec (depth * width)`.
  The pre-edge state supplies all reads. Explicit write-first mode is rejected. The write, when enabled,
  replaces precisely the addressed word at the edge. Array-valued
  `seq.firreg` also handles masked writes expressed as
  `hw.array_inject` and muxes. A memory initialization file or a port
  with unsupported read or write behavior fails translation.
* Isolated assertion-only LLHD processes have no effect on data or state.
  The translator checks for local control flow, predicates, assertions
  and waits only. It neither assumes nor proves their assertions.
  Whole-module translation rejects other processes, asynchronous resets,
  presets and multiple active clocks. The slice interface also recognizes
  the clocked pattern described below. These models assume two-state behavior and trust
  Slang/CIRCT import, including its resolution of unknown bits.

### Concrete transition replay

For a concrete witness on a large design, use the same flattened
transition with `--transition --signature --replay`. For example,
from the repository root with a verified 64-hart native product, run

```sh
.tools/cold/circt-lean --transition --signature --replay BoomTile hw \
  build/products/boom64-hw-only/BoomTile.sv > build/native-replay.txt
```

The first line is the ordered JSON interface. [The encoder](replay.h)
then emits a sequence of five integers per instruction. They represent
the operation, result width and three arguments. Numbering begins with
inputs and current state. Each new result gets the next number. The
`outputs` line precedes the indices of the output pins and next state.
[Lean](../../formal/RTLReplay.lean) checks the indices, widths and
instruction types before evaluating any edge. Replay uses unsigned
natural numbers with explicit width bounds and signed operations.

For large shared controllers, add `--array-registers` to preserve the
register names of separate queues and tables. Both translations pack
`hw.array_concat` with the first operand at the high end, including
when the operands have different numbers of rows. The replay encoder
uses an explicit traversal stack for the long interrupt and MMIO mux
chains of 64-hart designs. It rejects combinational cycles, including
cycles in unused logic, and retains the original pin and state order.

Use `--source-ssa` in place of `--replay` to export the normalized
operation names and original comparison operands. The [Lean compiler](../../formal/CIRCTSSA.lean)
proves the translation from this flat, two-state graph to replay.
[The SoC check](NATIVE_HW.md#64-hart-soc-trace-and-axiom-audit) binds both
controller exports and runs their source semantics in the trace theorem.
The exporter still supplies the clock and register split, aliases, binary
folds and packed array layout. The proof begins after those steps.

Use the symbolic translation to prove statements for arbitrary inputs.
The [BOOM boot check](NATIVE_HW.md#deterministic-reset-and-independent-traces)
demonstrates how to bind the ordered interface and validate a concrete
program with a second simulator. Run `make verify-boom-power` to
reproduce it from source. This also runs the sound abstract interpreter
over both replay graphs. Use `make verify-boom-reset-trace` for symbolic
induction over the reset-enabled tile's closed feedback state.

### Memory controller ports

Use `--transition --signature --state-layout --memory-inputs` to include
the connections of each child with a register named `Memory`. The
`memory_inputs` array in the signature contains five values per entry
in order. They are the hierarchical instance path with a trailing dot,
module symbol, port name, bit width and Lean expression. Non-clock
operands are read from the actual instance in the flattened graph.
Expressions share the input, register and let binders of the transition.
The result tuple retains its ordinary ABI. The mode reports array
registers. It does not attempt to identify arbitrary inferred primitives
by port naming conventions.

The [BOOM SRAM driver](../../tests/verify_boom_reset.py) uses the
certified logical renderings to keep the array boundary intact. It
replaces the whole-array results with the connected write commands
and checks the [physical feedback step](NATIVE_HW.md#deterministic-reset-and-independent-traces)
in Lean. The separate replay path operates directly on the physical RTL.

### Indexed arrays and AXI refinement

Use the following commands to inspect the entire AXI memory controller
and check the registered proofs from the repository root.

```sh
.tools/cold/circt-lean --parameter DEPTH=8 --transition \
  --array-registers --indexed-arrays NativeMemory memoryHW \
  cold/chipyard/NativeMemory.sv
python3 tests/axi_proof_rtl.py
python3 tests/axi_live.py
```

The command prints a Lean function in CIRCT order. The product uses
the [Memory binding](../../formal/modules.json) to impose a fixed order
and check each input, output and state width. Use these two independent
options for designs that store several arrays.

* `--array-registers` disables CIRCT memory detection during SystemVerilog
  lowering. Array registers retain their names and appear as
  `seq.firreg` over `hw.array`. This matters when several memories would
  otherwise acquire the same generic name. The option has no effect
  on an already lowered MLIR graph.
* `--indexed-arrays` translates an array of 2ⁿ words of width w to
  `BitVec n → BitVec w`. A read applies the function. An update returns a
  function selecting the new word at the written index and the old word
  elsewhere. The translator accepts array reads, replacements and muxes,
  and rejects unsupported whole-array operations such as bitcasts in
  this mode. The interface contract still specifies total bit width.
  Ordinary scalar buses and packed bitmaps remain bit vectors.

The [AXI helper](../chipyard/axi_proof.py) supplies the negotiated depth
and specializes the Lean templates. It never tokenizes SystemVerilog or
constructs update expressions. Two modules make the proof obligations
explicit.

1. [Memory.lean](../../formal/Memory.lean.in) describes allocation,
   ring order, channel handshakes and completion in Lean. The product
   combines it with the [safety proofs](../../formal/AXI.lean.in)
   and the [response merger](../../formal/Responses.lean.in). This
   specification also feeds [AXILive](../../formal/AXILive.lean.in).
2. [MemoryRTL.lean](../../formal/MemoryRTL.lean.in) imports Memory and
   binds the actual `NativeMemory` transition. The theorem `memory_step`
   compares all 18 outputs and all 24 state elements for every input
   and pre-edge state. Its universally quantified row checks each of the
   eight arrays, including queued IDs and both halves of read data.
   `reverse_id` checks the reversal between ascending SystemVerilog indices
   and CIRCT packed order. Lean proves Boolean identities that simplify
   branch enables before checking the remaining bit-vector equations.

A verified product requires both checks. The proof trusts the parameter
and port binding, two-state Slang/CIRCT lowering, native graph translation
and Lean toolchain, including the native bit-vector certificate checker.
It considers one positive clock edge at a time. It imposes no fairness
hypothesis on `memory_step`. Eventual service separately assumes responsive
AXI channels and replies as specified in `AXILive`. Run the tests above
to check depths 4, 8 and 16. The liveness test also pairs a deliberately
faulty scheduler with matching faulty Lean semantics. They still agree
on one step and satisfy the safety tests, while the progress proofs fail.

### Explicit observations

For a large RAM split across independent synchronous write blocks,
`--transition --watch-row` tracks one arbitrary row. This is an explicit
abstraction of the source's disjoint slice writes. The translator checks
a common clock, shared LLHD probe, identical array index, hold feedback,
and exact preservation of all bits outside each replaced slice. Sorted
slices must partition the word without overlap. This rule does not
generalize to arbitrary multi-driver signals. The transition takes a
`watchIndex` input in CIRCT index order and a word of state with the
memory's hierarchical name. Every live read returns that state if its
address matches. Each other read gets a fresh unconstrained input
`otherRow0`, `otherRow1`, and so on. Keep the index fixed when chaining
transitions for the same row.

[BOOM's metadata proof](../../formal/Permission.lean.in) uses this
observation for all eight ways and every possible watched index. The
[typed views](../../formal/modules.json) follow the parent write arbiter
to the metadata array's pins. `ram_ready` justifies evaluating the
arbiter before applying the selected write to the array. The native
translator follows the RAM instance and its drivers. `tag_readback`
quantifies over unrelated read values and shows when the registered
response returns exactly the watched word. `metadata_step` checks the
next row, arbitration and reset behavior.

[Additional typed observations](observe.h) include `--observe` for the
shared cache's RAM, lookup, and validity bitmap. It exposes the read
and write indices, write enable and data, and next watched validity bit.
`--select-ports a,b` accepts only constant outputs and uniform broadcasts
in the selected list. Other hardware is outside that observation.
Use complete explicit interfaces at each boundary.

The [Python wrapper](../chipyard/comb_proof.py) loads the same native code
through `circt-lean.so` and falls back to the command when only the executable
is installed. Every call builds a fresh context and graph. The worker never
reuses a previous translation. The shared library avoids loading the SDK
afresh for each cone. Parallel proofs of a tile share one immutable byte
string containing the tile and its harnesses. The `fc_circt_lean_z` entry
point borrows this storage until the call returns. It requires a readable
NUL at `text[len]`, outside the input span. The original `fc_circt_lean`
entry point still copies a span of exactly `len` bytes. The Python wrapper
rejects embedded NULs on both library and command paths.

[Isolated measurements](../../benchmarks/sail-translation.json)
compare both paths with the earlier printed-MLIR importer. Contracts select typed pins, state and observations.
Python supplies the expected interfaces and assembles the proof obligations.
The ALUs, retirement counter, AXI memory controller
and response merger, complete TileLink buffers, crossbar and A/C scheduler
enter directly as whole modules. The [merger proof](../../formal/Responses.lean.in) checks
all next state, including an arbitrary row of its 448-bit sector table.

### Wiring contracts

The wrapper uses two complementary representations.

* For logic such as `ready`, response arbitration, fault reporting and
  peripheral selection, `--slice` produces a function of every declared
  input. Lean proves its value on arbitrary data. For a direct wire,
  `--links` adds a [pin map](links.h) to the same import. Top inputs and
  instance results get disjoint bit intervals. Each top output or instance
  operand is traced through extracts, bitcasts, constant subscripts and
  concatenations. A span must have one origin. Declare separate spans for
  a narrow ID and its high zero bits. Unsupported drivers, variable indexes,
  missing instances and direction or width mismatches fail translation.
  Constants up to 63 bits occupy a separate range. Both maps use the
  same field width, computed from the largest origin payload on either
  side plus one literal tag bit, rounded up to whole hexadecimal digits.
  The translator groups consecutive fields into numerals up to 2048 bits.
  Field order, count and padding match on both sides, so equality compares
  every route without hashing. The BOOM-64 wrapper uses 20 bits per
  route for 3,639 routes. A mismatch that needs a wider field widens both
  maps. Tests cover the largest literal and a mismatched final group.
* For the parameterized manager parent, `--topology FabricReference`
  compares [typed Moore regions](topology.h) before optimization. The
  linked RTL and [reviewed reference](../../formal/FabricReference.sv)
  elaborate together with identical parameter overrides. The translator
  numbers SSA values and blocks in traversal order and records operation
  names, attributes, types, use numbers, regions and successors. Source
  locations and the two different top symbol names are excluded. Both
  regions use one context and one exact dictionary of 1,024-word pages.
  Different pages receive different IDs by full vector comparison.
  Lean checks the two sequences of page IDs packed 16 at a time. IDs are
  local to one translation and have no meaning across products.

The [driver](../chipyard/comb_proof.py) passes `links=(label, instances,
pins)`. The native CLI consumes `--links label byteCount` with a contract
prefix on its input, followed immediately by SystemVerilog. Lines of the
form `@tile_0=BoomTile` declare the complete instance inventory. Each
remaining line is `sink=driver:width`. For example,
`tile_0.auto_buffer_out_b_bits_source=manager.auto_buffer_out_b_bits_source/12/4:2`
connects a two-bit input to bits 5 and 4 of a twelve-bit output. A source
like `#0` is a decimal constant. The byte count excludes the RTL.

Both representations trust the native translator. The compressed Lean
data supports checking the comparison. Regenerate from the RTL to audit
the mapping of a page or a pin to its identifier. Parent graph equality
detects a changed connection or procedure even if a selected functional
view would discard it. It cannot detect a design error also present in the
reference. The [functional proofs](../../formal/Fabric.md) remain mandatory.

### Typed slices and batched views

Use `--slice` to trace selected outputs back through a lowered design.
For example, the following command derives the D-channel admission logic
at the BOOM MSHR file and checks which signal drives two reset pins.
Run it from the repository root with a generated BOOM tile.

```sh
.tools/cold/circt-lean --slice \
  --inputs auto_out_d_valid:1,auto_out_d_bits_source:3 \
  --outputs mshrs.io_mem_grant_valid:1,mshrs.io_mem_grant_bits_source:3 \
  --view links reset:1 prober.reset:1,wb.reset:1 \
  BoomNonBlockingDCache fileGate build/products/boom64/BoomTile.sv
```

Each `path:width` names a port, register or preserved `sv.namehint`.
Dots traverse instance names. An output ending in `.next` denotes the
next value of a synchronous register, including reset and hold behavior.
Input order determines the Lean arguments. Output order determines the
returned tuple. The generated `fileGate` takes a valid bit and a
three-bit source. The separate `links` function maps one reset to a pair.

An input is an explicit cut. Its value becomes unconstrained in this
view. For example, putting a child input in `--inputs` assumes its value,
while putting it in `--outputs` follows the actual parent driver. The
[translator](slice.h) rejects mismatched widths, aliased input cuts,
undeclared register or primary-input dependencies, unsupported live
operations and derived or inconsistent clocks on traversed instances.
A slice proves no property of logic outside the traced outputs. Use a
separate wiring proof to relate cuts to upstream drivers.

Repeat `--view NAME INPUTS OUTPUTS` for independent cuts of the same
top. Each view gets its own graph from a single lowering of the original
source. An immutable index of instance, register, port and preserved
signal names is shared per lowered module. A requested ambiguous name
fails even on a later view. Cuts, values and clock traversal are private
to each view. [The BOOM proof driver](../../tests/sail_boom_views.py)
uses this to batch issue, free list, checkpoint and register file views.
Reusing a function name across replicas requires identical Lean
definitions or extraction fails. In [modules.json](../../formal/modules.json),
set `"slice": true` inside a view and supply ordered `inputs` and `outputs`
maps. The optional `repeat` expands `{i}` in paths from zero through
`repeat - 1`. The Refill views check every MSHR and the Data views
check every data bank. A verification-only SystemVerilog `harness`
can expose an internal wire that lowering would otherwise discard.
[ReplayObserve.sv](../../formal/ReplayObserve.sv) demonstrates this
for the replay decisions. Observed wires require one unconditional driver.
A binding may list several harness files. Each file is included once per
snapshot, so the metadata, hazard and load views share one instrumented
DCache. A surviving LLHD signal can supply an explicit current-value
input only through a unique `llhd.prb`. An undeclared read or ambiguous
probe fails translation.

For `.next` on such a signal, [clocked_slice.h](clocked_slice.h) requires
a single enabled nonblocking drive, a direct rising clock edge and no
initial or falling-edge write. A single wait carries the clock history.
The active control flow must be acyclic and return to that wait. The
translator follows incoming block arguments on each branch to form
combinational multiplexers for the enable and value. It uses the declared
current input when the enable is false. This supports the process left
by the Rocket ID registers. Unsupported side effects, hidden state and
undeclared hold values fail translation.

Set `"proof_only": true` on a named view whose clients only unfold its
equations. The renderer marks just that definition `noncomputable` after
splitting a batch, requiring exactly one matching declaration. Lean still
checks the entire body. Keep the default for executable clients such as
the ISA fault witnesses.

[Slice lowering](slice_pipeline.h) follows the pinned CIRCT LLHD pipeline.
After removing control flow it canonicalizes the expanded branches
before merging drives and recovering registers. It defers common
subexpression elimination until after those reductions. This avoids
an expensive pass over the expanded LSU graph. The ordinary whole-module
path retains the SDK pipeline. Any SDK upgrade should recheck this pass
sequence against the upstream pipeline and run `make verify-fabric-proofs`,
`make verify-private-cache` and `make verify-sail`.

The [proof driver](../chipyard/fabric_proof.py) batches views of the
same source snapshot, parameters and lowering options. The `--view-at`
option selects a second entry point within that graph. Probe, refill,
data, replay and A/D/E routing can share one lowering of
`BoomNonBlockingDCache`, `BoomMSHRFile` and two branch-killable queues.
For the native cache batch, `--root-instance BoomNonBlockingDCache
PrivateDCacheProbe dut` selects the module instantiated at
`PrivateDCacheProbe.dut`. The same mechanism selects `BoomMSHRFile`
under `GrantHoldProbe`. Each wrapper and its device share one CIRCT
lowering. The [slice builder](slice.h) checks the instance name, type,
clock and read-only observation wires. It stops at the device's own
input pins. A disconnected or constant wrapper input cannot silently
replace a required operand in the device view. The
[instance tests](../../tests/test_instance_view.py) compare the results
with separate imports and reject missing pins and derived clocks.

The larger `TagLSU` observer runs separately. Compatible observers share
lowering unless their declaration names conflict. The individual Lean templates still
receive their own declarations in contract order. A missing template
binding, duplicate pin after expansion or unequal replica stops the
build. The [translation regression](../../tests/comb_lean.py) compares
independent and batched output and exercises the CLI and shared library.
The [transaction regression](../../tests/reply_proof.py) checks the
corresponding product files against separate imports.

For native BOOM proofs, `--module-closure` limits each repeated Slang
import to the requested SystemVerilog roots and their transitive
dependencies. The [selector](module_closure.h) recognizes flat generated
modules and retains every module whose name occurs in a retained body,
including forward references and both arms of generate statements.
It copies each selected module byte for byte in source order. Compilation
unit declarations, unknown directives, escaped identifiers, `bind`,
`defparam`, duplicate modules and unsupported record boundaries trigger
ordinary whole-unit import. Slang still resolves all instances. As in
signature mode, CIRCT verifies the Moore and final HW graphs at the
pipeline endpoints, with a separate verifier invocation for each copied
slice. The system gate still imports the complete linked product. An
isolated closure import cannot validate an unrelated module.

Use `python3 cold/chipyard/bench_closure.py --product build/products/boom64-hw-only`
to compare fresh extraction workers on an already verified 64-hart native
BOOM product. It times generation of the 47 cache proof sources and
checks all 67 regenerated sources against the published bytes and
manifest digests after timing. This measurement excludes Lean compilation
and the full system import. It measures the extraction phase alone.

The [buffer proofs](../../formal/BufferGraph.lean.in) decompose each
FIFO step into six control bits and read and write lemmas polymorphic
in the payload width. This avoids repeating a large SAT problem for
each channel width. The Lean checker still verifies the translated
buffer hierarchies with all of their payload bits. Proof compilation
uses narrower imports where possible and a fresh temporary directory
for each product.

The [tag harness](../../formal/TagObserve.sv) uses these observations as
input cuts. When a hierarchical observation creates an LLHD net port,
the translator follows it to the underlying wire and binds every probe
of that wire in its instance to the same Lean input. Other wires remain
distinct even if their current drivers happen to be identical. Multiple
drivers, conditional assignments and unsupported uses fail extraction.

The `TagBits` views in [modules.json](../../formal/modules.json) lower the
complete LSU and DCache modules separately. [Lean](../../formal/Tag.lean.in)
feeds all 27 LSU qualifier registers and the four DCache validity and
micro-op registers from their next-state expressions into the next cycle.
The 76 comparison and speculation bits can take any values. Separate
obligations check the internal ready and valid identities and all four
MSHR tag-match inputs. [The outer binding](../chipyard/buffers_proof.py)
translates the named clock, reset, request and kill nets of BoomTile
for Lean to check against their respective drivers. These slices cover that interface and its selected logic.
They leave the unobserved comparator drivers outside the proof.
