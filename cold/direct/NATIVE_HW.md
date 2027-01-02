# When to bypass FIRRTL

Use `fc elaborate --backend hw` to qualify a supported module. Select
`hw-synth` for the [64-hart synthesis experiment](#native-synthesis-of-the-64-hart-product).
For the standard proof suite without a FIRRTL reference use `hw-only`.
The default remains `fast`.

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
| `hw-synth` | Strict native homogeneous BOOM synthesis | Linked import and shared Lean obligations only. No fallback, private BOOM checks or FIRRTL comparison. |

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

## Native synthesis of the 64-hart product

The `hw-only` profile builds the [64-hart Large BOOM v4
specification](../../examples/products/boom64.yaml) using fresh CDE and
Diplomacy results. The archive is reusable for other homogeneous
Large BOOM configurations. It contains generator programs and sources
for the platform primitives. Each invocation creates fresh event streams.
No FIRRTL importer or FIRRTL lowering pipeline runs on this path.

The [native synthesis pipeline](main.cpp) releases the mapped event
stream after the builder has copied its strings. It lowers registers
and memories, runs a simple canonicalizer and common subexpression
elimination once after sequential lowering, cleans up SV and checks
inner references. The input graph has already undergone common
subexpression elimination. The pass manager still verifies the IR.
This sequence relies on both native builders emitting ordinary clock
edges and no debug, test, contract or simulation operations. Review
these preconditions when extending the builders. Simulation and
FIRRTL use the standard HW-to-SV sequence.

In four alternating before/after pairs, exporting the same tile events
took a median 1.521 s before and 1.300 s after the change. CPU time
went from 3.785 to 3.210 seconds and peak RSS from 420.46 to 376.88 MiB.
All 253 exported files matched byte for byte. This isolates export from
generator compilation, elaboration, platform assembly and Lean. See
[the cold builds](../chipyard/GENERATORS.md#deterministic-reset-cold-builds)
for the complete product measurement.

```sh
make hybrid-tools
fc=target/release/fc
"$fc" compile-generator --top ChipyardSystem --sources .tools/upstream \
  --output build/generators/boom-hw.fcgen
FC_LEAN_MODULES=1 FC_LEAN_JOBS=6 LEAN_NUM_THREADS=1 \
  "$fc" elaborate build/generators/boom-hw.fcgen --backend hw-only \
  --spec examples/products/boom64.yaml --out build/products/boom64-hw-only
```

Read the ordered `filelist.f` from the product directory, with
`NativeSystem` as the top and `SYNTHESIS` defined. The top instantiates
64 independent tiles with distinct IDs. They share one BOOM module
definition and the system has external AXI memory. The BOOM and
NativePlatform stages must both select `hw`. The hardware manifest
covers `backend.json`, the ordered RTL, the device tree, boot bytes,
fabric description and Lean files. A failed check prevents publication.

The [native graph builder](boom_hw.h) reads the module interfaces first.
CIRCT's MLIR worker pool then parses independent module bodies, starting
with the largest encoded bodies. Each parser owns its graph and may
read a child's port shape. The parser records its own failure. The
ordered pass reports errors in module order, compares the original
body spans for structural sharing, then solves cross-module widths.
This preserves the order of canonical modules even when workers
finish in a different order.

To run the paired qualification inside the product build, use the same
archive and change the backend and output directory.

```sh
FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 \
  "$fc" elaborate build/generators/boom-hw.fcgen --backend hw \
  --spec examples/products/boom64.yaml --out build/products/boom64-hw-paired
```

The paired build performs an additional release lowering and checks
the state correspondence freshly. `HWEquiv_boom.lean` is its root
certificate. The generator publishes the bank sources, wiring modules
and state reports beside it. The 64-hart qualification publishes 261
Lean sources. Of these, 67 are the regular product checks, one compares
`NativePlatform` and 193 compare `BoomTile`. The latter include 179
register banks, ten wiring modules, the layout and output proofs, the
intermediate composition and the final trace theorem. The
[cold comparison](../chipyard/GENERATORS.md#native-hw-full-verification)
times the `hw-only` product path.

### Private checks on the native tile

The standard product gate requires linked SV import and all 67 Lean
modules. The older `hw-synth` experiment still selects only the 26 shared
obligations and fails the 67-module benchmark digest. Use
`make bench-hw-full` for the complete gate. Neither cold comparison
generates FIRRTL or runs the paired backend qualification.

* [NativeObservations.json](../../formal/NativeObservations.json) maps
  the pinned Chisel names to observation wires, including the LSU store
  forwarder and kill logic. A slash follows a driver (`d`) or selects a
  zero-based operand. For the LSU kill tree the native comparator cuts
  partition the 76 arbitrary bits differently. The theorem still
  quantifies over every assignment. Keep this contract under review
  when updating BOOM or Chisel, especially anonymous temporaries.
* The compiler inserts an identity on the existing signal fanout,
  before optimization. It preserves predicates whose only previous user
  was a simulation assertion. No external driver is added to the tile.
  [Proof views](../chipyard/fabric_proof.py) use these names in the
  observation harnesses and the corresponding CIRCT input cuts.
  Extra timing pins, tag-array ports and separate writeback pins are
  checked by additional independence or equality theorems. The replay
  adapter proves the selector for the 15 physical slots and the padded
  index on the native queue.
* The same immutable import can supply distinct transition roots and
  multiple slice views. Each transition gets its own input, output and
  state contract. Unlisted drivers still cause extraction to fail.
  [Negative tests](../../tests/native_buffer_proof.py) exercise corrupt
  bits, queue payload, routing, timing inputs and selector mutations.

### How the tile is lowered

1. [The graph reader](boom_graph.h) decodes the FCB1 ports and bodies.
   Each leaf has a direction, a width and a signedness. Width variables
   are shared by all elements of a vector and by occurrences of a
   parameterized port. A fixed-point solve follows unconditional and
   conditional assignments, initial values and primitive constraints.
   Zero-width leaves have no exported pins. The [operation rules](boom_ops.h)
   resize operands before producing signless HW integers. Signed comparisons,
   right shifts and extension use the original Chisel type.
2. Last-connect priority is applied to individual leaves. Dynamic reads
   select from a packed HW array. Dynamic writes decode the low index bits
   into per-element enables. Register reads refer to current state.
   A register declared inside a conditional samples its local next
   expression every edge. Only additional guards inside the declaration
   scope enable writes. This distinction affects the redirect queue index
   after a BOOM flush. [The conditional register regression](../../tests/test_boom_ops.py)
   compares both local and nested updates with stock FIRRTL.
   An initially invalid wire also needs a local scope. The first real
   assignment supplies the default for its own arm. A sibling arm starts
   with the original invalid default. [Tests for nested conditions](../../tests/test_boom_whens.py)
   check this choice against FIRRTL on both combinational and sampled
   results. Flattening these guards changed the frontend redirect PC and
   LSU wakeup data on some input states.
3. [The builder](boom_hw.h) shares identical definitions within the
   current invocation. It compares encoded ports and complete body bytes,
   allowing instance references to compare by their canonical child.
   Top, annotated, external and inferred-width interfaces remain distinct.
   The pinned 420 definitions share 209 implementations. Per-instance
   state is preserved. After resolving types, workers construct disjoint
   module bodies in parallel and connect feedback using typed backedges.
   Both initial MLIR and the post-construction pipeline are verified.
4. [The RAM builder](boom_ram.h) packs aggregate words in a consistent
   order with vector element zero at the low end. It constructs Seq
   memories, address, clock, per-port enables and independent write masks.
   Mask boundaries determine the largest legal uniform lane size.
   A single asynchronous row becomes a feedback register. A common
   clock and complementary enable terms permit a shared synchronous
   read/write port. [Graph simplifications](boom_fold.h) keep the union
   of all live read lanes, forward exact constant outputs and specialize
   unreset flops with unconditional constant drivers. Synthesis also
   resolves an uninitialized word register whose data arms all select
   either itself or the same literal. Every caller of a shared module
   must agree. A single-bit register with one hold arm and a constant
   high data arm follows the same rule. A Boolean hold-or-zero also
   qualifies if a zero factor disables the load or if every instance
   supplies zero through the input. Nested local feedback and a direct
   local zero can survive in the reference and remain state here.
   A worklist revisits consumers when their producer becomes constant,
   including siblings declared in the opposite order.
   A synchronous reset register also qualifies if its sole possible
   write is a same-width constant reset value. This requires direct
   feedback, possibly behind locally disabled writes. Unknown drivers,
   conflicting callers, live writes to reset flops, preserved signals,
   observation taps and exhausted search budgets stop the optimization.
   A directly disconnected caller input keeps the generic child interface.
   This selects a legal initial value for an unspecified flop and
   preserves that value at each edge. It does not preserve every possible
   uninitialized simulation. The simulation profile skips the pass.
   `seq.firmem` is an operation of the Seq dialect. These designs exercise
   combinational reads and registered reads with a guarded address,
   separate read and write ports and synchronous writes. A read and
   write port can share storage when their enables contain complementary
   factors. The mutually exclusive factor drives the direction bit. The
   full enables still control access and address selection. This keeps
   the I-cache and page walker's registered mode aligned on idle cycles.
   The inference rules target the observed BOOM access patterns. More general CHIRRTL
   port-use inference, asynchronous reset networks and analog signals
   are outside the contract.
5. The exporter retains named `DontTouch` signals and passes the inline
   plusarg reader through with its instance parameters. It keeps eight
   inlining requests as hierarchy. In this synthesis profile the 668
   simulation prints and 668 simulation assertions are counted and omitted.
   Invalid data that remains observable is concretized as zero. Do not
   infer equality on unspecified values or claim verification of embedded
   simulation checks from this export.

### Current equivalence boundary

The [closed trace proof](../../formal/BoomFullTrace.lean.in) compares
the two synthesized `BoomTile` exports over every finite input trace from
corresponding state. This includes traces beginning with synchronous
reset. The compared state covers the complete sequential support of
the outputs. The value of a register outside this support cannot change
an observation in either imported transition.

Both complete SV hierarchies import as clocked transition graphs.
[The paired test](../../tests/native_boom_layout.py) uses the same fresh
64-hart event stream for both backends. It checks the clock, all 29
data inputs, all 58 outputs and the proposed [state correspondence](#checking-full-tile-state-layouts).
The two imports contain 55,515 native and 35,042 reference state fields.
Lean checks ten field projections for differently packed RAMs. Nine
reference-only state variables have no consumers in the translated
outputs or next states.

[The output comparison](../chipyard/boom_equiv.py) follows dependencies
through the straight-line Lean terms emitted by CIRCT. It retains every
let binding reachable from the requested result, in dependency order.
Each side gets the same valuation for matching pins and state paths.
The CIRCT import, two-state translation, syntactic slicing and the
mapping of pins and packed fields to Lean arguments are trusted. The
large bit-vector checks use Lean's `bv_decide` with its native certificate
checker. For example, `#print axioms` on the core register proof in
bank 9 includes a native `bv_decide` dependency with Lean 4.29.
The concrete reset replays separately use `decide +kernel`. Lean checks
the resulting bit-vector equations. See `build/native-hw/BoomOutputs.lean`.
The theorem `equal` covers every current output. The union of their
dependencies contains 118 state fields. Seven groups of next-state
equations cover all 118 fields. Grouping by bank lets a single bit-vector
decision share the ROB enqueue, exception and branch predicates. The
theorem `after_one_edge` feeds the checked successor values to the
observers, using a common valuation across all banks. It proves equality
of every output again after one edge. This bound matters because those
registers depend on additional state on the following edge.

#### What changed at initialization

Three dispatch lanes each sample four fields from rename. Their former
source registers could hold an arbitrary initial value or load zero.
The FIRRTL export had already selected zero. Native synthesis now makes
the same choice. The paired check requires the twelve destinations to
exist with the original widths, including both speculative-child fields,
`debug_tsrc` and `rxq_idx`. Its [generated theorem](../chipyard/boom_equiv.py)
`BoomRegisterBoundary.all_edges` checks both actual update expressions
and all subsequent samples. The 33 bits may start arbitrarily, clear on
the first edge and remain zero. The check rejects a missing destination,
a nonconstant update or even a matching nonzero constant. The same
compiler analysis resolves the unused initial choice for
`lsu.hella_req_phys` to one.

#### Unbounded and bounded checks

The paired comparison uses the entire `BoomTile` hierarchy once for
each backend. It compares a tile from the 64-hart build. This qualification
is separate from verification of the connected system.

| Generated Lean source in `build/native-hw` | Checked statement |
| --- | --- |
| `BoomRegisterBoundary.lean` | Both 33-bit banks agree at every edge |
| `BoomClosedTrace.lean` | All finite prefixes and terminal state for a closed projection of the tile |
| `BoomOutputs.lean` | All 58 outputs at edges 0 and 1, and all finite traces conditional on matching upstream reads |
| `BoomTileLink.lean` | All 21 TileLink outputs at edges 0, 1 and 2 |
| `BoomTileLinkBCE.lean` | All 11 B, C and E outputs through edge 3 |
| `BoomTraceBoundary.lean` | The former unreset ROB counterexample now agrees at all three samples |
| `BoomResetEmpty.lean` and `BoomResetTime.lean` | ROB empty and time agree at edge 2 after sampling reset high and then low |
| `BoomRobTrace.lean` | Empty agrees for arbitrary-length paired ROB commands after three reset edges |
| `BoomResetState.lean` | Repaired `mepc` replay and equal trap updates for arbitrary corresponding inputs and state |
| `BoomIssueBoundary.lean` | Both the valid bit and raw source busy bit are zero in the former reset counterexample |
| `BoomReadBank*.lean` | 179 groups of register or memory updates behind the 118 immediate fields |
| `BoomReadTrace.lean` | Four-edge prefix for all outputs, with 8,206 fields in feedback |
| `BoomWiring*.lean` | Repacked RAMs, state coordinates and actual arguments to all deeper feedback comparisons |
| `BoomFullTrace.lean` | All 58 outputs and final observable state for arbitrary finite traces, with 17,289 fields and no remaining open reads |

[Closed projections](../chipyard/closed_trace.py) follow consumers of
every differently represented state field in **both** designs, including
across feedback edges. No excluded state can influence a surviving
result. Lean proves equality of the remaining transition and then uses
induction over arbitrary input lists. The closed state contains 186
reference fields. The 35 closed outputs are constant
in this configuration. `BoomClosedTrace.json` lists all included and
excluded outputs and the surviving state. [Bounded comparisons](../chipyard/bounded_trace.py)
instead expand every next-state dependency to the requested depth. The
only free values are at the initial state and the external pins. Each
prefix uses one common initial valuation and one common input stream.

#### ROB initialization and reset

An earlier synthesis export let `frontend.tlb.r_vstage1_en` hold or
clear its unspecified power-up value. That value could reach
`ptw.r_req_vstage1`, change a data-cache request and affect ROB dispatch.
Starting the walker flag high made `auto_trace_source_out_custom_rob_empty`
differ at edge 2 with reset low. The revised synthesis pass follows the
disabled input across the ITLB and arbiter and chooses the same low value
as FIRRTL. Both flags disappear from both imports. The [replay](../chipyard/boom_trace.py)
requires this and retains all twelve nonzero assignments to matching
fields, with every other bit and input zero. Lean checks equal three-sample
traces and a final zero on both sides by kernel reduction.

The separate [reset comparison](../chipyard/reset_trace.py) starts with
arbitrary corresponding state, including all projected RAM bits. It
samples the synchronous reset pin high on the first edge and low on the
second. Other inputs are arbitrary, shared and time-indexed. The final
observation also sees fresh inputs. No unspecified storage is silently
initialized to zero by this proof. Together the closed projection, the
TileLink prefixes and the two reset proofs cover all 58 outputs through
edge 2 on that schedule. The regression checks the union of the output
names against the full interface and requires the same ordered input
hashes on the certificates. The coverage check combines the results
of the separate Lean proofs.

The reset checker only uses constant predictions to select operands
that can be made independent. It preserves the selection and Boolean
operations in the Lean expressions. For a branch predicted to be masked,
its inputs can become fresh universally quantified variables of the
original type, independently on each side. CIRCT records those types
in `let_widths`, using zero for `Bool` and a positive width for `BitVec`.
For the time observer, most unrelated CSR values at the intermediate
edge are also allowed to differ. Lean must prove equality for **every**
value of those wires, so an unnecessary cut can cause a proof to fail.
The mapper and unroller are trusted, together with the CIRCT import.

#### ROB command induction

The [ROB proof](../chipyard/rob_trace.py) works at the unit command
interface. It discovers the 299 state fields (308 bits) in the sequential
support of `io_empty` and imports their actual next values through
`BoomTile.core.rob` on both sides. It masks busy and exception flags only
at invalid entries. Three synchronous reset edges synchronize
the observable state even from independently chosen initial ROB states
and unrelated command values while reset is asserted. It then proves
equality over every finite shared command sequence. There are 42 paired
command fields including reset. The extra native seven-bit replay index
can vary arbitrarily. A full-tile wiring proof
shows that replay valid is always low and checks the paths from the
ROB to the top-level empty observer and from reset to the ROB. The
initial-state assumptions differ from the two-edge whole-tile check.

#### Trap registers on the first reset edge

In the earlier [state replay](../chipyard/boom_trace.py), reset was
asserted with `core.csr.reg_medeleg` and `core.csr_io_exception_REG`
set to one and `core.csr_io_pc_REG` set to two. All other state and
inputs started at zero. Native `mepc` sampled the old value of
`reg_rnmie` on the same edge that set it high. Native produced 2 and
FIRRTL produced 0. The native synthesis pass now recognizes that the
only possible write to the flag sets it high and makes the same initial
choice as FIRRTL. Both imports omit the flag.

Lean computes zero on both sides for the replay. A separate universal
theorem checks the actual `mepc`, `mtval` and `dpc` updates. It quantifies
over all shared pins, including reset, and corresponding pre-edge state.
It needs no premise constraining extra native registers. The synthesis
choice changes how unspecified state behaves before the first reset.
The proof compares the two synthesis exports.

#### Accounting for all 546 upstream reads

The [historical interface](../../formal/BoomUpstream.json) records the
names and widths of 27 eliminated native-only CSR fields and a digest
of all 546 former read coordinates in revision `f2ea2cc`. The check
sorts the original `(path, width)` pairs, encodes the array as compact
JSON and compares its SHA-256 with the reconstructed list. A retired
field cannot remain in either import. The digest is a regression check.
Lean separately proves each surviving update.

The same record includes the historical CIRCT equations of the retired
50-bit bank. The [baseline check](../../tests/check_boom_baseline.py)
reproduces the record from the ordered native SV files of `f2ea2cc`
with the observation map and the split FIRRTL reference. Given those
two export directories, run
`python3 tests/check_boom_baseline.py OLD_HW FIRRTL`.
This historical comparison is independent of the current cold build.

[Lean checks the retired equations](../../formal/BoomRetired.lean.in)
for arbitrary initial bits. Reset clears all 27 fields on the first
edge and induction keeps them zero for every following reset sequence.
The `allUpstream` theorem joins that result to the two successive
519-field observations of the current exports. It compares the 546
coordinates after a reset edge and again after any next edge. The old
fields are observed separately. They cannot influence either current
circuit. This does not compare the entire old design to the new one.

| Depth from an output | Newly read fields | Verification |
| --- | ---: | --- |
| 1 | 118 | Seven groups of output register updates |
| 2 | 519 | Twelve upstream groups, including CSR and rename |
| 3 | 1,649 | Twenty-three further groups, including the LSU and ROB RAM |
| 4 | 5,920 | The complete previous read set, checked in 33 groups |
| Remaining support | 9,083 | Fixed point of both output cones, in 111 further groups |

[The composition](../chipyard/boom_upstream.py) derives the sets by
following the actual inputs of both imported transitions. Every register
is assigned once, even when several consumers use it. The bank layout
uses high-to-low concatenation. Lean checks each pair of functions over
their entire joint support. The [larger comparisons](../chipyard/boom_frontier.py)
share the ALU proof across three lanes and separate the compact ROB
RAM write command from the 2,880-bit storage update. Lean must reduce
both factorizations to the original imported functions. No ALU result
or RAM write is supplied as an assumed equality.

#### Issue-slot reset and all 5,920 reads

The original replay put a native-only floating-point `rebusy` register
high at power-up. That changed the raw busy flag for source 1 in
integer issue column 0, slot 13. The slot was invalid on reset. The
[synthesis pass](boom_fold.h) now follows transparent forwarding through
the wrappers, requiring every instance to supply the same constant.
It can also remove a capability check gated by a constant zero, without
changing the data stored in the slot. The former independent wakeup
sample disappears. The [replay](../chipyard/boom_trace.py) retains the
other input assignments. Lean checks the raw valid and busy bits, with
no validity mask. The universal update proof also checks this register
over all corresponding states and inputs.

The [depth-four interface](../../formal/BoomDeep.json) identifies the
previous 5,920 read coordinates by sorted names and native widths, using
the same encoding as the 546-field audit. These cover 93,603 bits in
revision `abfa808`. The new fourth layer reaches 5,885 directly. The other
35 moved to greater depth after constant propagation. The comparison
includes them in the fourth group so the check covers every original
coordinate. All 5,920 updates are taken from the current imports.
To reproduce the baseline, pass the split exports from `abfa808` to
`python3 tests/check_boom_baseline.py --deep OLD_HW FIRRTL`. The
checker verifies both ordered SV digests and traverses the old graphs
directly from the output pins, independently of the proof groups.

The [four-edge theorem](../../formal/BoomReadTrace.lean.in) is an
intermediate regression with 3,401 deeper inputs. It can vary these
inputs independently after the initial state. Its proof checks a
reset followed by three active edges as a special case.

#### Closing the full tile trace

[The fixed-point traversal](../chipyard/boom_complete.py) starts at all
58 outputs and follows next-state dependencies in both hierarchies. It
rejects unmatched state, missing updates, duplicate fields and unexpected
consumers. The closed proof adds 5,251 [core](../chipyard/boom_tail_core.py)
fields, 848 [cache, LSU and page walker](../chipyard/boom_tail_cache.py)
fields, 728 [frontend](../chipyard/boom_tail_fetch.py) fields and 2,256
[predictor](../chipyard/boom_tail_bpd.py) fields to the 8,206 already
checked. There is one successor for each of the 17,289 feedback fields.

The [RAM comparisons](../chipyard/boom_wide.py) can use arbitrary rows
for read proofs and compare the complete enable, address and payload
expressions for writes. Lean checks the instantiation against the original
terms. This avoids bit-blasting a full 131,072-bit instruction data array
just to compare logic consuming one row. The predictor proof checks the
commands for all 16 BIM arrays together. Changing a factored definition
or the original equality goal fails the proof generation checks.

Ten memories have narrower reference rows. The feedback state stores
their projected bits. The proof accepts arbitrary native padding on
every edge. Lean checks that projecting a restored word gives the
retained bits for every padding choice. Restoring the projection of a
native word with its own omitted bits gives back the original word.
The same reconstructed argument supplies the native memory and its
FIRRTL projection. No initial value is required for discarded bits.

Each Lean `Compared` value contains two results and the equality theorem
for those results. The wiring modules apply these theorems to the
actual bank arguments. The [root theorem](../../formal/BoomFullTrace.lean.in)
composes the pairs into a state transition. `closedStep` and
`closedTrace` permit independent, arbitrary values for the unused
open-read argument. The public `run` interface needs only the initial
observable state, input sequence and RAM padding. `equivalence` covers
all finite lengths. `fromReset` specializes it to an asserted reset
on the first edge. The induction takes two arbitrary transition functions
and their one-step theorem. This keeps Lean from expanding both tile
implementations while checking the empty trace.

The two compositions can run concurrently after their common banks
finish. The closed composition splits its pin lists across nine modules
with one common layout. The regression independently compares the union
of state reads in every generated miter to the complete set of successor
fields and checks the ordering and SV digests of every bank.

Reproduce with
`FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 make verify-native-hw`.
Inspect `build/native-hw/BoomFullTrace.json` for the input hashes, state
partition and empty open-read list. A failed check blocks strict
publication. The product uses 64 instances of the same tile definition.
The theorem concerns that tile and its pins. Four-state simulation
equivalence, system-wide ISA refinement and coherence of the connected
64-hart system are separate obligations.

#### Independent power-up states

#### Deterministic reset and independent traces

Use [boom64-reset.yaml](../../examples/products/boom64-reset.yaml) for the
64-hart Large BOOM v4 product with `system.reset: deterministic`.
The policy applies to both synthesis exports of the tile and shared system.
The default product retains its original initialization semantics.
The same compiled generator accepts either specification.

```sh
export FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1
make verify-native-reset
make verify-boom-power
make verify-boom-reset-trace
```

The first target produces `build/products/boom64-hw-reset/` with the
usual 67 checks. The other two targets independently re-elaborate the
pinned generator, emit both backends and check their ordered SV hashes.
They need Lean 4.29. The boot regression also needs Icarus. The paired
proof uses the native generator's events for both backends. Scala
frontend comparison is a separate hardware digest and timing check.

**Hardware contract.** [The reset pass](../chipyard/boom_reset.py) runs on
split SystemVerilog after CIRCT. It accepts two reviewed, hash-pinned
inputs, one native HW/Comb/Seq and one FIRRTL release. The pass checks
the entire transformed file list before writing it. The upstream Chisel
sources remain unchanged. This changes hardware, including the reset
behavior of the comparison reference.

1. Apply synchronous active-high reset for at least one rising edge.
   Ordinary writable registers, including `mscratch` and `sscratch`,
   clear on that edge. Self-holds and literal-only registers that the
   synthesis imports fold become explicit constants.
2. [The SRAM pass](../chipyard/boom_sram.py) preserves addressed payload
   writes and clears a separate packed validity vector per writable lane.
   A write during reset can change the array. Validity stays zero.
   A later write marks exactly its addressed lanes valid. A read returns
   zero for each unwritten lane and the actual payload for each valid
   lane. The mask uses the same address as the data, including registered
   addresses. A first partial write therefore cannot reveal stale bits in
   another lane. Reset provides logical initialization, **no physical data
   erasure**.
3. A single bit, `fcStart`, samples the external reset. While either is
   high, the tile drives **all 58 raw outputs** to zero, including ready,
   valid and inactive payloads. The next edge with external reset low runs
   the existing BOOM reset assignments, including nonzero initialization.
   This adds one recovery cycle. There is no row-by-row startup delay.
   A local reset with outstanding transactions needs a separate system
   protocol. Use a coordinated system reset.

**SRAM inference.** Run `make verify-boom-inference` with Yosys or
`yowasp-yosys` on PATH. Use `YOSYS=/path/to/yosys` for a specific tool.
The [test](../../tests/boom_memory_inference.py) re-elaborates both original
exports, infers each memory before and after the change and compares all
`$mem_v2` parameters and complete write logic including clocks. It also
maps memory primitives for Xilinx 7-series devices. The [Yosys 0.72
report](../../benchmarks/boom64-sram-inference.json) records both results.

| Export | Definitions | Instances per tile | Extra validity bits per tile | Synchronous-read definitions | XC7 block / distributed / unmapped definitions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Native | 41 | 99 | 55,741 | 5 | 2 / 34 / 5 |
| FIRRTL | 40 | 96 | 55,645 | 5 | 2 / 34 / 4 |

Both versions map `dataArrayB_256x512` to eight RAMB36E1 primitives and
`l2_tlb_ram_512x45` to one per instance. BIM and two tag-array definitions
change distributed RAM primitive mix. The pre-existing multiwrite
memories that lacked an XC7 mapping still lack one. Counts precede
whole-chip optimization. The validity flops and read masks consume area
and can affect timing and reset fanout. ASIC SRAM mapping, place and route,
area, timing and power have no sign-off.

**Why the proof can use a logical memory.** The [Lean memory model](../../formal/BoomSRAM.lean)
represents a physical word by its payload and validity map. Its image
keeps only valid lanes. `outputs` identifies the read response at every
bit. `allWrites` proves equivalence through an ordered list of writes,
including overlapping ports with last-write priority. `successor` proves
that clearing validity alone gives the same image as a parallel logical
clear, even if payload writes proceed. `feedback` lifts these laws to
arbitrary simultaneous instances, read-dependent commands and finite
traces. Every payload and every validity bit can start independently.

[The checker](../chipyard/boom_sram_proof.py) builds a restricted memory
description for each changed definition. Lean re-renders the physical
and logical SystemVerilog from the same description and checks both
complete module byte strings using kernel reduction. The encoding
carries the length and the base-256 value. Lean proves concatenation
and injectivity, including trailing zero bytes. The driver checks that
all other files, their order and the reviewed synthesis digests match.
[Mutation tests](../../tests/test_boom_sram.py) change a mask, a read lane,
a validity update and a reset bit. All four violate the rendering check.
An Icarus test inspects a partially written word before and after a second
reset with a simultaneous write. It checks both raw and visible values.

**From the instance ports to Lean.** The [controller importer](../chipyard/boom_sram_controller.py)
uses CIRCT's elaborated child connections. It asks for
`--transition --signature --state-layout --memory-inputs`. Each input
has an instance path, module name, port name, width and actual expression
in the enclosing transition's SSA namespace. A parent inverter, constant
or mask permutation therefore changes the proof term. The importer checks
both memory inventories and requires a direct top-level reset connection.

CIRCT reads the common hierarchy with the certified logical memory leaves
so that the existing read and pipeline logic operates on the masked image.
The driver discards the whole-array update equations at those boundaries.
It replaces them with ordered commands from the actual ports, using the
guards, lane slices and assignment order of the checked memory description.
Each command contains the enable, address and data. A disabled command
carries zeros. A write into a wider native memory uses the existing field
projection on the **write data**. Reconstructed native reads admit
arbitrary values for the unused bits on every edge. The reference receives
the retained fields.

The paired transition compares the ordinary registers, all pins and 339
ordered write assignments for 96 observable instances. The three other
native instances are the ROB debug write-data arrays. Their payloads
do not reach the pins or the transitive feedback set. The command slots
occupy the array positions in each intermediate result. `materialize`
replaces every slot with the current masked SRAM **before** evaluating
any read, preserving adjacent non-memory fields in mixed banks. A command
can never feed back as the next memory word.

[Lean's SRAM controller](../../formal/BoomSRAMController.lean) checks
the geometry, port order and lane identity against both leaf tables.
`Shape.readBit` proves the packing rule for each bit. The unpacked array
puts the highest address in the low bits of the CIRCT value. The packed
validity vector indexes the original address. `Shape.advance` executes
the decoded commands in order on the payload and validity map. During
reset the payload after the edge is completely arbitrary on each side.
This includes real writes on that edge. Validity still clears. On all
other edges the writes are determined by the connected controller.

[The trace theorem](../../formal/BoomSRAMTrace.lean.in) uses this
construction to remove both former `Shell.Import` premises. The earlier
abstract shell is gone. `importEdge` proves that projection of one
physical step yields one logical step, for any controller and every
physical state. `hwImport` and `firrtlImport` instantiate the result on
the two generated controllers. `edge` combines those theorems with
the checked equality of the controller equations. The memory operations
use the two-state synthesis interpretation of disabled and out-of-range
reads. [Regression tests](../../tests/test_sram_commands.py) check two
instances, a narrowed word, stale payload masking and mutations to the
parent connections that leave the leaf definitions untouched.

**Symbolic trace proof.** [The driver](../../tests/verify_boom_reset.py)
imports the two ordered logical tiles from scratch and checks ten RAM projections.
The [bank generator](../chipyard/boom_reset_trace.py) quantifies every
operand of the actual native next-state expressions, substitutes only the
external reset bit and proves a constant result. Ordinary bank equivalence
transfers this result to the paired FIRRTL transition. The composition
applies each lemma to its actual pin list. A matching error in both
backends, such as a deep register that holds during reset, passes a
paired comparison and fails the constant-image proof. A small
[negative regression](../../tests/test_boom_reset.py) tests this case.

| Component | Fields in feedback | Banks |
| --- | ---: | ---: |
| Immediate output dependencies including `fcStart` | 119 | 8 |
| Upstream registers | 519 | 12 |
| Next two layers | 1,649 + 5,885 | 23 + 33 |
| Remaining transitive reads | 9,118 | 112 |
| Fixed point | 17,290 | 188 |

The closure checks every field in the union of the two imported
dependency graphs, requires exactly one update per field and leaves zero
unmatched reads. The argument proceeds as follows.

* `clearStep` proves the reset image of the controller frame. Only
  `fcStart` is set. `resetEdge` includes the physical SRAMs and shows
  that all retained lanes read as zero even when the raw bits differ.
* `suffix` derives agreement for arbitrary finite continuations by
  induction on `edge`. All invalid TileLink payloads, subsequent resets,
  stalls, and the final visible feedback image remain in the statement.
* `independentSRAM` takes two independent initial states, a common
  first stimulus with reset asserted, two arbitrary streams of raw
  reset payloads and a common input suffix. The only proposition it
  requires is assertion of that first reset. `qualifiedSRAM` includes
  both leaf certificates and the checked instance attachments.

Inspect `build/native-hw/command/BoomFullTrace.lean`, `BoomSRAM.lean`,
`BoomSRAMController.lean`, `StateLayout.lean` and `BoomFullTrace.json`.
The [separate Lean consumer](../../formal/BoomSRAMAudit.lean) requires
both edge statements and the final trace statement without additional
hypotheses. The driver imports the freshly built module and type-checks
that consumer before writing the report. To repeat the signature check
without rebuilding the proof, run this from the repository root.

```sh
LEAN_PATH=build/native-hw/command .tools/sail/lean/bin/lean -DwarningAsError=true formal/BoomSRAMAudit.lean
```

This checks the public theorem types. For the full dependency traversal
use the [axiom audit](#64-hart-soc-trace-and-axiom-audit). It captures
the private declarations before releasing the large Lean proof objects.

The theorem applies to the two-state, rising-edge translation of the
deterministic BOOM tile. The translation still trusts SystemVerilog
elaboration, CIRCT lowering, signal identification, and generation of
Lean terms and port connections. Lean checks the restricted RAM
serializations and circuit equations. It does not verify a general
SystemVerilog parser or compiler. The separate raw replay below reads
the unmodified physical exports directly. There is no claim about
pre-reset samples, four-state startup, ISA refinement or liveness.
The connected system uses the tile proof once per hart.

**Direct physical reset and boot replay.** A second, independent check
runs on the actual SRAM exports. [RTLReset](../../formal/RTLReset.lean)
proves an abstract interpreter sound for [RTLReplay](../../formal/RTLReplay.lean).
Abstract values include unknown words, unknown bits and known constants
of arbitrary width. The [generated checker](../../formal/BoomResetReplay.lean.in)
uses `native_decide` on both complete decoded programs. For correctly
sized arrays with legal one-bit fields and reset high, all pins are zero
and every non-payload successor except the recovery pulse is zero.
The ordered ABI pins the payload exceptions to 99 native and 96 FIRRTL
arrays. Every array must have corresponding validity metadata.
`bothClearValidity` checks those maps and `bothClearMscratch` checks
the actual 64-bit CSR slots. The two raw payload arrays may differ
indefinitely while their observable values agree.

| Export | Raw state fields | Fields constrained on reset | Total state bits | Replay instructions |
| --- | ---: | ---: | ---: | ---: |
| HW/Comb/Seq | 55,845 | 55,746 | 1,193,620 | 303,369 |
| FIRRTL | 35,369 | 35,273 | 1,097,309 | 283,111 |

The [boot program](../../formal/BoomPowerBoot.lean.in) asserts reset on
cycles 0–24 and recovers on cycle 25. It accepts an instruction Get on
cycle 30 and four D beats on cycles 31–34. Both scratch reads, seeded
with 0 or 73, lead to an accepted zero word store at `0x02000000` on
cycle 95. A separate `csrw` and `csrr` program starting with opposite
whole-state fills stores all 64 ones on cycle 96. The [Icarus test](../../tests/boom_power_boot.sv)
compares all 1,127 output bits on every cycle of twelve runs against
Lean. Icarus gets explicit initial values and
block-entry assignments for automatic variables. Lean reads the actual
synthesis exports. The replay artifacts are in `build/native-hw/power/`.

The replay check trusts native evaluation, the CIRCT import, instruction
encoding and ABI binding. The [translation test](../../tests/test_replay.py)
cross-checks both encodings on a small circuit over 4,096 combinations.
The symbolic and executable representations are independently checked.
A general proof that the translators coincide is still open.

#### 64-hart SoC trace and axiom audit

`BoomSoC.independent64` compares the two deterministic `NativeSystem`
exports from **independent initial chips**. Assert the common synchronous
reset on the first rising edge. For any finite continuation with common
AXI and external interrupt inputs, all 201 bits of the 27 top outputs
agree at every sample starting with that first edge. So do all 1,127
bits of the 58 outputs of each of the 64 tiles, including open status
pins and inactive TileLink payloads. There are no fairness, protocol,
initial state correspondence or response latency hypotheses. Both
sides can see further resets and arbitrary stalls. The input record
also supplies common per-hart padding for unused controller bits.

```sh
export FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1
make verify-boom-axioms
# Repeat only the consumer and transitive audit on those objects
LEAN_PATH=build/native-hw/soc:build/native-hw/command .tools/sail/lean/bin/lean \
  -DwarningAsError=true formal/BoomSoCAudit.lean
python3 tests/boom_axioms.py --soc build/native-hw/soc
# Optional shared cache inference alongside the SoC mutation tests
YOSYS=/path/to/yosys python3 tests/test_boom_soc.py
```

`make verify-boom-axioms` depends on `make verify-boom-soc`, which builds
the product and both tile proofs. The audit uses Lean 4.29 and its
`leanc` from `.tools/sail/lean`. Inspect `build/native-hw/soc/BoomSoC.lean`,
`BoomFabric.lean`, the two instruction streams and their signatures.
The [trace report](../../benchmarks/boom64-soc-trace.json) records both
RTL file sets, the controller program, both private programs and proof hashes.
The private exports live in `build/native-hw/command/{hw,firrtl}.{ssa,ops}`.
They include the ordered inputs, outputs and state. Keep them with the
objects when repeating the strict audit.

**Product boundary.** The [spec](../../examples/products/boom64-reset.yaml)
selects 64 Large BOOM v4 harts, identity routes, eight transactions,
a 16 KiB shared cache and a 256 MiB memory region. The qualification
regenerates the tile and platform from the same native frontend through
HW/Comb/Seq and the FIRRTL release pipeline. Both systems use the same
boot image, devices, memory interface, response logic, fabric and wrapper.
The hardware hashes on the native side must match the published product.
Scala frontend comparison is a separate [cold build experiment](../chipyard/GENERATORS.md#deterministic-reset-cold-builds).

Resetting just the tiles left two observable differences. The old
shared fault bit could escape at the first sample. Invalid AXI addresses,
IDs, data, strobes and last could retain old queue contents after reset.
[The shared reset pass](../chipyard/soc_reset.py) clamps the affected
outputs during reset and initializes queue state, transaction slots,
directory, reservations and response registers. It preserves timer
and interrupt reset values. The 1,024 × 146-bit shared memory keeps its
addressed payload writes and gains a 1,024-bit validity vector. The
ordinary platform's presence bits remain. Yosys inferred the same memory
parameters, clock and write logic and 784 XC7 `RAM64M` cells for both
native leaves. This experiment measures leaf inference only. No area,
timing or secure erasure guarantee follows from it.

**Composition.**

1. [The driver](../../tests/verify_boom_soc.py) imports each complete
   link into Moore and captures the port lists and exact RTL fragments.
   [The wiring proof](../../formal/BoomWiring.lean.in) independently
   serializes all 64 rows of the original wrapper and the opened wrapper
   passed to the controller importer. The kernel checks the header,
   instances, selectors and trailer, and both versions of the platform
   around the shared RAM. It checks the 64 distinct hart IDs, reset,
   interrupts, external pins, 21 request lanes and 21 return lanes,
   including the bit positions after reset injection and width truncation
   on input. It also proves the shared RAM row order and decoding of the
   157-bit write packet. A negative test feeds the kernel a hart-31 row
   misrouted to hart 30, bypassing the Python connection check.
2. [The CIRCT exporter](replay.h) visits each opened controller twice.
   One export contains numeric replay instructions. The other retains
   source operation names and comparison direction. [The packer](../../tests/circt_ssa.py)
   converts the latter to a two-state graph with 56-bit rows, a separate
   width table and arbitrary-width literals. [The Lean compiler](../../formal/CIRCTSSA.lean)
   lowers the graph to 24 replay opcodes. Its semantics uses the original
   operand order for all four greater-than comparisons. The proof checks
   each primitive and inducts over the instruction list for arbitrary
   state and inputs. [The binding theorem](../../formal/CIRCTBinding.lean)
   checks every lowered operator, width, argument, output and register
   successor in these two exports. Each has 87,543 operations and
   1,231 register fields (24,354 bits).
3. [FabricReset](../../formal/FabricReset.lean) checks operand bounds,
   types, topological dependencies and an abstract reset value for each
   operation. [The generator](../../tests/fabric_certificate.py) proposes
   witnesses in pages of 256 entries. Lean checks contiguous slices,
   composes them with matching endpoints and proves agreement with the
   reset interpreter. Eight independently compiled modules partition the
   work. The result determines all top outputs and register successors,
   including nonzero timer masks. Tile replies and the RAM write packet
   may differ on the first edge. A separate decimal decoder compares the
   packed program with the text export during the build.
4. [The composition](../../formal/BoomSoC.lean.in) indexes the tiles by
   `Fin 64`. The equations `stable` and `stableRef` show that current tile
   outputs are independent of the same-cycle fabric replies. `resetCycle`
   uses tile convergence and RAM invalidation even when feedback differs.
   `connected` and `nextCycle` preserve equality of visible tile state,
   shared RAM image and fabric registers. Induction gives `independent64`.
   `qualified64` includes both graph bindings, wiring checks, RAM byte
   certificates and program decoding. `translatedTrace` lifts compiler
   correctness through the feedback loop. `sourceIndependent64` compares
   traces running the two source graphs directly. An [independent
   consumer](../../formal/BoomSoCAudit.lean) checks these statements.

**Lowering and private tile extraction.** The [word proofs](../../formal/NativeRewrite.lean)
check 28 equations for the native path. These include width conversion,
nested extracts, lane masks, indexed reads with padding, shifts with
wide counts, bitwise operations, arithmetic and comparisons. They state
their width and signedness conditions explicitly. Division and remainder
require nonzero divisors and are word lemmas outside the SSA instruction
set. The lemmas describe individual rewrites after type resolution. No
proof currently reconstructs a derivation for every call to the C++ builder.

The `--paired-replay` mode of [circt-lean](circt-lean.cpp) performs one
SystemVerilog import, clock check and hierarchy expansion per graph.
Two walks number the wires independently. One exports normalized
HW/Comb/Seq instructions with the original comparison directions. The
other exports numeric interpreter opcodes. With `--state-layout` the
symbolic exporter runs on this same graph. [Regression tests](../../tests/test_replay.py)
compare each stream byte for byte with the single-mode exports.
A shared frontend error can still affect all three.

| Private logical BoomTile | Direct HW | FIRRTL reference |
| --- | ---: | ---: |
| Primary inputs excluding clock | 29 | 29 |
| Outputs, including inactive payloads | 58 | 58 |
| Current registers and logical arrays | 55,516 | 35,043 |
| Selected feedback fields | 17,290 | 17,290 |
| Instructions before slicing | 299,289 | 279,188 |
| Instructions retained | 177,570 | 199,927 |

The selected fields are the union of the initial feedback set and
all successor banks. The reference does not read 48 of those fields.
Keeping them on both sides checks their successors as well. These are
the logical reset graphs, before replacing the parallel RAM clear with
validity bits. The physical memory and ordered writes retain their
separate byte and controller proofs.

1. [The witness generator](../../tests/private_certificate.py) encodes the
   two graphs separately in 62-bit rows with 19-bit operand IDs, widths,
   and yields. A sparse literal table holds wide ROMs. It proposes a mask
   by visiting the dependencies of every output and selected successor.
   Lean checks the two tables, including all omitted operations. The
   [validator](../../formal/CIRCTPrivate.lean) checks every operand,
   result width, topological reference, output and register successor.
   It proves that lowering the named graph yields the complete replay
   program and agrees on every step. Sixteen modules divide the row
   checks per graph. Each uses kernel reduction over short intervals.
2. [The extraction proof](../../formal/CIRCTSlice.lean) checks closure
   of the proposed mask. It distinguishes literals, lengths and offsets
   from wire indices. A dropped instruction becomes a zero of the same
   width at its old ID. The fold proof shows that every kept value
   agrees, then projects all outputs and the kept register results.
   [Induction](../../formal/CIRCTTrace.lean) gives `PrivateHW.certified`
   and `PrivateFIRRTL.certified`. For each backend, the complete replay
   and sliced graph give identical output traces for arbitrary finite
   input sequences with the right arity. Initial states must agree on
   the kept slots. The other slots may differ from the first edge.
   This comparison within each backend requires no reset.
3. [The output proof](../../formal/CIRCTPorts.lean) follows the graph
   one instruction at a time. Each proved value persists through every
   later append. [Generated proof terms](../../tests/private_ports.py)
   bind every one of the 58 results directly to `BoomOutputs.hw` or
   `BoomOutputs.firrtl`. `PrivatePair.agree` compares the two complete
   graph observations with 120 shared arguments and all other slots
   independent. Those arguments consist of reset and 119 state fields.
   The proof includes all three two-row RAM reads and packed shifts.
4. `PrivateBridge.attachedHW` and `attachedRef` reconstruct those arguments
   from the bank state and primary inputs and prove functional equality
   with the observation functions of `BoomFullTrace`. `PrivateBridge.trace64`
   runs the private graph observations and shared controller graphs
   directly in the reset-starting 64-hart feedback loop. It uses the
   existing symbolic equations for private register and SRAM updates.
   `PrivateBridge.lowered64` executes the shared replay program. On
   each side it independently selects either the complete private replay
   program or the sliced private graph for the observations. The same
   proof handles all four combinations. It uses both sets of checked
   rows and the extraction theorem inside the SoC proof.
   [A separate consumer](../../formal/BoomSoCAudit.lean) fixes the required
   theorem signatures. [Negative tests](../../tests/test_private_certificate.py)
   prove rejection of ten corruptions, including an exchanged comparison,
   a cut live input, bad ROM data and a forward reference in both exports.

**Register and SRAM successors from the normalized graphs.**
[Next-state extraction](../../formal/CIRCTNext.lean) takes a design, its
row-width table, the old register vector and the primary input vector.
It computes all internal values itself. For each backend, `nextState`
proves equality of the complete pair of outputs and successors against
`CIRCTSSA.run`. The only premises are the two array lengths. The theorem
includes slots outside the observable slice and requires no reset,
power-up relation, address restriction or single-writer assumption.

| Driver or resource | Direct HW | FIRRTL reference |
| --- | ---: | ---: |
| Masked register | 32,350 | 4,571 |
| Selected register | 23,063 | 30,372 |
| Concatenation | 3 | 3 |
| Input bypass | 1 | 1 |
| Logical SRAMs | 99 | 96 |
| Row insertion sites | 360 | 339 |
| SRAMs in the feedback slice | 96 | 96 |
| Row insertion sites in the slice | 339 | 339 |

[Python](../../tests/private_next.py) supplies the proposed slot
classification and row widths. Lean checks every driver against the
named graph in blocks of at most 128 slots. A scalar driver samples
its operands before the consuming operation. A memory plan follows
both sides of each mux back to a clear or that slot's own old value.
The decoder rejects unsupported operators, foreign base arrays, wrong
row widths and exhausted recursion bounds. The bound of 24 limits
the depth of the combinational write tree. It does not bound trace
length. Execution resolves guards, then applies an ordered list of
row writes. The proof handles overlapping writes and out-of-range
indices under the normalized two-state semantics.

`PrivateHW.nextTrace` and `PrivateFIRRTL.nextTrace` compare each
extracted tile's output history with its replay program. In the
[64-hart proof](../../formal/CIRCTFeedback.lean), `CIRCTSSA.Feedback.hw64`
and `firrtl64` compare the extracted machine with the original normalized
machine on the **same side**. They include the shared controller and
return both the observations and the entire final system state. The
machine clips tile inputs and old state to declared widths. The
`stableHW` and `stableRef` lemmas justify sampling outgoing requests
before feeding back the controller's same-cycle response. These
statements cover arbitrary finite input histories and arbitrary
shared RAM reset data. No symbolic private update function participates
in this comparison.

**Connecting the two exports.** [Deep.qualified64](../../formal/CIRCTComplete.lean)
bundles the physical SRAM equalities with the reset-first source-graph
trace. Both private transitions in [Deep.source64](../../formal/CIRCTDeep.lean)
sample their own normalized CIRCT graph. Each uses one valuation for
the 58 observations, eight immediate banks and 180 deeper banks. The
latter cover 17,171 successor fields, including 93 memory commands.
Together the banks cover the 17,290 fields in the closed feedback set
exactly once per export. The two initial states and their noise streams
are independent. A common first reset and common external stimuli drive
the compared finite traces.

1. [The bank generator](../../tests/private_deep.py) follows each graph
   cone and proposes a topological table of operands, widths and results.
   [CIRCTTerms](../../formal/CIRCTTerms.lean) builds shared Lean expressions
   for [typed gate lemmas](../../formal/CIRCTLogic.lean). Each `linked`
   theorem checks the actual graph slots against the already verified bank
   function on arbitrary inputs. The metadata guides proof construction.
   It cannot supply a successful equality to the kernel.
2. [CIRCTRoute](../../formal/CIRCTRoute.lean) reads the checked bank calls
   in the compiled feedback tree, including the original pin numbers,
   register slices and padding inputs. It constructs a balanced lookup
   for the 17,310 distinct coordinates of the deeper banks. Additional
   immediate and observation inputs fill the gaps. Each `bound` theorem
   checks every use of a coordinate. One congruence proof removes all
   bit-vector round trips in an application. The product equalities
   preserve the actual supply, advance and feed tree order. The 180
   original symbolic equalities remain proof steps for the comparison.
3. [Row extraction](../../formal/CIRCTRowLink.lean) derives the 339
   ordered writes to 96 memories on each export, including the three
   outbound queues. The [command proofs](../../formal/CIRCTCommands.lean)
   check the sampled enables, write modes, masks, addresses and payloads
   against the command slices. `connected0` through `connected95` check
   the selector used by `fire` and the visible image produced by
   [Memory.physicalPacket](../../formal/CIRCTStore.lean).
4. [The readback proofs](../../tests/private_physical.py) follow each
   slot through `materialize` to the previous visible RAM contents.
   [CIRCTPhysical](../../formal/CIRCTPhysical.lean) relates the graph's
   actual next array to the packed physical image with arbitrary reset
   noise. For ten wider native memories, [row projection](../../formal/CIRCTProjected.lean)
   commutes with reset and the ordered writes, including a three-writer
   register file. This establishes equality on all retained bits. Padding
   may vary independently. `PrivateHW.allImages` and
   `PrivateFIRRTL.allImages` collect the 96 concrete equalities per side.

[Mutation tests](../../tests/test_private_deep.py) replace a same-width
register destination and a three-write SRAM payload in each graph.
[Row tests](../../tests/test_private_rows.py) exercise stale rows,
incorrect lane selection, collisions and out-of-range writes.

**Kernel proofs for the private tile.** The generated paired expressions,
pin ordering, state widths and equality propositions are unchanged. For
the [pinned logical exports](../chipyard/boom_reset.py), the
[proof selector](../chipyard/boom_gate.py) chooses a tactic for each
qualified bank. A failed tactic stops the build. The selector never
substitutes a previously checked Boolean result or retries a failed
kernel proof with native evaluation.

* [Word lemmas](../../formal/BoomNormalize.lean) handle predictor masks,
  branch priority and counter selection. [Cache lemmas](../../formal/BoomCacheNormalize.lean)
  cover selectors, register holds and lane ordering. [Core lemmas](../../formal/BoomCoreNormalize.lean)
  cover register enables, command priority and fetch masks. These
  simplifications removed 24 native checks.
* [GateProof](../../formal/GateProof.lean) removed 36 more, including
  all seven remaining output certificates. It proves an equality of
  bit vectors by rewriting the comparison to a Boolean expression. It
  memoizes the proofs of shared expressions and uses bit lemmas for
  concatenation, extraction, masks, muxes, ripple carries, comparisons,
  barrel shifts and small constant strides. Unsupported expressions can
  remain arbitrary Boolean inputs. That abstraction can make a true
  equality harder to prove.
* For each Boolean gate, a Lean theorem rules out the incorrect input
  and output combinations. The tactic writes the corresponding clauses
  and the negated goal to a temporary DIMACS file. The pinned Lean
  toolchain's CaDiCaL supplies LRAT hints. The tactic walks backwards
  from the empty clause, then builds ordinary Lean terms for the
  necessary reverse unit propagation steps. An UNSAT exit code alone
  cannot close a goal. The kernel checks the resulting term against the
  original equality. This replay supports the unit propagation fragment
  used here. Arbitrary RAT steps have no proof rule in the tactic.
* For repeated lanes the tactic splits the conjunction, abstracts common
  subexpressions, and proves one universally quantified Boolean lemma per
  distinct pattern. It applies that lemma to each lane's actual operands.
  If treating the common signals independently loses a needed relation,
  the tactic opens additional gates.
* [GateSweep](../../formal/GateSweep.lean) first numbers the Boolean
  wires without constructing SAT proof terms. A [C++ search](gatecuts.cpp)
  uses 512 simulated assignments to suggest equal wires. It tries
  replacing internal gates with independent inputs to shrink each
  candidate proof. A bounded three-valued search filters collisions.
  Its output contains only wire indices. A collision or a faulty search
  cannot certify an equality. Lean must prove each proposed replacement
  under **all** assignments to its input wires and combine those proofs
  by congruence.
* For at most 15 independent inputs, Lean represents each Boolean
  truth table as a natural number. A symbolic row selects the actual
  input values. Theorems for each operator relate this row to the
  original Boolean expression. The kernel checks packed arithmetic
  by definitional equality. The tactic shares identical abstract proof
  patterns across wires. Wider cuts use LRAT. The residual goal can
  be split into lanes or proved jointly when many outputs share logic.
* Packed reads use a mux per address bit when the widened shift
  distance can represent the maximum offset. A proof of this bound
  prevents accidental removal of modular wraparound. For differently
  sized multipliers, [GateMul](../../formal/GateMul.lean) first proves
  agreement on the low operand bits. The product congruence then
  applies only to the corresponding low result bits.

* The barrel shift, slice, resize and append lemmas specialize their
  index comparisons before rewriting the data expression. For example,
  the right-shift rule checks the arithmetic identity
  `2^k + i = u` and `u < w` and exposes bit `u` directly. This avoids
  reducing a conditional over the entire floating-point datapath when
  the kernel checks the next bit. It also preserves the distinct sign
  fill, zero fill and out-of-range cases.
* [GateResolve](../../formal/GateResolve.lean) replays large joint
  comparisons by resolution. Two natural numbers encode the positive
  and negative literals of a clause. A routing tree maps each index to
  an actual Boolean wire. Lean checks that lookup when it imports a
  gate clause. Resolving opposite literals removes the pivot from the
  two masks and unions the remaining literals. A clause carries a proof
  that falsifying all its literals implies a contradiction. The final
  masks must both reduce to zero. Neither the solver's learned clauses
  nor the tactic's computed masks serve as axioms.
* The replay follows the empty clause backwards before numbering wires.
  It shares a lookup proof for each used wire and keeps intermediate
  mask expressions symbolic. Comparing separately reduced mask literals
  at every step was particularly expensive on the issue and FPU paths.
* [GateSupport](../../formal/GateSupport.lean) uses the original solver
  trace to choose which gates to expand in a single output bit. A second
  proof establishes the bit for arbitrary values on the exposed wires.
  [GateReuse](../../formal/GateReuse.lean) matches that theorem against
  subsequent bits. Repeated occurrences of an input must map to the
  same expression. The integer and floating-point rename snapshots each
  compare 4,032 bits with this approach.
* The shared BIM predictor proof rewrites a 44-bit command packet
  padded to a 2,048-bit slot. The padding lemma proves the zero extension
  exactly. All original transition outputs remain in the comparison.

Build the helper with `make direct-tools` and run
`python3 tests/test_gate_proof.py`. The tests check transitive dependencies
and include incorrect cuts, malformed graphs, invalid LRAT hints, a
wrapped offset and mismatched multiplier operands. The resolution test
also bypasses the wire simplifier to exercise the conflict proof directly.

**Canonical graph images and packed RTL.** The proof runs a second
backend in Lean, starting at the normalized graph. This path does not
call Slang or run a CIRCT pass to construct the two-state module.
Reproducing the graph from the original design still uses both tools.

| Artifact stem | Operations | State slots | Image bytes |
| --- | ---: | ---: | ---: |
| `TileHW` | 299,289 | 55,516 | 3,403,534 |
| `TileRef` | 279,188 | 35,043 | 3,056,971 |
| `FabricHW` | 87,543 | 1,231 | 835,386 |
| `FabricRef` | 87,543 | 1,231 | 835,386 |

For each stem, `make verify-boom-soc` writes a binary `.fcg` and an
inspection `.sv` in `build/native-hw/soc`. To replay the file checks and
adversarial tests against an existing qualification, run

```sh
make check-boom-images
```

1. [GraphImages](../../formal/GraphImages.lean) makes the existing private
   proof values executable. Two definitional equalities check the copies
   against the actual tile constants. The shared graphs already have
   executable definitions.
2. [GraphWire](../../formal/GraphWire.lean) uses unsigned base-128
   varints, low seven bits first, bit 7 indicating continuation. Six
   independently length-prefixed sequences carry input widths, output
   widths, register widths, nodes, result IDs and all wire widths. Each
   node has five numbers in tag, width, a, b, c order. Tags 24 through 27
   preserve the four greater-than predicates without commuting operands.
   The codec preserves out-of-domain tags too. A separate graph obligation
   establishes well-typed hardware. `Wire.roundtrip` proves successful
   recovery of every graph. `Wire.exactBytes` proves that accepting a byte
   array as a particular graph is equivalent to exact equality to its
   canonical encoding. This rejects extra bytes and redundant digits.
   `Wire.putFast` checks the stack-safe encoder used for large ROMs.
3. [SVExpression](../../formal/SVExpression.lean) translates all 28
   operators into sized expressions. The semantics use unsigned packed
   vectors with explicit signed operations, a low lane at index zero,
   and guards on dynamic selects. [SVModule](../../formal/SVModule.lean)
   separates net definitions, output drivers and register D inputs.
   `SV.allWires` and `SV.correct` preserve every wire, observation and
   next state. There is no implicit initialization. The Nat extension
   on malformed or out-of-range inputs has no SystemVerilog claim.
4. [SVProjection](../../formal/SVProjection.lean) reads one snapshot of
   ports, next registers and internal signals per evaluation. Its
   metaprogram replaces graph reads in the three immediate queues and
   all 180 deeper banks. A missing bank, an unbound argument or a wrong
   field prevents the proof from checking. The kernel compares the
   resulting projection to the original frame on each side.
5. [SVTrace](../../formal/SVTrace.lean) decodes and executes both pairs
   of images. `SV.hw64` and `SV.ref64` preserve the complete per-export
   flat-array simulations, including final state. `SV.qualified64`
   requires a **successful common result** for both decoded, banked
   64-hart systems from independent power-up, first reset asserted and
   arbitrary finite continuations. It includes controller links, wrapper
   wiring, command selectors and physical SRAM images. The independent
   [consumer](../../formal/BoomSoCAudit.lean) names the concrete operands
   and both projections.

The separate [file reader](../../formal/CheckGraphFiles.lean) parses
the raw named SSA streams and ordered signature widths independently
of the Python table packers. It compares the complete encodings with
those of the theorem values, rereads each file and renders from the
decoded bytes. The report records all eight artifact hashes and the
reader hash. The file tests flip an SSA operand and a graph byte and
invert a rendered driver. The [simulation](../../tests/test_sv_module.py)
exercises all operations over 144 clock cycles and two wide ROM fixtures.
These are executable checks. The file reader, Lean execution machinery,
text renderer, JSON parsing and operating system I/O are outside the
kernel proof. The four renderings have numbered ports and flattened
state. The product retains its original SRAM implementations.

In this run Icarus parsed the four complete files and elaborated both
controllers. Full Icarus elaboration of the native tile was stopped after
six minutes. Both tiles and both controllers passed `circt-verilog
--import-only` separately. Neither import nor simulation establishes
the correspondence of printed SystemVerilog with the AST. The separate
file generation and readback took 23.24 s and about 1 GiB maximum RSS
in one development run. This time excludes checking the proof modules
and is outside the [cold product benchmark](../chipyard/GENERATORS.md#deterministic-reset-cold-builds).

#### What Lean reads from the original SystemVerilog

The deterministic qualification retains the unflattened
`hw.BoomTile.sv` and `firrtl.BoomTile.sv` **before** importing them.
It also stages each export's `NativeResponses.sv`, `NativeMemory.sv`,
`NativeFabric.sv`, `NativeDevices.sv` and `NativePlatform.sv`.
The native files must match the published product. All twelve file hashes
are recorded in [the report](../../benchmarks/boom64-soc-trace.json).
Run `make check-boom-source` on a qualified build to recompile the 46
source proof modules, check the independent consumer, repeat the
structural checks and run the mutation tests. This replay imports the
existing bank proofs. `make verify-boom-axioms` builds the whole chain.

[Original.qualified64](../../formal/BoomOriginal.lean) proves a common
successful trace with **mixed source and graph semantics**. It quantifies
over independent initial states and noise streams, a shared first
reset edge and every finite continuation. It instantiates the following
checks for both sets of bytes.

* [BoomSource](../../formal/BoomSource.lean) recognizes the tile port
  declarations, sampled reset, holdoff test and all 58 guard assignments.
  [BoomShell](../../formal/BoomShell.lean) proves the sampled D input
  and masks agree with the concrete graph nodes. The execution rejects
  a changed test, sample or output polarity.
* [Channel text](../../formal/BoomChannelsText.lean) covers physical
  memory reads, the five two-entry queues, TileLink buffer wiring and
  the additional native passthrough. [Channel semantics](../../formal/BoomChannels.lean)
  evaluate all 21 fabric-facing pins from pointers, fullness and masked
  RAM images. The packed word order reverses the physical address order.
* [Status text](../../formal/BoomStatusText.lean) includes the two
  spellings of the constant drivers, CSR and ROB connections, counter
  concatenation, and the three 32-entry valid banks.
  [Status.outputsHW and outputsRef](../../formal/BoomStatus.lean)
  prove that the combined 58 outputs equal the corresponding graph
  outputs **for every valuation** of the input and state slots.
  The source function computes time from the 58 high and six low bits.
  ROB empty requires equal head and tail and no valid bit at the head.
* [The composed machine](../../formal/BoomOriginal.lean) checks the
  selected byte strings against those grammars before executing. It
  supplies the source output vector to each tile projection and takes
  the `fcStart` update from the source clocked assignment.
  [The independent consumer](../../formal/BoomSoCAudit.lean) names
  both distinct inputs and requires two successful results.

The [Lean structural reader](../../formal/CheckBoomSource.lean) also
walks the original hierarchy independently of Slang. It checks clocks,
clear propagation and assignment structure, memory masks and write
order, driver conflicts, and the correspondence of state names and
widths to the SSA header. It checks 186 fixed ABI positions per side
for the output state, tile inputs, upstream queues, arbiter and CSR/ROB
operands. The reader also
checks the 67 base memory positions and the names, offsets and widths
of the 155 read registers following them. It uses the same literal
inventory as the [register proof](../../formal/BoomPipeLink.lean).
The upstream B and D buffers have different physical widths after
payload pruning. Slots 52, 56 and 72 hold 378, 292 and 288 bits on the
native side and 82, 288 and 270 on the reference side. The FIFO step
uses their control bits. A, C and E payload reads use outgoing buffers.

| Source check | Native HW | FIRRTL reference |
| --- | ---: | ---: |
| Reachable module definitions | 251 | 218 |
| Instances including the root | 518 | 492 |
| State paths matched to SSA | 55,516 | 35,043 |
| Extra state paths in the source | 4 | 0 |
| Synchronous clear blocks | 55,431 | 34,954 |
| Normal writes counted | 57,160 | 56,060 |
| Masked memory instances | 99 | 96 |
| Validity vectors | 329 | 326 |

The four additional native registers are `core.csr.reg_mstatus_vs`,
`ptw.aux_count`, `ptw.aux_pte_reserved_for_future` and `ptw.gpa_pgoff`.
[Elision.eliminated](../../formal/BoomElision.lean) checks their original
declarations and writer bytes and proves that all 26 bits are zero after
the first clear and remain zero for arbitrary subsequent inputs. This
local invariant alone cannot establish that no other state can sample
their arbitrary pre-reset values.

**Open source-to-graph obligations.** The structural reader runs as a
program. It treats ordinary assignment expressions as opaque. The kernel
checks selected byte strings and the equations of this generator-specific
grammar. File reads, span selection, hierarchy and name resolution,
association of state slots with those names and completeness of the
selected statements remain outside those proofs. In particular, the
original interface theorem uses graph successors for the remaining
registers, internal SRAM commands and shared controller. The next section
details which of these computations the composed step replaces.
The [mutation tests](../../tests/test_boom_source.py)
check failures for changed reset, PTW, mask and ROB statements and
a malformed clear. They do not show that every mutation is detected.

#### Register writers, private SRAM ports and shared responses

[Verified.qualified64](../../formal/BoomVerified.lean) extends
[Native.qualified64](../../formal/BoomNative.lean). It uses the two
source file sets and an independently decoded tile graph on each side.
For every pair of initial states, first input with reset asserted,
independent noise streams and finite continuation, both executions must
succeed with the same trace. Observations include 27 SoC pins and all 58
pins on each of 64 tiles. The proof preserves the earlier bank, SRAM,
wrapper and graph obligations. The additional source checks have
different scopes.

| Component | Derived from the original SV | Inputs still supplied by the model |
| --- | --- | --- |
| Five outer TileLink FIFOs | 15 pointer and fullness updates and five SRAM write packets | Current inputs, register values and masked memory images in the state ABI |
| Reorder buffer | Head, tail and all 96 validity assignments | Commit, enqueue, partial stall, rollback, branch and allocation logic |
| Cycle counter | Both clocked words, carry, inhibit, write and address selection | CSR read mux data |
| Deeper private captures | 3,254 native and 1,396 reference clear-or-copy updates | Old register words in the state ABI |
| Private SRAMs | 96 paired hookups, 339 ordered write sites, all read pipelines and local visible traces | Named parent nets for 91 memories. Five complete FIFO commands use tile pins and state |
| Registered memory reads | 67 addresses, 67 enables and 21 mode bits in each tile | Combinational drivers before clear |
| Eight-entry AXI master | 18 outputs and 24 packed register updates, 2,574 bits | Upstream request, tag, payload, response acceptance and external AXI inputs |
| Shared response merger | Eight continuous outputs and six packed register updates, 598 state bits | Requests, RAM replies and other input signals sampled from the shared graph |
| Shared manager | 812 clocked fields, including indexed writes, priority and reset | Combinational branch predicates and data words |
| Interrupts and timers | 388 fields, including write masks, address decode and claim/completion | Bus and interrupt signals |
| Platform | Both forms of the 1,024-bit `present` update | Shifted presence word, line data, request and memory signals |

**Private register captures.** [Writers](../../formal/BoomWriters.lean)
walks the emitted hierarchy, sorts declared state paths, resolves each
local source and destination and retains direct clocked copies between
equal-width registers. It renders both declarations and the entire
clear-or-copy statement, including the clock and both identifiers.
The kernel checks the proposed bytes, widths and destination driver,
including the source index before clear. A one-bit flag uses an inverted
reset gate. Wider words use a clear mux. Every capture reads the same
pre-edge state even when its source is also a destination on that edge.
The trace redirects both the next-state array and the individual cell
reader. The counts differ because the two exports retain different
registers. They do not count arbitrary enabled, arithmetic or muxed
assignments.

**Write operands from source.** For banks 5 through 95 the
[Lean elaborator](../../formal/BoomCommandTerms.lean) lifts the existing
SystemVerilog hookup expressions into [proof-carrying operators](../../formal/BoomCommand.lean).
The kernel checks that erasing these annotations reproduces the
ordered physical source inventory. Each instance has one mapping from
local net names to old-state or combinational positions. Repeated
occurrences of a name must resolve to the same position in that map.
Every operator above those leaves must match its concrete operands and
result. This includes concatenation order, aliases merged into a
replication, the 145-bit constant in the reference A queue and the
six-stage reduction XOR over the PTW's 44 live bits.

[Command.correct](../../formal/BoomCommandLane.lean) uses the same sampling
rule as `MemorySource.issue`. It checks the enable, optional mask bit,
shared write mode, address and physical data slice even for a disabled
lane. The [native](../../formal/BoomCommandHW.lean) and
[reference](../../formal/BoomCommandFIRRTL.lean) proofs identify all
334 ordered sites with the actual `ports5` through `ports95` lists
for every graph valuation. The trace installs those values in the raw
snapshot before clear, frame packing, the ten native width projections
and feedback. The kernel checks the graph in small groups to bound
conversion memory. The root checks the complete order and count.
An input name still needs a correct association with its wire. The proof
does not recursively derive the entire logic driving that name.

**FIFO state and SRAM commands.** [The source function](../../formal/BoomFIFO.lean)
uses neither next-state values nor graph wire results. It computes
valid and ready from queue occupancy, routes B and D by source ID,
arbitrates both A requesters and packs the A, C and E words at widths
191, 175 and 4. Even simultaneous grants at power-up use the original
bitwise OR. A write uses the old enqueue pointer. The holdoff cycle
resets pointers but leaves the physical write port enabled when a push
occurs. Only the direct clear invalidates the image.
[The writer grammar](../../formal/BoomFIFOText.lean) checks 11 sets of
clocked blocks in each export, the five outer write ports, buffer
connections and selected crossbar logic. The 755-bit result replaces
the first bank in every tile step. The reference proof also uses the
existing kernel-checked equality of the two bank expressions.

[The incoming paths](../../formal/BoomInboundText.lean) check the
B and D connections through the additional native bypass and the
direct reference connection. [The packet proof](../../formal/BoomInbound.lean)
builds the 190-bit B and 147-bit D payloads from the original input
fields. It derives the write address from the current enqueue pointer
and the enable from occupancy and input valid. It proves equality to
each command before replacing the top 674 bits of the 1,819-bit
supply word, preserving all other fields. Together the two banks
now supply all five outer SRAM commands without a graph wire input.

**ROB validity.** [The writer grammar](../../formal/BoomROBText.lean)
constructs the native and reference statements for each of the 32 rows
and three lanes. [ROB.priority](../../formal/BoomROB.lean) proves that
the commit-priority mux and the conjunction of kill masks implement the
same rule for arbitrary controls. Allocation or an old valid entry can
survive only in the absence of clearing, commit of this row, branch
cancellation and rollback. The six bank equalities check the control
bindings and packing against the two concrete next-state tables.
The source step installs these results in banks 4, 5 and 6.

**Counter and ROB pointers.** [The writer proof](../../formal/BoomMore.lean)
reconstructs the statements and evaluates the two counter words and
both ROB pointers. It covers carry between the 6- and 58-bit words,
CSR command masking, the address decoder, priority of clear and reset,
head retirement and tail movement on redirect, rewind and enqueue.
The theorem checks these changes at arbitrary power-up values. Its
inputs still include the CSR read result, commit and enqueue masks
and a partial-row stall. The composed machine uses these results in
banks 1 through 3. With the earlier reset writer in bank 7, all eight
immediate banks have source equations. This count excludes the 180
deeper feedback banks.

**Private memory boundary.** [The memory expression tables](../../formal/BoomMemorySource.lean)
describe each physical parent hookup with sized operands, selects,
concatenation, replication, reductions and multiplexers. The reader
walks from BoomTile and retains complete instance blocks and declaration
width tokens. The kernel compares the rendered expressions with the
captured text. [The command proof](../../formal/BoomMemorySourceProof.lean)
checks the two 96-entry tables in attachment order against the physical
leaf declarations, including lane slices, masks, read/write mode and
clock. It covers 339 ordered write sites on each side. For any parent
net valuation and prior physical contents, applying the writes in
order to the packed visible image agrees with projecting the physical
SRAM transition. The proof uses full physical widths before narrowing.
It excludes three additional native debug arrays. This is a separate
command theorem for the parent-net boundary.

**Read timing.** [The leaf reader](../../formal/BoomReadSV.lean)
captures all 41 native and 40 reference memory module bodies from the
two tile files. Lean matches them to the physical bytes already used
in the write proofs. It reconstructs the formerly opaque read pipeline
bytes and verifies the output address and enable expressions. An
immediate read samples the current nets. A synchronous read uses the
previous address and enable. A combined port suppresses the read when
its *previous* mode selected a write.

[ReadSV.simulate](../../formal/BoomReadTrace.lean) proves by induction
that every finite sequence of parent-net valuations gives the same
responses, final sampled controls and visible memory image on the
validity-masked physical array and the zero-cleared logical array.
The initial logical image is the projection of the arbitrary physical
one. Reads precede same-edge stores. Disabled reads use the two-state
zero interpretation of the generated unknown value.

[PipeLink.checked](../../formal/BoomPipeLink.lean) verifies the table of
all 67 registered instances against the attachment order and physical
styles. For each export it resolves the actual D pins and checks the
address muxes and inverted-clear gates. It derives all 155 new values
from their operands before the clear gates. The composed step replaces
the whole set at once for both array and individual register readers.
The read proofs stop at the sampled operands. The write operand check
above does not extend the binding of unrelated read-side parent nets.

**Shared responses.** The [response model](../../formal/BoomFabricSource.lean)
checks the complete bytes of both `NativeResponses.sv` files. It
distinguishes ascending sector storage from descending read flags,
samples the previous state and models priority between local and RAM
responses. [Pointwise graph lemmas](../../formal/BoomFabricSourceGraph.lean)
and [the controller proof](../../formal/BoomFabricSourceLink.lean) show
that each of the eight results and six register inputs agrees with the
corresponding shared wire. The controller installs the source-computed
updates in slots 1225 through 1230. The AXI master below extends this controller.

**Shared memory path.** [The master](../../formal/BoomBus.lean) matches
both complete `NativeMemory.sv` files for this depth-eight configuration.
Its equations model independent address and data ring pointers, sector
splitting, masks, response IDs, both read beats, stalled completions
and faults. Dynamic writes are applied in procedural order even when
several events name the same slot. [Pin](../../formal/BoomBusPorts.lean)
and [gate](../../formal/BoomBusGates.lean) proofs use the same old-state
valuation. [The link](../../formal/BoomBusLink.lean) checks 18 outputs,
installs the 12 external AXI pins and writes slots 1200 through 1223
in addition to the earlier six response slots. The six internal outputs
are proved equal at their wires. Their consumers are still graph-based.
Both exports use the same native shared components. This comparison
does not supply an independent implementation of the manager.

**Shared state coverage.** The [manager grammar](../../formal/BoomManager.lean)
renders the complete fabric file with typed assignment rules. The
[replicated tables](../../formal/BoomManagerTables.lean) and
[manager link](../../formal/BoomManagerLink.lean) check each rule against
its driver. The manager preserves prior state on a hold and honors the
last nonblocking assignment on a conflict. The directory and result
array have opposite index directions. `BoomManager.covered` proves the
ordered destination list equals exactly slots 388 through 1199.

[Device banks](../../formal/BoomDevicesBanks.lean) check the mapping of
128 interrupt contexts and 64 harts to pairs of fields. The four
[global updates](../../formal/BoomDevicesControl.lean) cover service,
priority, time and pending state. [The platform proof](../../formal/BoomDevicesLink.lean)
compares the two different emitted `present` expressions, including
coincident invalidation and refill. The two byte checks require the
same fixed-length ROM initializer. They establish no property of the
program contained in that ROM.

| Shared state indices | Source writer | Fields |
| --- | --- | ---: |
| 0–387 | Interrupt controllers and timers | 388 |
| 388–1199 | TileLink manager | 812 |
| 1200–1223 | AXI master | 24 |
| 1224 | Platform line presence | 1 |
| 1225–1230 | Response merger | 6 |

[SharedWrites.complete](../../formal/BoomSharedWrites.lean) gives an
independent coverage check using the four actual installation functions.
Start with any two candidate destination arrays of length 1,231.
For identical sampled words, register results and platform selection,
the two arrays agree after installation. This rules out a hole even
if the original graph supplied a correct value in the skipped slot.
The inputs still include old state, so this property holds for clock
enables and intentional holds as well as for unconditional writes.

The [negative tests](../../tests/test_boom_source.py) alter the
source-ID extension, final ROB allocation, indexed read, sink selection,
ROB head, AXI response hold, registered read mode and a read register
position. They also corrupt a parent net position, a private capture,
a manager assignment, an interrupt lane, the native platform reset and
the reference refill mask.
Redirecting one AXI write to the following slot leaves the write count
unchanged and fails the coverage proof.
[Memory mutations](../../formal/BoomMemoryMutations.lean) change a
masked way, data mask, combined mode and address. The source replay
runs independent chains under the `FC_LEAN_JOBS` limit and rejects
stale inputs before compiling.

**Remaining boundary.** The 1,201 additional updates fill all remaining
shared state slots. A slot is one packed field. Coverage of clocked
destinations does not imply transitive coverage of their drivers.
For example, the manager still samples its combinational next words
and control predicates, and the platform samples the shifted presence
word and read data. Full original SystemVerilog equivalence requires
checked span selection, hierarchy and name resolution, other private
writers and the remaining logic behind these inputs. The correspondence
of that logic with the normalized graph still depends on Slang and CIRCT.

#### Transitive axiom audit

With `FC_BOOM_AXIOMS=1`, the bank compiler
[records dependency edges](../chipyard/boom_axiom_graph.py) before
discarding each large private proof section. The [Lean reader](../../formal/BoomAxioms.lean)
examines types and values including opaque bodies, follows local edges
across modules and uses Lean's `CollectAxioms` on private SDK declarations.
The [audit driver](../../tests/boom_axioms.py) checks SHA-256 bindings to
the sources, replay and SSA exports, public objects and captured dependencies.
The Make target uses `--baseline benchmarks/boom64-soc-axioms.json`.
A new native dependency of an existing root fails even when a different
root lost a dependency. Removing an audited root also fails.
It rejects missing and duplicate declarations, stale bindings, all
`native_decide` axioms and any unrecognized native certificate. It also
requires the rewrite, private output, successor, slicing, SRAM, controller,
translation and wiring roots to be free of native dependencies. The audit checks
all 180 read-bank equalities individually, including any bank that the
composition stops using. The Make target requires zero native checks
on the full set of roots. To repeat the strict audit against the
existing objects and write a separate report, run

```sh
python3 tests/boom_axioms.py --soc build/native-hw/soc --require-kernel
```

The [audit report](../../benchmarks/boom64-soc-axioms.json) lists the
dependency sets for each root. The standard axioms are `propext`,
`Classical.choice` and `Quot.sound`.

| Theorem | Local modules | Native BV certificate checks | Other native decisions |
| --- | ---: | ---: | ---: |
| `BoomOutputs.observe_equal` | 1 | 0 | 0 |
| `BoomOutputs.after_one_edge` | 2 | 0 | 0 |
| `BoomFabric.checked` | 13 | 0 | 0 |
| `CIRCTSSA.compile` | 2 | 0 | 0 |
| `BoomFabric.links` | 15 | 0 | 0 |
| `BoomSoC.Wiring.checked` | 17 | 0 | 0 |
| `PrivateHW.certified` | 25 | 0 | 0 |
| `PrivateFIRRTL.certified` | 25 | 0 | 0 |
| `PrivatePair.agree` | 11 | 0 | 0 |
| `PrivateBridge.trace64` | 406 | 0 | 0 |
| `PrivateBridge.lowered64` | 441 | 0 | 0 |
| `PrivateHW.nextState`, `PrivateFIRRTL.nextState` | 18 each | 0 | 0 |
| `PrivateHW.nextTrace`, `PrivateFIRRTL.nextTrace` | 38 each | 0 | 0 |
| `CIRCTSSA.Feedback.hw64`, `firrtl64` | 37 each | 0 | 0 |
| `CIRCTSSA.Memory.physicalPacket` | 9 | 0 | 0 |
| `PrivateHW.physicalQueue2`, `PrivateFIRRTL.physicalQueue2` | 222 each | 0 | 0 |
| `PrivateHW.attached`, `PrivateFIRRTL.attached` | 30 each | 0 | 0 |
| `CIRCTSSA.Immediate.independent64` | 439 | 0 | 0 |
| `BoomFullTrace.independentSRAM` | 382 | 0 | 0 |
| `BoomFullTrace.qualifiedSRAM` | 382 | 0 | 0 |
| `BoomSoC.independent64` | 396 | 0 | 0 |
| `BoomSoC.qualified64` | 398 | 0 | 0 |
| `BoomSoC.sourceIndependent64` | 398 | 0 | 0 |
| `CIRCTSSA.Deep.independent64` | 822 | 0 | 0 |
| `CIRCTSSA.Deep.source64` | 823 | 0 | 0 |
| `PrivateHW.allImages` | 91 | 0 | 0 |
| `PrivateFIRRTL.allImages` | 88 | 0 | 0 |
| `CIRCTSSA.Deep.qualified64` | 905 | 0 | 0 |
| `CIRCTSSA.Wire.roundtrip`, `exactBytes`, `injective` | 2 each | 0 | 0 |
| `CIRCTSSA.SV.allWires`, `correct` | 3 each | 0 | 0 |
| `CIRCTSSA.SV.hw64`, `ref64` | 42 each | 0 | 0 |
| `CIRCTSSA.SV.trace64` | 830 | 0 | 0 |
| `CIRCTSSA.SV.qualified64` | 912 | 0 | 0 |
| `CIRCTSSA.Shell.Elision.eliminated` | 2 | 0 | 0 |
| `CIRCTSSA.Shell.Status.outputsHW`, `outputsRef` | 11 each | 0 | 0 |
| `CIRCTSSA.Shell.Original.trace64` | 838 | 0 | 0 |
| `CIRCTSSA.Shell.Original.qualified64` | 921 | 0 | 0 |
| `CIRCTSSA.Shell.FIFO.native` | 24 | 0 | 0 |
| `CIRCTSSA.Shell.FIFO.reference` | 25 | 0 | 0 |
| `CIRCTSSA.MemorySource.checked` | 7 | 0 | 0 |
| `BoomFabricSource.checked` | 28 | 0 | 0 |
| `CIRCTSSA.Shell.SourceStep.trace64` | 847 | 0 | 0 |
| `CIRCTSSA.Shell.SourceStep.qualified64` | 931 | 0 | 0 |
| `CIRCTSSA.Shell.Inbound.HW.installed` | 19 | 0 | 0 |
| `CIRCTSSA.Shell.Inbound.FIRRTL.installed` | 19 | 0 | 0 |
| `CIRCTSSA.MemorySource.ReadSV.checked` | 5 | 0 | 0 |
| `CIRCTSSA.PipeLink.checked` | 72 | 0 | 0 |
| `BoomBus.checked` | 32 | 0 | 0 |
| `CIRCTSSA.Shell.Native.trace64` | 898 | 0 | 0 |
| `CIRCTSSA.Shell.Native.qualified64` | 942 | 0 | 0 |
| `CIRCTSSA.Writers.checked` | 70 | 0 | 0 |
| `CIRCTSSA.Shell.Verified.nativeCommands` | 49 | 0 | 0 |
| `CIRCTSSA.Shell.Verified.referenceCommands` | 49 | 0 | 0 |
| `BoomDevices.checked` | 37 | 0 | 0 |
| `BoomManager.checked` | 33 | 0 | 0 |
| `CIRCTSSA.SharedWrites.complete` | 21 | 0 | 0 |
| `CIRCTSSA.Shell.Verified.trace64` | 913 | 0 | 0 |
| `CIRCTSSA.Shell.Verified.qualified64` | 957 | 0 | 0 |

The strict audit covered 3,175 roots in 967 objects. It traversed 82,793
local and 6,090 SDK declarations for `CIRCTSSA.Shell.Verified.qualified64`.
It checks every graph-to-bank equality, every binding into the feedback
tree, the direct physical image proofs and all ten projection lemmas
as separate roots.
Against `d4eab1f`, all 36 previously reachable
native certificate axioms disappeared. The three standard Lean axioms
remain. Each tile import, the composition and the direct source-graph
theorem pass independently. Count shared declarations once for all
64 harts.

| Proof group | Previous native checks | Remaining |
| --- | ---: | ---: |
| Frontier | 8 | 0 |
| Deep reads | 11 | 0 |
| Core | 12 | 0 |
| Fetch | 4 | 0 |
| Predictor | 1 | 0 |
| Total | 36 | 0 |

This qualification reused the previously checked logical private
exports, controller, graph and bank objects. It added sixteen Lean modules
and recompiled all 46 source modules. It re-elaborated the paired RTL
and shared graphs, compared all 583 regenerated SoC sources with the
checked files and ran the separate
consumer and full dependency audit. The Make target rebuilds all banks.
A clean qualification time has not been measured.

Large proofs can consume substantial memory outside the cold benchmark.
The scheduler runs at most two of the largest banks concurrently by
default, within the overall `FC_LEAN_JOBS` limit. Set
`FC_BOOM_GATE_JOBS=1` to serialize them on smaller machines.
In development an early joint proof of the load queue reached a macOS
process footprint of about 20 GiB. Reusing bit proofs for that bank
reduced its elapsed time from 420 to 21 seconds in separate trials.
Those trials had different concurrent load. They measure one proof
and are excluded from the product benchmark.

**Remaining trust.** The audit covers the named trace theorems and
their dependencies. The timed product checks and standalone simulation
tests are separate.

The result concerns the two-state rising-edge translation of this
reset-enabled pair. For the graph-supplied computations it trusts Slang
and CIRCT elaboration, RTL capture,
hierarchy expansion, clock and state identification, packing of
aggregates, normalization of aliases and variadic operations, and
the association of these normalized operations with the original RTL.
The binary codec proof closes the transport step for the graph values
in Lean. The original SSA printer, the mapping into proof tables and
the independent reader are still outside that theorem. Their comparison
detects differences at the normalized graph boundary. An error shared by
both imports can survive it. The kernel checks both private observations
and all successors in the closed feedback set against their normalized graphs.
Cross-export equivalence compares the banked visible traces after a
common first reset. The two exports have different raw state layouts.
The per-export simulation results cover those complete arrays separately.
Unused state, discarded padding and invalid physical SRAM data need
not agree between exports. The wrapper proof checks the specific serializer
and port equations for this configuration. A general SystemVerilog
semantics and a proof of CIRCT's optimization passes remain outside
the theorem. External memory behavior is an input. ISA refinement,
coherence, RVWMO and liveness require additional arguments.

#### Default product counterexamples

**On the default product, no positive reset duration guarantees equality of all 58 raw pins.**
The two implementations allow the same set of possible finite traces.
Pairing any two independent initial states is a stronger requirement.
Both exports retain power-up information, including state that software
can observe. The tests leave the reset logic of both exports unchanged.

[The reset lemmas](../../formal/BoomPower.lean.in) live inside
`BoomFullTrace.Power`. The [generator](../chipyard/boom_power.py)
uses the existing bank functions. Lean checks their applications
against the full transition by definitional equality. The proofs
quantify all unrelated inputs and all state outside the relevant fields.
The release sample follows the last asserted synchronous edge and
precedes the next edge. The theorem permits arbitrary inputs at that
sample. It never requires equality of outputs before the first edge.

| Theorem | Consequence |
| --- | --- |
| `resetImage` | The first reset edge determines the release sample. Further reset edges preserve the selected payloads. |
| `releaseIff` | Raw release samples agree exactly when the 370 selected payload bits agree after the first reset edge. |
| `qualifiedAfterReset` | Replacing only invalid TileLink payloads by zero makes the entire release samples equal for unrelated states and independent positive reset durations. |
| `anyPayload` | All 370 bits can be chosen freely in an initial state. The 16 affected fields comprise 191 A bits, 175 C bits and 4 E bits. The other 42 outputs are fixed at release. |
| `independentCounterexample`, `noResetLength` | For any common positive reset duration, two initial states give unequal output traces even if the samples taken during reset are discarded. |
| `samePossibleTraces` | For any common prefix and continuation, each possible suffix of observations on one backend is possible on the other. The initial state on each side is existentially quantified. |
| `activeTrace` | If controls, occupied rows and the rest of the state correspond, all subsequent samples agree after qualifying invalid payloads. |
| `fifoPower` | With corresponding controls and other state, all six outgoing FIFO rows can start independently. All qualified outputs agree for any finite continuation after one reset edge. |

The outer FIFOs clear their pointers and fullness flags. Reset does
not clear the RAMs. For example the high nibble of the E queue word
can be 1 on one side and 0 on the other with both valid pins low. The
proof accounts for writes on the first edge. Once the inner queues
are empty, holding reset longer cannot overwrite that payload.

The positive FIFO result allows **740 independent power-up bits** in each
machine. All three output queues have depth two. A full queue must agree
on both rows, a one-entry queue on its head, and an empty queue on neither.
`readActive` checks the 58-pin observation under this relation.
`pushActive` proves that the actual queue update preserves it. The
`rest` lemma unfolds the remaining tile wiring to show that these RAM
contents cannot affect any other next state. Induction then applies to
any sequence of common inputs, including backpressure, further resets
and simultaneous enqueue and dequeue. Qualification retains **every**
payload bit while valid is high, even when ready is low. Only the first
pre-reset sample is dropped by `fifoPower`. This relaxation leaves
software-visible state such as `mscratch` paired.

#### An accepted store after reset

Valid traffic can diverge later. The test program reads `mscratch`
before writing it, loads the address `0x02000000` and stores a word
there. Both designs retain the initial CSR in this execution. No
additional architectural initialization guarantee is assumed.

The historical `make verify-boom-power` test in commit `080d3d5`
checked this witness in Lean and Icarus. With 25 asserted edges and
all other initial state zero, the accepted store on cycle 94 carried
0 or 73 according to the initial CSR. Both implementations agreed
for a common initial value. The current target exercises the deterministic
variant described above. The original raw-pin counterexamples remain
in `make verify-native-hw`.

[The RAM and hierarchy regression](../../tests/native_boom_ram.py) requires
byte equality between native files in the full tile and those under
comparison for the selected subtrees. It checks three TileLink buffer
hierarchies, two single-row prediction queues, all five channel queues at four-bit source width, the probe
and writeback units, a pipelined multiplier, a register file and the
duplicated data array. It also compares the actual 17-row store data
RAMs and rejects a corrupted RAM write. Reference subtrees are independently
lowered with their full external interface. These checks do not compose
into a theorem about the full tile's behavior.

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

### Explicit-width builder and NativePlatform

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
* The platform's `VecInit` uses `hw.array_create` and `hw.array_get`
  with element zero at the low end. Constant concatenations fold during
  construction. The platform guards the index against the original ROM
  length, so padding to a power of two cannot expose extra boot data.
* The platform lowers a power-of-two UInt `Mem` to Seq dialect
  `seq.firmem` with asynchronous reads and one unmasked synchronous
  writer. Each enclosing `when` arm contributes to the write enable.
  This path rejects a competing writer, a different clock or an incomplete
  write port. No FIRRTL operation is constructed.

The explicit-width builder still rejects unresolved widths, zero-width
data, signed types, other memory forms, asynchronous resets, black boxes, invalidation,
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
clock names, data port names, directions or widths. Every reference
register must exist at the same hierarchical path and width on the
native side. Declaration reordering is allowed. No internal cut points
or user-chosen output projections are allowed.

The generated `HWEquiv.lean` (or `HWEquiv_<role>.lean`) includes the
signature, both SV digests and both independently translated functions.

1. With identical state signatures, `HWEquiv.transition` proves equality
   of all output and next-state bits for every assignment to input pins
   and current registers. `HWEquiv.step` groups the results into an output
   and next state.
2. When release optimization removes registers, the comparison checks a
   simulation. `project` retains the reference fields of the native state.
   `transition` proves that a native step followed by projection equals a
   reference step from the projected input state. All extra native bits
   are arbitrary, including before reset. A dependency on any of them
   that changes an output or a surviving register fails the proof.
3. In both cases `HWEquiv.trace` applies an induction on an arbitrary
   finite input list. It proves equal output histories and equality of
   all reference state at the end. There is no finite test-depth bound.

[The platform test](../../tests/native_hw.py) reuses one compiled generator
with 64-hart and two-hart device trees. The 64-hart proof includes the
complete 1,024 × 146-bit cache array, 1,024 present bits and the packed
boot ROM. The translator encodes large constant arrays as hexadecimal
strings decoded by a Lean fold. This preserves every ROM bit and avoids
parsing a separate Lean expression for every word.

In a complete `--transition --signature` comparison, an asynchronous-read
RAM with one unmasked synchronous writer can have a non-power-of-two
depth. The two-state model assigns zero to unmapped reads and ignores
unmapped writes. Each address is checked against the depth. The offset
calculation reserves the address width plus the rounded-up binary
logarithm of the row width, so even unused addresses cannot wrap around.
Only physical rows enter the state. This rule does not extend to ordinary
packed array projections or make any claim about four-state simulation.

[The store data queue test](../../tests/native_sdq.py) compares the
unmodified `sdq_17x64.sv` files from two split tile exports. It ties both
clocks to one edge and holds the asynchronous read enable high. The
proof covers all 1,088 bits, including all possible five-bit addresses
on both ports. This checks the RAM, excluding its surrounding controller.

```sh
python3 tests/native_sdq.py <native-tile-dir> <release-tile-dir> <proof-dir>
```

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
leaves. The explicit-width builder rejects annotated streams. The BOOM
graph path accepts the annotation classes described above.

* BOOM covers `AMOALU`, `Arbiter4_WritebackReq`, `Arbiter3_UInt5` and
  `ForwardingAgeLogic`. The graph path additionally covers `RocketALU`,
  `RVCExpander`, `BranchDecode`, `CompareRecFN`,
  `MaxPeriodFibonacciLFSR` and `BoomRAS`.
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

The [64-hart benchmark](../chipyard/GENERATORS.md#native-hw-synthesis)
uses the whole native tile. Run `make verify-native-hw` to retain the
paired Lean sources in `build/native-hw`. Run `python3 tests/chipyard_coherence.py --hw-boom`
to exercise two full BOOM tiles under Icarus in the dirty-probe and
competing-acquisition handoff tests. This simulation profile uses Seq
register initialization support and a deterministic zero initialization
for the testbench. It shares the graph and connection rules with synthesis.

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

## Checking full-tile state layouts

The native and release exports can disagree on register counts and RAM
widths because each compiler eliminates different dead fields. Use the
two split SV directories from the **same** BOOM event stream to check
the proposed state relation.

```sh
python3 tests/test_state_layout.py
python3 tests/native_boom_layout.py --native "$native" --reference "$release" \
  --proofs build/native-boom-layout
```

The translator imports both complete hierarchies with `SYNTHESIS`
defined. In `--transition --signature` mode it verifies the initial
Moore and final HW graphs. It follows each forwarded clock through
instance ports and rejects a clock used as data. Unused clock pins on
combinational modules are permitted only if the connection chain ends
in unused arguments.

A split masked RAM can import as one LLHD signal with several independent
drivers. The [translator](circt-lean.cpp) checks that they share a clock
and write address, preserve every other slice of the same pre-edge
word, and partition that word without a gap or overlap. It merges the
enabled slices into one replacement word. Every physical bit and every
read remains in the transition. The separate `--watch-row` mode is
excluded from this comparison. Several writes in one procedural block
follow the order of the imported array updates, including when their
addresses coincide. Ordered register arrays of non-power-of-two depth
use the same widened offsets and bounds checks as the single-port RAMs.

The additional `--state-layout` option records [field evidence](state_layout.h)
from the imported graph. For a narrowed memory it follows a child read
port to the corresponding parent output, including the exact offset and
width of each extraction. The [layout checker](../chipyard/state_layout.py)
matches these named paths. It rejects missing fields, conflicting aliases,
overlaps, incomplete reference coverage and changes to depth. A missing
reference-side binder can be omitted from the relation only when its value
is unused in every reference output and every next state. That dependence
check is part of the trusted translator.

`StateLayout.lean` proves the packed projection agrees with the individual
field reads on every row. It also proves each reference word has a native
preimage. These are representation lemmas. Whole-tile trace equivalence
additionally needs a proof that each transition preserves an appropriate
relation. The bounded output theorem and the layout checker alone
cannot discharge that obligation.
