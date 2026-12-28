# Native configuration, Diplomacy and Chisel

This frontend evaluates a subset of the pinned BOOM v4 and Rocket Scala sources. It offers configuration inspection, standalone module compilation and full tile generation. Each works without a JDK or Scala installation. Run the commands from the repository root.

```sh
make bootstrap
make -j3 hybrid-tools
mkdir -p build
fc=target/release/fc
"$fc" config --expression 'new WithNLargeBooms(2) ++ new WithNBigCores(3)'
"$fc" config > build/design.json
"$fc" config --design examples/RocketBoundary.scala > build/rocket.json
"$fc" cold --frontend hybrid --out build/hybrid64
"$fc" cold --frontend hybrid --design examples/RocketBoundary.scala --out build/rocket64
```

The [source provisioner](../prepare.py) fetches the BOOM, Rocket and HardFloat archives for this frontend, checks their SHA-256 against [sources.lock](../sources.lock) and extracts them into `.tools/upstream`. Supply your own trees as `--upstream DIR`, with `boom/src`, `rocket-chip/src` and `hardfloat/hardfloat/src` underneath. Keep changes outside `.tools`, which the provisioner may replace.

## Evaluate configuration and connections

`fc config --expression` evaluates the specified mixins and prints the resolved tile constructors as JSON. The example yields tile IDs `[3,4,0,1,2]`. The BOOM mixin prepends its attachments and offsets their IDs by the number of tiles already configured on its right.

[The evaluator](config.cpp) interprets constructor defaults and named arguments, options, case classes and copies, integer expressions, sequences, range maps, tabulation, selected lambdas, pattern matches, and CDE lookups through `site`, `here` and `up`. It reads declarations from the pinned sources and has native implementations for selected library types and terminal defaults. The tests cover eight BOOM sizes, four Rocket sizes, RV32 and a mixed configuration. An expression can describe more configurations than the hardware compiler supports.

`fc config` reads the [benchmark entry point](../src/main/scala/Elaborate.scala) or a file specified with `--design FILE.scala`. It evaluates the configuration, then negotiates the first homogeneous tile's connections. The JSON contains `config` and `boundary`. The [Rocket example](../../examples/RocketBoundary.scala) selects `WithNBigCores`, collects `RocketTileAttachParams` and supplies `PriorityMuxHartIdFromSeq(Seq(first.tileParams))` when instantiating the tile. The [differential test](../../tests/config_oracle.py) compiles the same boundary with Scala for comparison.

[The graph solver](diplomacy.cpp) handles clients, managers, adapters, width changes, crossbars, fixed bindings and star bindings. It propagates parameters in both directions, checks cardinalities and cycles, and computes widths, transaction-ID offsets, latency and coherence support. The [Scala graph evaluator](diplomacy.h) resolves node values by name, including aliases and lazy values. It evaluates user-defined functions, captures and collections such as `Seq.fill` and `foldRight` before solving the graph. The [tests](../../tests/diplomacy.cpp) build new adapter chains, rename nodes, change port cardinalities and exercise failing bindings. The integration with each tile supplies its interrupt bindings, bundle bridges and TileLink endpoints. The benchmark BOOM port has 128 data bits, four source bits and a source ID limit of nine. The Big Rocket port has two source bits and a limit of three.

For both designs the interpreter follows the Scala dependencies of the cache client nodes. It evaluates expressions that construct TileLink client parameters, ID ranges and transfer sizes, including sequence transformations and optional fields. The resulting client ports feed the negotiated graph. The interrupt crossbar implementation runs its Scala body with ordered node inputs and outputs from the parent. The parent still supplies the supported node types, edge bindings and auto ports.

For example, the graph test creates clients with one and five source IDs, a manager with a 16-byte bus, and an eight-byte width widget per client. The following Scala statements exercise the higher-order bindings in that test.

```scala
val fabric = LazyModule(new TLXbar)
val make = (bytes: Int) => LazyModule(new Path(bytes)).node
val ports = Seq(cpu.i, dataPort).map(p => connect(p, make))
ports.foreach { p => fabric.node :=* p }
```

Here `connect` calls the factory once per client. The clients negotiate 64-bit data on their side of the widgets. The crossbar assigns disjoint ID offsets of 8 and 0 before the manager receives a 128-bit data bus. The [complete test](../../tests/diplomacy.cpp) supplies the graph endpoints and checks the resulting edges. This API solves the graph. Each full design also needs hardware constructors for its node types.

## Compile a multi-file Chisel generator

```sh
target/release/fc module --class RotatingXor --param n=3 --param width=12 \
    examples/RotatingXor.scala examples/Lane.scala
```

[RotatingXor](../../examples/RotatingXor.scala) tabulates three [Lane](../../examples/Lane.scala) instances with a named constructor argument and passes a two-argument closure to a reduction. Each lane inherits a rotate function from a trait. Change `n` and `width` to regenerate the hierarchy. `build/modules/RotatingXor.sv` contains the top and all referenced modules.

The [interpreter](interpreter.cpp) indexes declarations across the supplied files and elaborates reachable methods and constructors. It separates host values, including collections, options, closures, implicit arguments, case classes and copies, from Chisel Data. It supports selected inherited parameters, lazy values, higher-order operations, pattern matches, IO, registers, memories, muxes, conditional wiring and `dontTouch` on named hardware. Constructor and inherited integer parameters can use dotted paths. The CLI selects this evaluator for new top names. Pass `--interpret` to force it for a name also recognized by the specialized compiler. The [interpreter tests](../../tests/interpreter.cpp) cover custom classes, source changes, optional hardware and unchanged upstream examples.

[BufferedFanIn](../../examples/BufferedFanIn.scala) creates a queue per lane and connects them to a shared arbiter. The generator uses a Scala loop and a named Queue argument. A depth of three exercises Counter's explicit pointer wraparound. Supply the Chisel source files alongside the example.

```sh
make hybrid-tools
util=.tools/upstream/chisel/src/chisel3/util
target/release/fc module --class BufferedFanIn --param n=3 --param width=17 --param depth=3 \
    examples/BufferedFanIn.scala "$util/Arbiter.scala" "$util/Decoupled.scala" "$util/Counter.scala"
```

## Compile once and elaborate multiple specifications

The [generator workflow](../chipyard/GENERATORS.md) covers the public
`fc compile-generator`, `fc inspect-generator` and `fc elaborate` commands.
For example, compile the queue and arbiter example once with its dependencies.
The following two specifications bind different lane counts, data widths and
queue depths. Run these commands after `make hybrid-tools`.

```sh
fc=target/release/fc
util=.tools/upstream/chisel/src/chisel3/util
"$fc" compile-generator --top BufferedFanIn --output build/fanin.fcgen \
    --sources examples/BufferedFanIn.scala "$util/Arbiter.scala" \
    "$util/Counter.scala" "$util/Decoupled.scala"
"$fc" inspect-generator build/fanin.fcgen
cat > build/three.json <<'EOF'
{"module":{"name":"three","parameters":{"n":3,"width":17,"depth":3},
           "portWidths":{"io_in_2_bits":17,"io_out_bits":17}}}
EOF
cat > build/five.json <<'EOF'
{"module":{"name":"five","parameters":{"n":5,"width":9,"depth":4},
           "portWidths":{"io_in_4_bits":9,"io_out_bits":9}}}
EOF
"$fc" elaborate build/fanin.fcgen --spec build/three.json
"$fc" elaborate build/fanin.fcgen --spec build/five.json
```

Inspection reports the explicit constructor parameter names and types.
Defaults appear as unevaluated expressions because they can depend on the
other arguments. Inherited settings read during elaboration are outside
that signature. Both product runs use the same archive.
Inspect `BufferedFanIn.sv`, `filelist.f`
and `ports.json` in `build/products/three/` and `build/products/five/`.
Each product includes all referenced child definitions. The interface proof
checks positive widths and the named constraints against the flattened ports
extracted from the exported SystemVerilog. The extraction is trusted. A width
proof does not establish queue behavior, arbitration fairness or timing.

### What the standalone module compiler stores

The [module IR codec](module_ir.inc) uses the version tag `FCMODI01`. This is
the payload of `module.ir` inside a standalone `.fcgen` archive. The system
archive also uses this representation for `NativePlatform` and `NativeAXI`.
Its upstream Rocket and BOOM library has a [separate format](../native/library_ir.h).

1. **Compile.** The native frontend lexes the supplied Scala files, groups
   expressions and indexes classes, traits, objects and package objects by
   simple name. It compiles each declaration into constructor argument
   descriptors, parent expressions, local declarations, method and lazy
   value bindings, and ordered initializer statements. Each argument records
   its type and default expression, if present. Source basenames and line
   numbers survive for diagnostics. The module image contains no absolute
   source references, instantiated hardware, event streams, FIRRTL or RTL.
2. **Bind.** A fresh native process reads that data directly. The
   [interpreter](interpreter.cpp) binds constructor arguments, computes
   omitted defaults and captures each method's lexical environment. It
   executes the selected branches, loops, closures, child constructors and
   Chisel operations. Integer parameters can also supply inherited values,
   including dotted paths such as `tileParams.btb.get.nEntries`. A key must
   bind a constructor argument or be read by the elaboration. Omit inactive
   inherited settings. Misspelled and unused keys fail the product build.
3. **Emit.** Each invocation specializes children and emits a fresh binary
   event stream. Direct MLIR construction, CIRCT lowering, RTL import and
   Lean checks run for each product. Programs with changed generator logic
   require recompilation of the archive. Parameter changes only require
   another elaboration.

The compiled image targets the native Scala and Chisel subset. The evaluator
interprets expressions at binding time. An unsupported operation can surface
when a specification first takes a branch. Include all required files, avoid
duplicate simple names across packages and use a class as the top. The
standalone public specification accepts signed 32-bit integer bindings,
including 0 and 1 for Boolean parameters. The platform additionally binds a
`Seq[Long]` of unsigned boot words internally. Arbitrary Scala macros,
compiler plugins and external JVM libraries remain outside this subset.
Treat generator images like trusted build inputs. Version and length checks
detect malformed records, and the archive checksums detect accidental changes.

The [native interpreter tests](../../tests/interpreter.cpp) compile multi-file
input in both orders, delete the sources and reuse one image under changing
specifications. They compare ports and statements with fresh elaboration,
including a nested case class, a curried closure and inherited parameters.

## Compile unchanged individual modules

```sh
rocket=.tools/upstream/rocket-chip/src/main/scala/rocket
boom=.tools/upstream/boom/src/main/scala/v4
target/release/fc module --class AMOALU --param operandBits=64 \
    "$rocket/AMOALU.scala" "$rocket/Consts.scala"
target/release/fc module --class RocketALU --param xLen=64 \
    --param useZbb=1 --param useZbs=1 --param usingConditionalZero=0 \
    "$rocket/ALU.scala" "$rocket/Consts.scala"
target/release/fc module --class BoomRAS --param nRasEntries=32 \
    --param vaddrBitsExtended=40 "$boom/ifu/bpd/ras.scala"
target/release/fc module --class ForwardingAgeLogic --param n=24 "$boom/lsu/lsu.scala"
```

The compiler selects the named class, accepts integer constructor or inherited values, elaborates the supported Chisel statements, builds MLIR directly and writes `build/modules/CLASS.sv`. It does not read the port. These standalone builds have no cluster-level Lean obligations. Unsupported class bodies such as `BoomCore` fail. The [Scala subset](../native/scala.cpp) covers IO, register and wire construction, vectors, conditionals, integer loops, selected sequence operations and recursive hardware functions used by these examples. For `RocketALU`, the Scala class is `ALU`. The compiler evaluates its inherited IO, operator definitions, tuple bindings, feature conditionals, lookup tables, reductions and bit operations. Specify RV32 or RV64 via `xLen`, and use 0 or 1 for each feature flag.

## Build 64 Big Rocket tiles

`make check-rocket` uses the [Rocket boundary](../../examples/RocketBoundary.scala), runs the native CDE and Diplomacy evaluators, compiles RocketTile and elaborates 64 instances with independent TileLink interfaces. The native build reads unchanged Rocket Chip, HardFloat and Chisel utility sources and the boundary file. It builds its annotations from the Rocket hierarchy and resource. The [entry point](api.cpp) runs the source interpreter for Rocket, Frontend, IBuf, BTB and ShiftQueue, plus the DCache data array and selected floating-point and TileLink generators. The cache controller, floating-point datapaths and crossbar still use native adapters. The [FPU](rocket_fpu.inc) evaluates pipe predicates, latencies, scoreboard state and writeback from the upstream expressions. Rocket and BOOM share the page-table walker, PMP, HardFloat operations, CSR logic and decoder minimization.

The [reference comparison](../../tests/verify_rocket.py) generates Scala Chisel events from scratch, then compares 127 module interfaces, instance connections and 33 annotations. 122 bodies match byte for byte. The five interpreted modules have differences in temporary names and how hardware expressions are decomposed. [Paired Icarus simulations](../../tests/interpreter_sv.py) compare every output of those modules over 2,000 cycles each. A separate 500-cycle program test compares the full tile, including instruction fetch, arithmetic, branches and MMIO. The tested program retires 281 instructions and stores 42 and 43. Simulation covers only the applied stimuli.

## Build 64 Large BOOM tiles

`make check-hybrid` produces `build/hybrid64/BoomCluster.sv` and imports it with CIRCT to check the 64 instances. The default `fc cold` continues to build the original specialized port. Select `--frontend hybrid` for the source-backed configuration and graph. This defaults to `build/hybrid64`. A native or JVM reference build rejects an explicit `--out` containing a hybrid proof or negotiation report to avoid leaving stale evidence beside unrelated RTL. Both compile one tile and instantiate it 64 times with separate memory interfaces.

[The hybrid frontend](api.cpp) generates all **192 class specializations** for this design. It reads the pinned BOOM, Rocket, HardFloat and Chisel utility sources without patching them. The compiler starts with an empty type environment and builds the module inventory directly. Neither upstream build opens the legacy `cold/boom` directory. Use `--upstream DIR` for a custom source tree. The `--source` option selects a directory for the original native port only. The 192 entries expand to 420 module definitions in the Chisel event stream. A single Scala class may have several specializations.

The implementation combines an interpreter for selected Scala expressions and statements, explicit native implementations of library primitives and constructors, and fixed logic for this configuration. The table counts the original manifest entries that each implementation replaces.

| Class definitions | Implementation |
| ---: | --- |
| 4 | [Direct Scala compilation](../native/scala.cpp) of BoomRAS, ForwardingAgeLogic, AMOALU and RocketALU |
| 5 | [Generic modules and black boxes](../native/generic.cpp) for four optimization barriers and the inline plusarg reader |
| 5 | [Tile interface and bridges](tile.cpp), interpreted interrupt crossbar implementation and HellaCache arbiter |
| 1 | [Predictor composition](predictor.cpp) from the selected BOOM predictor lambda and instantiated bank widths |
| 4 | [TileLink buffers](buffer.cpp) from Scala channel declarations, negotiated edges, optional channels and bypass policy |
| 12 | [Chisel Queue and Counter](queue.cpp) instantiated for negotiated TileLink channels |
| 7 | [Two TileLink crossbars, two width widgets and three bundle bridges](network.cpp) |
| 27 | [Chisel utility constructors](library.cpp) for 19 priority arbiters, five queues and three Fibonacci LFSRs |
| 9 | [Branch-aware queues and pipelines](branch.cpp) |
| 9 | [Banked, fully ported and partially ported register files](regfile.cpp) |
| 9 | [Dispatcher and banked issue unit](issue.cpp), [three issue slots and four collapsing queues](collapsing.cpp) |
| 3 | [Pipelined multiplier, divider wrapper and branch mask generator](multiply.cpp) |
| 3 | [Duplicated data array, metadata array and physical memory attribute checker](arrays.cpp) |
| 5 | [Scala interpreter with linked types and child modules](units.cpp) for the FPU and multiplier wrappers, disabled local predictor, null prefetcher and zero-breakpoint unit |
| 29 | [HardFloat arithmetic, rounding, divide and square root, Rocket conversions and FMA pipelines](fp.cpp) |
| 2 | [BOOM FPU and Rocket FPToInt](execution.cpp) |
| 3 | [Two PMP checkers](protection.cpp) and [compressed instruction expansion](compressed.cpp) |
| 13 | [Branch predictor, BTB, BIM, loop and TAGE banks and tables](prediction.cpp) |
| 6 | [Data cache](rename.cpp), [miss handling, probe and writeback units](cache_units.cpp) |
| 19 | [BOOM frontend, fetch, decode, rename, reorder buffer, core and load/store unit](rename.cpp) |
| 16 | [Execution units](execution.cpp), [divider](divider.cpp), [instruction cache](icache.cpp), [page table walker](ptw.cpp) and [TLBs](nbdtlb.cpp) |
| 1 | [Rocket CSRFile](csr.cpp) and its [address and system decoders](csr_decode.cpp) |

### Which constructors run from Scala?

The following paths share the [source interpreter](interpreter.cpp). An adapter supplies the parent scope, imported types, negotiated edges or child signatures. The body runs from the upstream source on each build. The counts in this section are included in the table above.

* **Core** — [Register-file construction sites](regfile.cpp) in the integer core and FP pipeline provide arguments for nine banked, partially ported and fully ported specializations. The interpreter evaluates inherited IO, nested module calls, Scala arrays, port arbitration and assertions. It also runs [BasicDispatcher](issue.cpp) with the issue parameters as a sequence of records. MixedVec preserves a separate type for each lane. The parent parameter bindings, banked issue unit and issue slots still use specialized evaluators.
* **Cache** — [BOOM data and metadata arrays](arrays.cpp) and the [Rocket DCache data array](rocket_cache.cpp) run the Scala memory construction, port selection and mask expressions. The adapter links reset methods and payload types. PMA checking, instruction caches, miss handling and controller integration still have C++ implementations.
* **Floating point** — [Ten specializations](fp.cpp) use linked Scala bodies. These are two widths each of RoundRawFNToRecFN, DivSqrtRecFNToRaw_small, DivSqrtRecFN_small and MulAddRecFNPipe, plus RecFNToRecFN and CompareRecFN. The pipeline reads Chisel's Pipe implementation in Valid.scala. The raw arithmetic, general rounding, integer conversion and surrounding FPU integration still depend on specialized code.
* **Interconnect** — The implementation bodies of [TLBuffer](buffer.cpp) and the equal-width [TLWidthWidget](network.cpp) consume negotiated node inputs and outputs. The interpreter binds child queues, optional channels and fallback values. C++ still constructs the supported graph endpoints, auto ports and bundle bindings, and implements TileLink crossbar arbitration. This does not implement arbitrary width conversion.

The [interpreter tests](../../tests/interpreter.cpp) exercise aliases, array snapshots, mixed-width indexing and a RawModule child without implicit clock or reset. The [network tests](../../tests/network.cpp), [cache tests](../../tests/arrays.cpp), [register-file tests](../../tests/regfile.cpp) and [integration tests](../../tests/meta.py) change expressions in temporary source trees to check that the resulting hardware responds to edits.

### Library source and parallel elaboration

`make upstream-sources` checks the [Chisel 6.7.0 source archive](../chisel-sources.lock) and extracts seven Scala files under `.tools/upstream/chisel/src/chisel3/util`. The native compiler reads these files as text. A custom `--upstream` tree needs the same paths. The [utility linker](library.cpp) visits arbiter and queue applications inside seven selected BOOM and Rocket parent classes. It evaluates payload, cardinality and policy arguments, then groups identical applications. The set of specializations follows the source calls. The C++ parent adapters still expect compatible names and ports.

The [interpreter](interpreter.cpp) elaborates the original constructors with integer and Chisel type arguments. It handles selected auxiliary constructors, ranges, integer-keyed maps and integer sets, option patterns, callable objects, collection reductions and typed memory ports. The LFSRs use the upstream tap table, PRNG state machine and Fibonacci feedback method. Both designs use the same breakpoint and HellaCache arbiter sources. The [library tests](../../tests/library.cpp) change the Scala implementations and check that the generated logic changes.

The BOOM frontend evaluates independent bundle declarations and groups of generators on separate workers. Workers share immutable inputs and build private records, bodies and annotations. The linker checks each exported type and module for conflicts before the dependent parents use those definitions. These tables exist only during one invocation.

### Source types and annotations

[The bundle evaluator](bundle_eval.h) binds positional, named and default arguments and collects fields from selected parents, traits and anonymous IO declarations. It evaluates Scala conditionals and options before computing layout. [Width expressions](width_eval.h) can use arithmetic, selections, log functions, tuple matches and packed widths. [The resolver](records.cpp) follows nested records, vectors and polymorphic Valid and Decoupled payloads, detects recursive types and computes field direction and leaf order.

[BOOM type bindings](boom_types.cpp) and [interface bindings](interface_types.cpp) supply declaration scopes, parameter environments and specialization names. For example, TileLink channels use the data, address, source and sink widths of the negotiated edge. The `param` field on channel A takes the maximum of the widths declared for atomics, permissions and hints. Cache port names follow their client nodes. `Input` and `Output` coerce every nested direction, including `ready` in a Decoupled channel. Other uses of the same bundle retain their own directions. [Mutation tests](../../tests/interface_types.cpp) exercise changed cache geometry, optional fields, packed records and bus widths.

[The interpreter](interpreter.cpp) can import existing child ports, types and implicit values into a Scala constructor. It checks the arguments at each linked constructor call. [Five BOOM modules](units.cpp) now use that mechanism. In these modules, the interpreter executes the original Scala inheritance and constructor bodies. C++ still selects which declarations to link and supplies the supported environments.

For BOOM, [the emitter](../native/main.cpp) resolves inline directives, `dontTouch` paths and the inline plusarg resource against the elaborated hierarchy. It assigns repeated module suffixes in the same order as circuit construction. The mutation tests remove a preservation directive in Scala and check its disappearance from the emitted annotations.

The [expression evaluator](rename.cpp) distinguishes host integers and collections from hardware values, aggregates and instances. It handles scoped bindings, recursive helpers, generator loops and sequence operations. It reuses parsed syntax and immutable token buffers within a single invocation. All source reads, interpretation and circuit construction happen again on the next invocation. The [decoder minimizer](rename_decode.cpp) builds product terms for the branch, instruction and CSR truth tables, including output vectors wider than 64 bits.

The [parameter contract](large.json) records the supported Large BOOM constructor fields. The compiler also checks tile IDs, boundary compatibility and predictor composition. For example, a divider option that changes the hardware but leaves the HardFloat module name unchanged is rejected. Inspect the complete class sets in `build/hybrid64/negotiation.json` after `make check-hybrid`.

```sh
python3 - <<'PYTHON'
import json
with open("build/hybrid64/negotiation.json") as f:
    report = json.load(f)
for group in ("generatedClasses", "portedClasses"):
    print(group, len(report[group]))
    print(*report[group], sep="\n")
PYTHON
```

**Compatibility limit.** The supported full designs are the pinned homogeneous Large BOOM and Big Rocket configurations. Other Scala Chisel modules can use the supported interpreter subset. Configuration inspection covers more combinations than hardware generation. Some constructors and wiring are implemented in C++, so edits outside interpreted expressions may be ignored or rejected. The frontend lacks a complete Scala typechecker, arbitrary macro and plugin execution, and general support for third-party LazyModules.

## Verification

* `make verify-rocket-scala` runs the Rocket comparison and source mutation tests. It requires the Scala toolchain and Icarus. Add `PROVE=1` for a separate CIRCT and Z3 check of the instruction buffer and shift queue. With matching initial register values, the proof compares all outputs and 59 next-state register values for every binary input including reset. The [checker](../../tests/interpreter_sv.py) matches state by name and width, with an explicit mapping from `_reg` to `nBufValid` in IBuf. It assumes two-state logic and excludes power-up and X/Z behavior.

* Lean checks [hart IDs](../../formal/HartId.lean) and [TileLink source ID translation](../../formal/Diplomacy.lean) before publication. The generated `Diplomacy.lean` proves that the two negotiated intervals, `[0, 6)` and `[8, 9)`, cannot alias when truncated to the four-bit source port. Rocket uses the disjoint intervals `[0, 2)` and `[2, 3)` on its two-bit source port. [Address proofs](../../src/address.rs) also check that exactly one region matches every physical address and that its fast test agrees with the negotiated address set. RTL routing, coherence and processor correctness remain outside its scope.
* `make verify-meta` runs evaluator, negotiation, module and mutation tests. It deletes the temporary legacy port after obtaining the reference events and checks the regenerated circuit against the original. It also forces a failure of the second Lean proof and checks publication is blocked.
* As part of `make verify-meta`, [the arbiter test](../../tests/arbiter.py) translates the generated priority logic into `build/meta/Arbiter.lean`. Lean checks the chosen index, payload source, output validity and all handshakes for 25 specializations at eight fan-ins, including wider cache tests. This is a test of the generated statements before CIRCT lowering. The translation and the downstream compiler remain trusted.
* [The register-file test](../../tests/regfile.py) reads the grant logic emitted for the representative Large BOOM tile and generates `build/meta/ReadGrants.lean`. Lean proves for every request-valid vector that a request receives the port indexed by the number of preceding valid requests when that port exists. It also checks readiness and physical port occupancy for 3 requests on 3 ports and 10 requests on 6 ports. Addresses, returned data and storage behavior are outside this property. This test runs in `make verify-meta`, separately from the two proofs required during cold builds.
* [The feedback test](../../tests/feedback.py) translates the emitted XOR expressions, reset values and guarded state writes into `build/meta/Feedback.lean`. For the 6-, 7- and 16-bit LFSRs, Lean checks the next state against independent tap sets for all state and seed bits, reset, seed-valid and increment. It checks nonzero preservation without a seed load. This is a one-step proof and does not establish the period.
* [The decoder test](../../tests/decoder.py) exports the source truth tables and the minimized terms from the native generators. Lean checks 132 branch, instruction, floating-point and system output bits over all 32-bit instructions, subject to each table's specified bits and defaults. It also checks all 152 output bits at every mapped CSR address. This covers the 12-bit address table. Unmapped addresses, virtualization, classification and subsequent selection are outside this proof. These checks run in `make verify-meta` and exclude the translator, emitted wiring and CIRCT.
* `make verify-datapath` applies twelve edits to temporary Scala sources, including changes to register-file arbitration, cache write enables, floating-point comparison and a negotiated TileLink channel. It requires each edit to change native events and compares the cumulative result against Scala Chisel with the edited classes recompiled. This is a differential test, separate from the timed workload.
* `make check-jvm-free` rebuilds the tools in isolation and compiles all three native configurations with JVM launchers blocked. It removes the original port, including all type declarations and annotations, before running the two upstream builds. The Rocket run also removes the BOOM source tree. `make boot-hybrid` runs a program on one tile with three different hart IDs.
* `make verify-config` requires the optional Scala reference. It compares selected constructor fields, including queue parameters and cache geometry, across 14 configurations. It also checks negotiated channel widths, ID sets and interrupt counts for both tile families, plus standalone AMOALU events at 32, 64 and 128 bits. The integer ALU comparison covers all 16 combinations of register width, Zbb, Zbs and conditional zero. Icarus checks all 4,096 input combinations for three four-bit lanes of the multi-file RotatingXor example against the Scala build. A second simulation compares 512 cycles of the buffered arbiter, including backpressure, simultaneous enqueues and dequeues, and depth-three wraparound.
* [The benchmark protocol](../README.md) explains the independent Scala baseline, direct event and RTL comparisons, timing boundaries and results.
