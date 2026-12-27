# Native configuration, Diplomacy and Chisel

This frontend evaluates a subset of the pinned BOOM v4 and Rocket Scala sources. It has three entry points. Each works without a JDK or Scala installation. Run the commands from the repository root.

```sh
make bootstrap
make -j3 hybrid-tools
mkdir -p build
fc=target/release/fc
"$fc" config --expression 'new WithNLargeBooms(2) ++ new WithNBigCores(3)'
"$fc" config > build/design.json
"$fc" config --design examples/RocketBoundary.scala > build/rocket.json
"$fc" cold --frontend hybrid --out build/hybrid64
```

The [source provisioner](../prepare.py) fetches only the BOOM and Rocket archives for this frontend, checks their SHA-256 against [sources.lock](../sources.lock) and extracts them into `.tools/upstream`. Supply your own trees as `--upstream DIR`, with `boom/src` and `rocket-chip/src` underneath. Keep changes outside `.tools`, which the provisioner may replace.

## Evaluate configuration and connections

`fc config --expression` evaluates the specified mixins and prints the resolved tile constructors as JSON. The example yields tile IDs `[3,4,0,1,2]`. The BOOM mixin prepends its attachments and offsets their IDs by the number of tiles already configured on its right.

[The evaluator](config.cpp) interprets constructor defaults and named arguments, options, case classes and copies, integer expressions, sequences, range maps, tabulation, selected lambdas, pattern matches, and CDE lookups through `site`, `here` and `up`. It reads declarations from the pinned sources and has native implementations for selected library types and terminal defaults. The tests cover eight BOOM sizes, four Rocket sizes, RV32 and a mixed configuration. An expression can describe more configurations than the hardware compiler supports.

`fc config` reads the [benchmark entry point](../src/main/scala/Elaborate.scala) or a file specified with `--design FILE.scala`. It evaluates the configuration, then negotiates the first homogeneous tile's connections. The JSON contains `config` and `boundary`. The [Rocket example](../../examples/RocketBoundary.scala) selects `WithNBigCores`, collects `RocketTileAttachParams` and supplies `PriorityMuxHartIdFromSeq(Seq(first.tileParams))` when instantiating the tile. The [differential test](../../tests/config_oracle.py) compiles the same boundary with Scala for comparison.

[The graph solver](diplomacy.cpp) handles clients, managers, adapters, width changes, crossbars, fixed bindings and star bindings. It propagates parameters in both directions, checks cardinalities and cycles, and computes widths, transaction-ID offsets, latency and coherence support. The BOOM and Rocket source readers recognize the specific connection chains, interrupt bindings and bundle bridges used here. The benchmark BOOM port has 128 data bits, four source bits and a source ID limit of nine. The Big Rocket port has two source bits and a limit of three.

## Compile unchanged individual modules

```sh
rocket=.tools/upstream/rocket-chip/src/main/scala/rocket
boom=.tools/upstream/boom/src/main/scala/v4
target/release/fc module --class AMOALU --param operandBits=64 \
    "$rocket/AMOALU.scala" "$rocket/Consts.scala"
target/release/fc module --class BoomRAS --param nRasEntries=32 \
    --param vaddrBitsExtended=40 "$boom/ifu/bpd/ras.scala"
target/release/fc module --class ForwardingAgeLogic --param n=24 "$boom/lsu/lsu.scala"
```

The compiler selects the named class, accepts integer constructor or inherited values, elaborates the supported Chisel statements, builds MLIR directly and writes `build/modules/CLASS.sv`. It does not read the port. These standalone builds have no cluster-level Lean obligations. Unsupported class bodies such as `BoomCore` fail. The [Scala subset](../native/scala.cpp) covers IO, register and wire construction, vectors, conditionals, integer loops, selected sequence operations and recursive hardware functions used by the three examples.

## Build the linked cluster

`make check-hybrid` produces `build/hybrid64/BoomCluster.sv` and imports it with CIRCT to check the 64 instances. The default `fc cold` continues to build the original specialized port. Select `--frontend hybrid` for the source-backed configuration and graph. This defaults to `build/hybrid64`. A native or JVM reference build rejects an explicit `--out` containing a hybrid proof or negotiation report to avoid leaving stale evidence beside unrelated RTL. Both compile one tile and instantiate it 64 times with separate memory interfaces.

[The linker between sources](api.cpp) excludes 29 classes from the [port manifest](../boom/LargeBoom.nch) before opening their files. It materializes them with the following mechanisms.

| Class definitions | Implementation |
| ---: | --- |
| 3 | Direct Scala class compilation of BoomRAS, ForwardingAgeLogic and AMOALU |
| 5 | [Generic module and black-box generators](../native/generic.cpp) for four optimization barriers and the inline plusarg reader |
| 4 | [Tile interface, interrupt crossbar and two bridges](tile.cpp), with native wiring for the fixed boundary |
| 1 | [Predictor composition](predictor.cpp) from the selected BOOM predictor lambda and instantiated bank widths |
| 4 | [TileLink buffer construction](buffer.cpp) from Scala channel declarations, negotiated edges, optional channels and bypass policy |
| 12 | [Native Queue implementation](queue.cpp) specialized to the negotiated payloads |

The remaining 163 class definitions, shared types and annotations come from the [specialized port](../native/README.md). The [parameter contract](large.json) records the supported Large BOOM constructor fields. The compiler separately checks tile IDs, boundary compatibility and predictor composition. It rejects incompatible configurations. The report in `negotiation.json` lists generated classes, the count of linked definitions, configuration and edges.

**Compatibility limit.** The parser visits selected declarations. Some constructors use explicit native implementations and fixed connection patterns. Changes to other Scala bodies can have no effect on generated RTL. There is no general Scala typechecker, compiler plugin or macro expansion, arbitrary LazyModule execution, or full upstream Rocket or BOOM core compilation. Changes to the remaining datapath require editing or extending the port.

## Verification

* Lean checks [hart IDs](../../formal/HartId.lean) and [TileLink source ID translation](../../formal/Diplomacy.lean) before publication. The generated `Diplomacy.lean` proves that the two negotiated intervals, `[0, 6)` and `[8, 9)`, cannot alias when truncated to the four-bit source port. The proof uses the negotiated graph. RTL routing, coherence and processor correctness remain outside its scope.
* `make verify-meta` runs evaluator, negotiation, module and mutation tests. It removes all 29 replaced files from a temporary port and checks the full circuit against the original. It also forces a failure of the second Lean proof and checks publication is blocked.
* `make check-jvm-free` rebuilds the tools in isolation and compiles both native paths. `make boot-hybrid` runs a program on one tile with three different hart IDs.
* `make verify-config` requires the optional Scala reference. It compares selected constructor fields, including queue parameters and cache geometry, across 14 configurations. It also checks negotiated channel widths, ID sets and interrupt counts for both tile families, plus standalone AMOALU events at 32, 64 and 128 bits.
* [The benchmark protocol](../README.md) explains the independent Scala baseline, direct event and RTL comparisons, timing boundaries and results.
