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

The [source provisioner](../prepare.py) fetches the BOOM, Rocket and HardFloat archives for this frontend, checks their SHA-256 against [sources.lock](../sources.lock) and extracts them into `.tools/upstream`. Supply your own trees as `--upstream DIR`, with `boom/src`, `rocket-chip/src` and `hardfloat/hardfloat/src` underneath. Keep changes outside `.tools`, which the provisioner may replace.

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
target/release/fc module --class RocketALU --param xLen=64 \
    --param useZbb=1 --param useZbs=1 --param usingConditionalZero=0 \
    "$rocket/ALU.scala" "$rocket/Consts.scala"
target/release/fc module --class BoomRAS --param nRasEntries=32 \
    --param vaddrBitsExtended=40 "$boom/ifu/bpd/ras.scala"
target/release/fc module --class ForwardingAgeLogic --param n=24 "$boom/lsu/lsu.scala"
```

The compiler selects the named class, accepts integer constructor or inherited values, elaborates the supported Chisel statements, builds MLIR directly and writes `build/modules/CLASS.sv`. It does not read the port. These standalone builds have no cluster-level Lean obligations. Unsupported class bodies such as `BoomCore` fail. The [Scala subset](../native/scala.cpp) covers IO, register and wire construction, vectors, conditionals, integer loops, selected sequence operations and recursive hardware functions used by these examples. For `RocketALU`, the Scala class is `ALU`. The compiler evaluates its inherited IO, operator definitions, tuple bindings, feature conditionals, lookup tables, reductions and bit operations. Specify RV32 or RV64 via `xLen`, and use 0 or 1 for each feature flag.

## Build the linked cluster

`make check-hybrid` produces `build/hybrid64/BoomCluster.sv` and imports it with CIRCT to check the 64 instances. The default `fc cold` continues to build the original specialized port. Select `--frontend hybrid` for the source-backed configuration and graph. This defaults to `build/hybrid64`. A native or JVM reference build rejects an explicit `--out` containing a hybrid proof or negotiation report to avoid leaving stale evidence beside unrelated RTL. Both compile one tile and instantiate it 64 times with separate memory interfaces.

[The hybrid linker](api.cpp) skips 119 class files in the [port manifest](../boom/LargeBoom.nch) before opening them. A class here is a specialization in the manifest. A single Scala class may account for several rows in the manifest. Four classes use the standalone Scala compiler. The remaining generated classes use native library implementations or parsers for specific Scala constructors and statement forms.

| Class definitions | Implementation |
| ---: | --- |
| 4 | [Direct Scala compilation](../native/scala.cpp) of BoomRAS, ForwardingAgeLogic, AMOALU and RocketALU |
| 5 | [Generic modules and black boxes](../native/generic.cpp) for four optimization barriers and the inline plusarg reader |
| 5 | [Tile interface, interrupt crossbar, two bridges and single-client HellaCache arbiter](tile.cpp) |
| 1 | [Predictor composition](predictor.cpp) from the selected BOOM predictor lambda and instantiated bank widths |
| 4 | [TileLink buffers](buffer.cpp) from Scala channel declarations, negotiated edges, optional channels and bypass policy |
| 12 | [TileLink queues](queue.cpp) for the negotiated channel payloads |
| 7 | [Two TileLink crossbars, two width widgets and three bundle bridges](network.cpp) |
| 27 | [Nineteen priority arbiters, five queues and three Fibonacci LFSRs](library.cpp) |
| 9 | [Branch-aware queues and pipelines](branch.cpp) |
| 9 | [Banked, fully ported and partially ported register files](regfile.cpp) |
| 9 | [Dispatcher and banked issue unit](issue.cpp), [three issue slots and four collapsing queues](collapsing.cpp) |
| 3 | [Pipelined multiplier, divider wrapper and branch mask generator](multiply.cpp) |
| 3 | [Duplicated data array, metadata array and physical memory attribute checker](arrays.cpp) |
| 5 | [FPU and multiplier wrappers, disabled local predictor, null prefetcher and zero-breakpoint unit](units.cpp) |
| 16 | [HardFloat comparison, integer and format conversions, rounding and divide/sqrt wrappers, and Rocket fused multiply-add pipelines](fp.cpp) |

The remaining **73** class definitions, shared bundle types and annotations come from the [specialized port](../native/README.md). They include `BoomCore`, `Rob`, `LSU`, `CSRFile`, the cache and TLB controllers, and several HardFloat arithmetic stages. Those 73 files account for 4,016,919 of the original 4,615,538 bytes of class source. Class counts measure how many files were replaced. They give no estimate of gate count or remaining effort.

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

**Compatibility limit.** The parser visits selected declarations. Some constructors use explicit native implementations and fixed connection patterns. Changes to other Scala bodies can have no effect on generated RTL. There is no general Scala typechecker, compiler plugin or macro expansion, arbitrary LazyModule execution, or full upstream Rocket or BOOM core compilation. Changes to the remaining datapath require editing or extending the port.

## Verification

* Lean checks [hart IDs](../../formal/HartId.lean) and [TileLink source ID translation](../../formal/Diplomacy.lean) before publication. The generated `Diplomacy.lean` proves that the two negotiated intervals, `[0, 6)` and `[8, 9)`, cannot alias when truncated to the four-bit source port. The proof uses the negotiated graph. RTL routing, coherence and processor correctness remain outside its scope.
* `make verify-meta` runs evaluator, negotiation, module and mutation tests. It removes all 119 replaced files from a temporary port and checks the full circuit against the original. It also forces a failure of the second Lean proof and checks publication is blocked.
* As part of `make verify-meta`, [the arbiter test](../../tests/arbiter.py) translates the generated priority logic into `build/meta/Arbiter.lean`. Lean checks the chosen index, payload source, output validity and all handshakes for 25 specializations at eight fan-ins, including wider cache tests. This is a test of the generated statements before CIRCT lowering. The translation and the downstream compiler remain trusted.
* `make check-jvm-free` rebuilds the tools in isolation and compiles both native paths. `make boot-hybrid` runs a program on one tile with three different hart IDs.
* `make verify-config` requires the optional Scala reference. It compares selected constructor fields, including queue parameters and cache geometry, across 14 configurations. It also checks negotiated channel widths, ID sets and interrupt counts for both tile families, plus standalone AMOALU events at 32, 64 and 128 bits. The integer ALU comparison covers all 16 combinations of register width, Zbb, Zbs and conditional zero.
* [The benchmark protocol](../README.md) explains the independent Scala baseline, direct event and RTL comparisons, timing boundaries and results.
