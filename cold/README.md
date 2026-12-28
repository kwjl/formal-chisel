# JVM-free cold builds of Large BOOM v4 and RocketTile

`make check-hybrid` builds the [JVM-free frontend](meta/README.md), compiles the 64-hart Large BOOM cluster and imports its SystemVerilog. The upstream Scala sources remain unchanged. Native interpreters and configuration-specific constructors generate all 192 class specializations for the pinned BOOM configuration, including its Rocket components. They build types from Scala declarations, configuration values and negotiated edges on each invocation. `make check-rocket` compiles the complete 64-hart RocketTile design with 78 generated classes. Both builds generate annotations and run without the original port, including its `Bundles.nch` and `annotations.json` files. The [multi-file interpreter](meta/interpreter.cpp) also accepts user-defined generators in its supported Scala subset.

`make cold` builds the Rust driver, native Chisel compiler and direct CIRCT backend as needed. It then compiles the [native generator sources](boom/LargeBoom.nch), checks the ID proof in Lean 4 and publishes `build/cold64/BoomCluster.sv`. Neither tool compilation nor design compilation on this path requires Java, Scala tooling, GraalVM or a cached hardware input.

**Default port.** This is an editable, specialized port of one configuration. Two classes compile directly from upstream Scala Chisel source. The other 190 classes use a native Chisel dialect derived during development from a one-time JVM elaboration of the pinned design. This captures decisions already made by Scala macros, Chisel and Diplomacy. The default port can be built independently of the upstream source trees. The [port guide](native/README.md) explains the grammar, remaining restrictions, migration and how to reproduce the source tree. See the [upstream licenses and notices](boom-licenses/README.md).

## Hybrid measurements

The [current comparison](../benchmarks/components-source.json) ran one clean build per path on an Apple M4 Pro. Each process used the same 64-hart Large BOOM v4 design, a fresh source extraction and an empty output directory. The two Scala builds recompiled the generator independently. Native compilation and elaboration run together in the Chisel interpreter. Compilers, SDKs and downloaded archives were installed before timing. The OS file cache remained enabled.

| Stage | Scala with standard firtool | Scala with direct CIRCT | JVM-free with direct CIRCT |
| --- | ---: | ---: | ---: |
| Extract and prepare sources | 59.103 s | 61.008 s | 0.150 s |
| Elaborate | 9.679 s | 9.442 s | 0.441 s |
| CIRCT | 18.776 s | 6.371 s | 5.822 s |
| Lean 4, concurrent with CIRCT | 2.697 s | 2.566 s | 0.505 s |
| Link | 0.017 s | 0.012 s | 0.014 s |
| **Wall time** | **87.614 s** | **76.875 s** | **6.458 s** |
| Speedup from using the JVM-free path | 13.57× | 11.90× | 1× |

The direct inputs were byte-identical at 50,274,571 bytes. All three builds produced identical SystemVerilog and hart-ID proof files. The native build also checked negotiated address and source-ID ranges. The 64-hart import passed. The [workload](#workload) compiles one tile definition and instantiates it 64 times.

A 100× speedup would require **876 ms** against standard firtool or **769 ms** against the matched backend. In this sample, the native process spent 667 ms on MLIR construction and verification and 4,996 ms on passes and export. These two stages dominate the remaining time. One round does not estimate run-to-run variation.

### Changes relative to the preceding native compiler

The paired tests alternated execution order against `e21f099` and verified equality outside the timed sections. Both native stages had slightly higher median times. These measurements do not establish a speedup from the latest changes.

| Isolated stage | Pairs | Previous median | Current median | Output check |
| --- | ---: | ---: | ---: | --- |
| [Source through native event export](../benchmarks/components-frontend.json) | 6 | 451.7 ms | 465.1 ms | Events and negotiation report matched |
| [Direct CIRCT through split SV export](../benchmarks/components-backend.json) | 4 | 4,812.8 ms | 4,854.1 ms | All 220 files matched |

The direct builder decoded 165 distinct port signatures across 420 module entries. Both backends shared 209 definitions. The frontend comparison excludes source extraction, CIRCT, Lean and linking. The backend comparison starts the timer after regenerating the input in each fresh directory.

### Previous hybrid measurements at `e21f099`

The [cold comparison](../benchmarks/templates-source.json) used an Apple M4 Pro. Both sides extract sources into fresh trees and compile their generators for each sample. Installed compilers and downloaded archives are reused. OS file caches stay enabled. No earlier hardware outputs are consumed.

| Round | Scala release | Scala direct fast | JVM-free direct fast | Release speedup | Matched speedup |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 46.736 s | 39.215 s | 3.184 s | 14.68× | 12.32× |
| 2 | 148.696 s | 40.413 s | 3.515 s | 42.30× | 11.50× |
| 3 | 150.897 s | 169.424 s | 12.698 s | 11.88× | 13.34× |

Host load increased during the second round. The runner rotates the order, so the slower interval affected two release measurements and one native measurement. All samples are retained. The median of the three within-round ratios is **14.68×** against release and **12.32×** with the same backend. Even a paired ratio can be affected by a load change inside a round. Dividing the independent release and native medians below would give 42.30×, which overstates the improvement under comparable conditions.

| Median of three runs | Scala Chisel release | Scala Chisel direct fast | JVM-free direct fast |
| --- | ---: | ---: | ---: |
| Source extraction and preparation, including Scala compilation | 90.553 s | 32.239 s | 0.077 s |
| Elaboration, including native generator compilation | 21.135 s | 5.052 s | 0.258 s |
| CIRCT | 36.778 s | 3.087 s | 3.160 s |
| Lean checks, concurrent with CIRCT | 3.273 s | 2.474 s | 0.314 s |
| Linking | 0.032 s | 0.008 s | 0.011 s |
| End to end | 148.696 s | 40.413 s | 3.515 s |

Stage medians are independent. Native wall times ranged from 3.184 s to 12.698 s. Both direct paths produced identical 50,274,571-byte circuit events. All cases emitted byte-identical SystemVerilog and hart-ID proofs. The hybrid build additionally verifies crossbar source-ID separation and address decoding in Lean. The [frontend guide](meta/README.md) describes the parameter restrictions and remaining C++ constructors.

**What limits the speedup.** Against the fastest observed Scala release run, 100× requires 467 ms end to end. The JVM-free path spent a median 332 ms extracting sources and running the generator before CIRCT began. CIRCT took 3.160 s, including 255 ms of direct MLIR construction and initial verification and 2.816 s of passes and export.

The separate stage comparisons below used the previous implementation at `75a8a1a` and ran during the higher load interval. Compare each stage against its paired baseline.

The [native frontend comparison](../benchmarks/templates-frontend.json) alternated the two compilers for ten pairs on the same extracted sources. From process launch through negotiation and event export the median changed from 2082 ms to 1131 ms (1.84×). Every run produced identical events and a matching negotiation report. These times exclude extraction, CIRCT, Lean and linking.

The [alternating backend comparison](../benchmarks/templates-backend.json) isolated the CIRCT pipeline changes. Across four pairs of fresh elaborations, both versions shared 209 definitions per build. Median backend time changed from 12.418 s to 11.108 s (-10.5%). All event streams and all 220 split output files agreed. These backend timings exclude the frontend, Lean and cluster linking.

In the [single cold run rebuilding both native tools](../benchmarks/templates-tools.json), the JVM-free path took 87.390 s against 193.308 s for Scala, or **2.21×**. The native C++ compiler builds overlap. This sample ran during the higher load interval. This measurement still uses the installed Rust driver, Scala compiler, C++ toolchain, CIRCT SDK and Lean.

## Earlier measurements of the original port

On the Apple M4 Pro, the [three-round clean build](../benchmarks/port-source.json) measured **37.22 s for Scala Chisel and 4.51 s for the native port**. The 8.25× speedup includes compilation of each generator. The 100× target requires a native wall time at or below 372 ms.

| Median of three runs | Scala Chisel release | Native direct fast |
| --- | ---: | ---: |
| Source preparation and Scala compilation | 23.769 s | Included below |
| Generator execution, including native source compilation | 3.814 s | 0.117 s |
| CIRCT process | 9.313 s | 4.349 s |
| Lean check, concurrent with CIRCT | 0.131 s | 0.130 s |
| Linking | 0.012 s | 0.009 s |
| End to end | **37.220 s** | **4.509 s** |

Of the native CIRCT time, 251 ms went to direct MLIR construction and verification and 4.005 s to passes and export. This is the main remaining cost. The median of each stage is computed separately.

The [second comparison](../benchmarks/port.json) used prepared Scala classes. With both frontends using the **same direct fast backend**, the native path was **1.78× faster**. Switching from stock CIRCT passes to the specialized sequence reduced the native median from 5.33 s to 4.43 s.

| Median of three runs | Scala JVM | Native |
| --- | ---: | ---: |
| Text FIRRTL, release | 13.367 s | — |
| Direct MLIR, stock | — | 5.328 s |
| Direct MLIR, fast | 7.871 s | 4.429 s |

The [single run rebuilding both C++ tools](../benchmarks/port-tools.json) took 12.51 s for native and 37.01 s for clean Scala, or **2.96×**. Compiling the frontend cost 2.39 s and compiling the CIRCT adapter cost 5.37 s. The installed CIRCT SDK, Lean, Rust driver and Scala compiler were provisioned in advance. This is a more conservative check of first use than the generator-only comparison.

The recorded SystemVerilog SHA-256 is `37d1fddc64e3090dcae8eb72c78b6fadef25c5f1d95b935d52b9633a127a4d55`. Both paths generated the same 50,274,571-byte direct event stream. The earlier [Native Image measurements](../benchmarks/direct-source.json) are historical and use a different compiler and JDK.

## How the compiler works

1. [The upstream frontend](meta/api.cpp) evaluates the configuration and graph, evaluates [bundle constructors](meta/bundle_eval.h), binds [channel types](meta/interface_types.cpp) to negotiated edges and elaborates the module inventory. It collects preservation, inlining and black-box directives as the modules are built. It checks the supported fields against [the Large BOOM parameter contract](meta/large.json). For the separate original port, [the program loader](native/program.h) instead reads the manifest, loads class bodies and expands loops. Both paths use [the PLA generator](native/pla.h) for balanced product-term logic.
2. [The native compiler](native/main.cpp) compiles classes independently on up to eight workers. It expands aggregate wiring, constructs the module tree and assigns fresh instance targets in declaration order. The 192 BOOM classes instantiate 420 modules, including an external plusarg reader. The 78 Rocket classes instantiate 127 modules. The optional JVM path runs the independent [Scala entry point](src/main/scala/Elaborate.scala) and can produce either textual FIRRTL or the same binary events using [DirectEvents.scala](src/main/scala/DirectEvents.scala).
3. Direct mode passes a fresh binary event file (`FCB1`) through a private temporary directory. It contains the top name, annotations and length-prefixed records of types, expressions, declarations and statements. The driver accepts no external event file. It writes no textual FIRRTL or MLIR assembly. [The CIRCT builder](direct/ir.h) memory-maps the events, constructs typed operations and SSA references, shares literals and dominating aggregate accesses, asks CIRCT for primitive result types and verifies the resulting MLIR. The largest modules are scheduled first.
4. [The backend](direct/main.cpp) runs the passes and split SystemVerilog exporter in the same process. [The driver](../src/cold.rs) starts Lean in parallel with CIRCT on **both** paths. Before publishing, [the linker](../src/boom.rs) derives the required proof from the emitted port width and tile count and compares it byte for byte with the checked proof. It links the cluster and records a fingerprint of the fresh input. Temporary files go away on exit.

### Pipeline options

| `--ir` | `--profile` | Behavior |
| --- | --- | --- |
| `direct` | `fast` | Specialized pass list for the pinned tile generators |
| `direct` | `stock` | Standard CIRCT pass list with repeated pass verification disabled, to isolate the effect of pass selection |
| `direct` | `release` | Standard CIRCT pass list with verification after each pass |
| `firrtl` | `release` | Scala comparison baseline using the standard `firtool` CLI |
| `firrtl` | `fast` | Previous text path with eight threads, source locations ignored and per-pass verification disabled |
| Either | `icarus` | Simulation RTL with initialization macros and compatible lowering settings |

The [specialized pass list](direct/pipeline.h) groups module-local transforms in parallel traversals. It leaves out work for unused constructs such as classes, domains, layers, optional instances and hierarchical metadata. It retains annotation lowering, width and reset inference, memory handling, deduplication, combinational-loop checking, canonicalization, intermodule constant propagation, dead code elimination and black-box emission. HW to SV lowering and Verilog export use the stock CIRCT APIs. In the fast hardware profile, selected storage-heavy leaves defer canonicalization until after constant propagation and wire removal. These include leaves with a single-entry memory, leaves whose memories all have combinational reads, and memory-free leaves with more than 256 scalar registers. The threshold is a performance heuristic. Other modules retain early cleanup before read/write inference. The fast path also omits a redundant canonicalization just before dead code elimination and a connection merge after scalarization. Fast mode moves local register and wire cleanup into the parallel traversal ahead of the first intermodule constant propagation. The simulation profile retains its register randomization and original cleanup order. Stock and release profiles use the standard CIRCT passes.

The [direct builder](direct/ir.h) interns identical binary port signatures within a single invocation. Different names can share the decoded MLIR types and port index lookup even when the modules have different bodies. Directions, names and nested field types participate in the byte comparison. Reusing the initial types leaves separate inference sites for modules with unresolved widths.

The [fast cycle checker](direct/acyclic.h) visits the instance graph child-first and checks independent modules at the same depth in parallel. It computes a dependency graph for scalar values and uses CIRCT's register and memory dataflow semantics. Each parent consumes its children's port dependencies. Unsupported constructs and suspected cycles go through the standard CIRCT checker for diagnosis. The [regression tests](../tests/direct.py) include hierarchical feedback and asynchronous and synchronous memory reads.

The fast hardware pipeline uses [sparse constant propagation](direct/propagate.h) twice, before and after local cleanup. It follows the MLIR uses of known integer literals. A shared input becomes constant only when all its call sites agree. An eligible connection must have a single local driver with the same type. The pass keeps destination operands intact and skips preserved values, forceable nodes and state boundaries. For circuits with unsupported port types, nested regions or instance choices, it runs CIRCT's standard intermodule pass. The [integration tests](../tests/direct.py) cover conflicting callers, dynamic values, signed widening, memory and preserved ports.

Fast mode interns private module definitions in the current build. It first compares port signatures and full event encodings. The [structural comparison](direct/ir.h) also recognizes parents whose child target names differ when the referenced children have already been interned as the same MLIR operation. The remaining bytes must match exactly, including instance names, types, parameters and conditional branches. This raises the number of shared definitions from 196 to 209 on the pinned Large BOOM design. It requires resolved port widths and eligible annotations. The top, external modules, analog ports and targets of annotations are excluded. Hierarchical or unrecognized annotations disable this optimization. A design with asynchronous resets is rebuilt without sharing before width and reset inference. The full CIRCT deduplication pass still runs. No module survives a build. On macOS, `cold/direct/build.sh` links jemalloc when available through `pkg-config`. Set `FC_JEMALLOC=0` and rerun that script to use the system allocator.

This adapter is specific to the pinned generator. It supports its inline black boxes, inlining directives and preservation annotations. It omits unrelated Chisel metadata. Recheck the event encoding, annotation filter and pass list if the design changes. The encoder rejects unsupported AST nodes. Use the release profile when validating new pass sequences. The fast pipeline checks the initial MLIR and skips repeated verification after each pass. Lean is mandatory for every profile.

## Workload

The [upstream Scala reference](src/main/scala/Elaborate.scala) constructs [WithNLargeBooms(64)](https://github.com/riscv-boom/riscv-boom/blob/cf8e6d7ac36bd252ccc2a41767588634228da73b/src/main/scala/v4/common/config-mixins.scala) and checks for tile IDs 0–63. Each Large BOOM v4 tile has fetch width 8, decode width 3, a 96-entry ROB and four issue queues with widths 2, 1, 3 and 1. The memory beat is 128 bits. The hart ID path is ten bits wide.

The tiles are homogeneous. Each case builds **one** representative tile. The Scala design uses a Diplomacy boundary that specifies external memory, interrupts and the reset vector. The hybrid frontend performs its own negotiation for this boundary. The original port preserves the resulting interface. CIRCT compiles that module once per build. The same [Rust linker](../src/boom.rs) instantiates it 64 times using an SV generate loop. The top has separate TileLink ports and a common clock and reset. This workload excludes shared fabric, platform peripherals and a Chipyard test harness. A comparison with a JVM elaboration of 64 independent generators or a complete SoC would measure different work.

The source pin includes [the upstream issue-unit connection fix](https://github.com/riscv-boom/riscv-boom/commit/383f241cfe3f75d07f327ce37377e6ba66b5aa76) and [the upstream switch back to collapsing queues](https://github.com/riscv-boom/riscv-boom/commit/cf8e6d7ac36bd252ccc2a41767588634228da73b). During bring-up the intermediate matrix-queue revision elaborated with the third dispatch lane tied low and stalled the boot program. The SV test now rejects that tie-off.

## Reproducing the comparison

Use [the project prerequisites](../README.md#build-and-check) and C++20. The measured machine is an Apple M4 Pro with 48 GB of RAM. Linux x86-64 download pins are included and remain untested here.

### Native builds

```sh
make bootstrap
make -j3 hybrid-tools
make check-hybrid
make check-rocket
make verify-meta
make boot-hybrid
make check-cold
make check-jvm-free
make verify-native
make boot-cold
target/release/fc cold --frontend hybrid --circt-timing --out build/direct64 2>build/passes.log
```

`make bootstrap` installs or locates the pinned CIRCT release and Lean. The [SDK installer](sdk.sh) checks the SHA-256 of the matching shared libraries and headers. `make cold-tools` builds `fc`, `.tools/cold/chisel` and `.tools/cold/direct`. The native compiler build runs up to 12 compiler processes by default. Set `FC_NATIVE_JOBS` to change the limit. The compiler tools can be reused across any number of generator source edits. Native source preparation unpacks the [pinned Chisel sources](chisel-sources.lock) with Python’s ZIP reader. It requires neither the Java runtime nor a Java archive tool. Every invocation of `fc cold` reads and compiles all the generator sources again. Use `--source DIR` for another copy of the original port. Hybrid builds accept `--upstream DIR` for the Scala source trees and reject `--source`. Native builds require `--ir direct`, which is the default.

[The isolation test](../tests/jvm_free.py) copies the port, BOOM, Rocket, HardFloat and Chisel utility sources, Scala entry point, native compiler sources, Rust project, Makefile and formal files to a temporary workspace. It uses provisioned SDK and Lean installations and the local Cargo dependency cache, builds all three tools with an empty target directory and no compiled Scala classes or migration tools, blocks Java/Scala/Native Image/firtool launchers on PATH, and checks the 64-tile RTL. Before either upstream build, it deletes the entire `cold/boom` directory. The Rocket run also removes the upstream BOOM sources. This is a dependency test. Timing the tool builds separately avoids counting the shared Rust driver against just one frontend.

### Optional Scala reference and measurements

Install a JDK for the reference only. The provisioner uses `JAVA_HOME` or the Java executable on PATH. [The source lock](sources.lock) and [Maven lock](maven.lock) pin the reference inputs. [The preparation script](prepare.py) compiles the macros, libraries and driver with the Chisel plugin. Run comparisons individually to avoid concurrent writes to the tool directory.

```sh
make scala-tools
make verify-rocket-scala PROVE=1
make verify-config
make verify-datapath
make bench-hybrid
python3 cold/bench.py --hybrid --from-source --match-backend --runs 1 --json build/cold/components-source.json
python3 cold/bench.py --hybrid --runs 3 --json build/cold/hybrid.json
python3 cold/bench.py --hybrid --rebuild-tools --runs 1 --json build/cold/hybrid-tools.json
make verify-direct
make verify-scala PROVE=1
make verify-hybrid-scala PROVE=1
python3 cold/bench.py --from-source --runs 3 --json build/cold/source.json
python3 cold/bench.py --runs 3 --json build/cold/timings.json
python3 cold/bench.py --rebuild-tools --runs 1 --json build/cold/tools.json
```

* [The runner](bench.py) rotates execution order across rounds. Each sample starts fresh processes in an empty output directory. There are no warmups, hardware cache hits or earlier FIRRTL, event, MLIR or SystemVerilog inputs. OS file caches remain enabled.
* `--from-source` includes fresh Scala source extraction and compilation into new class directories before JVM elaboration. The native compiler compiles its generator sources inside `fc cold`. Hybrid source runs also time fresh extraction of the pinned BOOM, Rocket, HardFloat and Chisel utility sources in a separate directory. The prior migration, compiler installation, downloads, shared Rust driver compilation and independent comparisons are excluded. `--rebuild-tools` also charges compilation of the two C++ programs to the native path. It builds them concurrently, as in `make -j3 hybrid-tools`.
* The default comparison starts with prepared Scala classes and still compiles the native sources each time. The direct fast pair uses the same C++ backend and pass sequence. Stock uses the standard passes without repeated verification.
* Wall time includes generator launch, elaboration, event or FIRRTL production, CIRCT, Lean, linking, fingerprinting, publication and cleanup. Lean overlaps CIRCT, so stage times are not additive. Each report requires identical SystemVerilog and hart-ID proof digests across all cases, matching direct event digests across frontends, and a successful independent SV import. The hybrid comparison also checks that the negotiation report and second Lean proof are stable across hybrid samples. In source mode `--match-backend` adds a timed direct JVM control with fresh Scala compilation in each round. `make bench-hybrid` enables it. Otherwise the extra direct JVM check is outside the timings.

### Measuring frontend and backend changes separately

Use the same SDK and compiler to build the earlier native compiler and direct backend. The frontend comparison measures from process launch to event and negotiation export. The backend comparison times CIRCT on fresh events. Both exclude source extraction, Lean and linking. Run from the repository root after `make hybrid-tools`. Each pair regenerates both circuits from the upstream sources. The order alternates between pairs.

```sh
mkdir -p build
prev=$(mktemp -d "$PWD/build/previous.XXXXXXXX")
git archive e21f099 cold/native cold/meta cold/direct | tar -xf - -C "$prev"
mkdir -p "$prev/.tools"
ln -s "$PWD/.tools/direct" "$prev/.tools/direct"
"$prev/cold/native/build.sh"
"$prev/cold/direct/build.sh"
python3 cold/bench_backend.py --frontend --baseline "$prev/.tools/cold/chisel" \
    --revision "$(git rev-parse e21f099)" --pairs 6 --json build/cold/frontend.json
python3 cold/bench_backend.py --baseline "$prev/.tools/cold/direct" \
    --revision "$(git rev-parse e21f099)" --pairs 4 --json build/cold/backend.json
```

## Verification scope

`make verify-rocket-scala` compares an independently compiled upstream RocketTile against the native generator and runs differential simulations of the full tile and the five modules with different event bodies. With `PROVE=1`, CIRCT and Z3 check outputs and all 59 next-state registers in the instruction buffer and shift queue under arbitrary binary inputs and equal starting states. See [native frontend coverage](meta/README.md).

`make verify-config` compares the evaluator with the actual Scala generators on 14 configurations and checks both BOOM and Rocket boundary parameters against Scala Diplomacy. It also checks three AMO widths and 16 integer ALU configurations against Scala Chisel. It compiles both files of the user-defined RotatingXor example with both frontends, then compares all 4,096 inputs for three four-bit lanes in Icarus. `make verify-meta` checks configuration edits, protocol constraints, unsupported constructs, and removal of the legacy port, including its types and annotations. It widens a TileLink permission field in Scala and checks that the resulting SystemVerilog port grows from three bits to four. It also verifies decoder minimization and priority arbiters with Lean. `make verify-datapath` compares the full Chisel event stream after eight cumulative source edits against a Scala build of the same changes. Hybrid runs also require a [Lean proof](../formal/Diplomacy.lean) that the crossbar's two negotiated client source-ID intervals cannot alias after translation to the negotiated port width. [The integration](../src/diplomacy.rs) checks the identity, direction, cardinality and bounds of those edges before generating the theorem. The [address proof](../src/address.rs) checks that exactly one region covers every address and that the simplified tests for both regions match the full address masks. It leaves the RTL implementation of routing unproved.

[The integration test](../tests/direct.py) checks malformed event rejection, module sharing guards, combinational cycle detection, exact agreement with Scala before lowering, the release and fast RTL from both JVM-free frontends against standard firtool, and failure to publish if Lean rejects the proof. [Source tests](../tests/source.py) exercise edited and invalid programs. [The Scala tests](../tests/scala.cpp) vary parameters and operations.

`make verify-scala` and `make verify-hybrid-scala` compare the two BOOM classes compiled from Scala source against a fresh JVM build with the Icarus profile. [The testbench](../tests/native.sv) covers 23,360 forwarding and 3,200 RAS vectors. `PROVE=1` additionally requires Z3, `circt-opt` and `circt-translate` from a full CIRCT installation. [The equivalence test](../tests/native.py) cuts registers at their inputs and outputs, checks the state correspondence by name and width, and compares outputs and all 37 next-state values under arbitrary binary inputs and equal starting states. It excludes X/Z and power-up behavior.

Every cold build runs [Lean 4](../formal/HartId.lean) with warnings treated as errors. The theorem covers representability and uniqueness of 64 IDs in the ten-bit port. [The independent SV import](../tests/boom.py) checks all tile instances, their constant IDs, dispatch connectivity and core/CSR port widths. [The boot program](../tests/boot.sv) exercises the CSR path on an individual tile with deterministic initialization. IDs 0, 63 and 1023 reached their requested pages at cycle 69. These checks leave full ISA correctness, cache coherence and whole-SoC behavior unproved.

The Scala reference still emits 152 dynamic-index width warnings in the upstream design. They are visible in the JVM build's `elaboration.log`. The native compiler does not reproduce the Scala diagnostic pass.
