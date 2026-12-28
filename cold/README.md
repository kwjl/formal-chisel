# JVM-free cold builds of 64 Large BOOM v4 harts

`make check-hybrid` builds the [JVM-free frontend](meta/README.md), compiles the 64-hart Large BOOM cluster and imports its SystemVerilog. The upstream Scala sources remain unchanged. Native interpreters and configuration-specific constructors generate all 192 class specializations for the pinned BOOM configuration, including its Rocket components. The only inputs shared with the old port are the bundle schema and CIRCT annotations. A standalone RocketTile and arbitrary Scala programs remain unsupported.

`make cold` builds the Rust driver, native Chisel compiler and direct CIRCT backend as needed. It then compiles the [native generator sources](boom/LargeBoom.nch), checks the ID proof in Lean 4 and publishes `build/cold64/BoomCluster.sv`. Neither tool compilation nor design compilation on this path requires Java, Scala tooling, GraalVM or a cached hardware input.

**Default port.** This is an editable, specialized port of one configuration. Two classes compile directly from upstream Scala Chisel source. The other 190 classes use a native Chisel dialect derived during development from a one-time JVM elaboration of the pinned design. This captures decisions already made by Scala macros, Chisel and Diplomacy. The default port can be built independently of the upstream source trees. The [port guide](native/README.md) explains the grammar, remaining restrictions, migration and how to reproduce the source tree. See the [upstream licenses and notices](boom-licenses/README.md).

## Hybrid measurements

The [clean-source comparison](../benchmarks/datapath-source.json) on an Apple M4 Pro measured **10.56×** against standard firtool and **9.10×** against Scala using the same direct fast backend. Both sides extract sources into fresh trees and compile their generators for each sample. Installed compilers and downloaded archives are reused. OS file caches stay enabled. Neither path consumes earlier hardware outputs.

| Median of three runs | Scala Chisel release | Scala Chisel direct fast | JVM-free direct fast |
| --- | ---: | ---: | ---: |
| Source extraction and preparation, including Scala compilation | 27.800 s | 29.145 s | 0.127 s |
| Elaboration, including native generator compilation | 4.327 s | 4.594 s | 0.390 s |
| CIRCT | 11.396 s | 3.646 s | 3.590 s |
| Lean checks, concurrent with CIRCT | 2.079 s | 1.888 s | 0.359 s |
| Linking | 0.014 s | 0.019 s | 0.007 s |
| End to end | 43.997 s | 37.887 s | 4.165 s |

Medians are independent. Both frontends produced identical 50,274,571-byte direct events, byte-identical SystemVerilog and identical hart-ID proofs. The hybrid build additionally verifies crossbar source-ID separation in Lean. It uses the pinned Large BOOM configuration and the shared schema described [in the frontend guide](meta/README.md).

**What limits the speedup.** The 100× goal allows 440 ms end to end against Scala release. The JVM-free CIRCT stage took 3.590 s, including 283 ms of direct MLIR construction and initial verification and 3.222 s of passes and export. The fast builder shared 196 duplicate private module definitions within each fresh compilation. The [previous benchmark](../benchmarks/generators-source.json) used the port for 73 class specializations and measured 3.591 s in CIRCT. That run reached 3.966 s end to end versus 4.165 s here. The larger speedup ratio reflects a slower Scala baseline in this run. The two rounds were collected at different times and are not a controlled measurement of the frontend changes.

The [prepared-class comparison](../benchmarks/datapath.json) separates Java startup, elaboration and CIRCT from the cost of compiling Scala libraries.

| Median of three runs | Scala JVM | JVM-free |
| --- | ---: | ---: |
| Text FIRRTL, release | 15.803 s | — |
| Direct MLIR, stock | — | 5.852 s |
| Direct MLIR, fast | 8.188 s | 4.223 s |

With precompiled Scala classes, the JVM-free path was **1.94×** faster using the same direct fast backend. The fast path reduced native wall time from 5.852 s to 4.223 s. CIRCT passes and export fell from 4.964 s to 3.364 s. In the [single clean run rebuilding both native tools](../benchmarks/datapath-tools.json), the JVM-free path took 15.186 s against 41.557 s for Scala, or **2.74×**. The native C++ compiler builds overlap. This measurement still uses the installed Rust driver, Scala compiler, C++ toolchain, CIRCT SDK and Lean.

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

1. [The upstream frontend](meta/api.cpp) evaluates the configuration and graph, loads the shared bundle schema and annotations and elaborates the module inventory. It checks the supported fields against [the Large BOOM parameter contract](meta/large.json). For the separate original port, [the program loader](native/program.h) instead reads the manifest, loads class bodies and expands loops. Both paths use [the PLA generator](native/pla.h) for balanced product-term logic.
2. [The native compiler](native/main.cpp) compiles classes independently on up to eight workers. It expands aggregate wiring, constructs the module tree and assigns fresh instance targets in declaration order. The 192 classes instantiate 420 modules, including an external plusarg reader. The optional JVM path runs the independent [Scala entry point](src/main/scala/Elaborate.scala) and can produce either textual FIRRTL or the same binary events using [DirectEvents.scala](src/main/scala/DirectEvents.scala).
3. Direct mode passes a fresh binary event file (`FCB1`) through a private temporary directory. It contains the top name, annotations and length-prefixed records of types, expressions, declarations and statements. The driver accepts no external event file. It writes no textual FIRRTL or MLIR assembly. [The CIRCT builder](direct/ir.h) memory-maps the events, constructs typed operations and SSA references, shares literals and dominating aggregate accesses, asks CIRCT for primitive result types and verifies the resulting MLIR. The largest modules are scheduled first.
4. [The backend](direct/main.cpp) runs the passes and split SystemVerilog exporter in the same process. [The driver](../src/cold.rs) starts Lean in parallel with CIRCT on **both** paths. Before publishing, [the linker](../src/boom.rs) derives the required proof from the emitted port width and tile count and compares it byte for byte with the checked proof. It links the cluster and records a fingerprint of the fresh input. Temporary files go away on exit.

### Pipeline options

| `--ir` | `--profile` | Behavior |
| --- | --- | --- |
| `direct` | `fast` | Specialized pass list for the fixed BOOM generator |
| `direct` | `stock` | Standard CIRCT pass list with repeated pass verification disabled, to isolate the effect of pass selection |
| `direct` | `release` | Standard CIRCT pass list with verification after each pass |
| `firrtl` | `release` | Scala comparison baseline using the standard `firtool` CLI |
| `firrtl` | `fast` | Previous text path with eight threads, source locations ignored and per-pass verification disabled |
| Either | `icarus` | Simulation RTL with initialization macros and compatible lowering settings |

The [specialized pass list](direct/pipeline.h) groups module-local transforms in parallel traversals. It leaves out work for unused constructs such as classes, domains, layers, optional instances and hierarchical metadata. It retains annotation lowering, width and reset inference, memory handling, deduplication, combinational-loop checking, canonicalization, intermodule constant propagation, dead code elimination and black-box emission. HW to SV lowering and Verilog export use the stock CIRCT APIs. In the fast hardware profile, leaf modules with single-entry memories defer early canonicalization until after constant propagation and wire removal. This avoids repeatedly traversing the many fields of one-entry fetch queues while their address and enable signals are still wires. The fast path also omits a redundant canonicalization just before dead code elimination and a connection merge after scalarization. The simulation profile retains the previous ordering and register randomization. Stock and release profiles use the standard CIRCT passes.

Fast mode compares the exact event bytes for each private module, including port signatures. Before constructing MLIR bodies it reuses a previous definition only for identical bytes, fully resolved port widths and eligible annotations. The top, external modules, analog ports and targets of annotations are excluded. Hierarchical or unrecognized annotations disable this optimization. A design with asynchronous resets is rebuilt without sharing before width and reset inference. The full CIRCT deduplication pass still runs. No module survives a build. On macOS, `cold/direct/build.sh` links jemalloc when available through `pkg-config`. Set `FC_JEMALLOC=0` and rerun that script to use the system allocator.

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
make verify-meta
make boot-hybrid
make check-cold
make check-jvm-free
make verify-native
make boot-cold
target/release/fc cold --circt-timing --out build/direct64 2>build/passes.log
```

`make bootstrap` installs or locates the pinned CIRCT release and Lean. The [SDK installer](sdk.sh) checks the SHA-256 of the matching shared libraries and headers. `make cold-tools` builds `fc`, `.tools/cold/chisel` and `.tools/cold/direct`. The compiler tools can be reused across any number of generator source edits. Every invocation of `fc cold` reads and compiles all the generator sources again. Use `--source DIR` to select another copy of the port or, in hybrid mode, the schema directory. Use `--upstream DIR` for the Scala source trees. Native builds require `--ir direct`, which is the default.

[The isolation test](../tests/jvm_free.py) copies the port, BOOM, Rocket and HardFloat sources, Scala entry point, native compiler sources, Rust project, Makefile and formal files to a temporary workspace. It uses provisioned SDK and Lean installations and the local Cargo dependency cache, builds all three tools with an empty target directory and no compiled Scala classes or migration tools, blocks Java/Scala/Native Image/firtool launchers on PATH, and checks the 64-tile RTL. Before the hybrid build, it removes the port manifest and all class files from that workspace. This is a dependency test. Timing the tool builds separately avoids counting the shared Rust driver against just one frontend.

### Optional Scala reference and measurements

Install a JDK for the reference only. The provisioner uses `JAVA_HOME` or the Java executable on PATH. [The source lock](sources.lock) and [Maven lock](maven.lock) pin the reference inputs. [The preparation script](prepare.py) compiles the macros, libraries and driver with the Chisel plugin. Run comparisons individually to avoid concurrent writes to the tool directory.

```sh
make scala-tools
make verify-config
make verify-datapath
make bench-hybrid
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
* `--from-source` includes fresh Scala source extraction and compilation into new class directories before JVM elaboration. The native compiler compiles its generator sources inside `fc cold`. Hybrid source runs also time fresh extraction of the pinned BOOM, Rocket and HardFloat sources in a separate directory. The prior migration, compiler installation, downloads, shared Rust driver compilation and independent comparisons are excluded. `--rebuild-tools` also charges compilation of the two C++ programs to the native path. It builds them concurrently, as in `make -j3 hybrid-tools`.
* The default comparison starts with prepared Scala classes and still compiles the native sources each time. The direct fast pair uses the same C++ backend and pass sequence. Stock uses the standard passes without repeated verification.
* Wall time includes generator launch, elaboration, event or FIRRTL production, CIRCT, Lean, linking, fingerprinting, publication and cleanup. Lean overlaps CIRCT, so stage times are not additive. Each report requires identical SystemVerilog and hart-ID proof digests across all cases, matching direct event digests across frontends, and a successful independent SV import. The hybrid comparison also checks that the negotiation report and second Lean proof are stable across hybrid samples. In source mode `--match-backend` adds a timed direct JVM control with fresh Scala compilation in each round. `make bench-hybrid` enables it. Otherwise the extra direct JVM check is outside the timings.

## Verification scope

`make verify-config` compares the evaluator with the actual Scala generators on 14 configurations and checks both BOOM and Rocket boundary parameters against Scala Diplomacy. It also checks three AMO widths and 16 integer ALU configurations against Scala Chisel. `make verify-meta` checks configuration edits, protocol constraints, unsupported constructs, and removal of the port manifest and all 192 class files. It also verifies decoder minimization and priority arbiters with Lean. `make verify-datapath` compares the full Chisel event stream after eight cumulative source edits against a Scala build of the same changes. Hybrid runs also require a [Lean proof](../formal/Diplomacy.lean) that the crossbar's two negotiated client source-ID intervals cannot alias after translation to the negotiated port width. [The integration](../src/diplomacy.rs) checks the identity, direction, cardinality and bounds of those edges before generating the theorem. This verifies the ID arithmetic in the graph. It leaves the RTL implementation of routing unproved.

[The integration test](../tests/direct.py) checks malformed event rejection, module sharing guards, combinational cycle detection, exact agreement with Scala before lowering, the release and fast RTL from both JVM-free frontends against standard firtool, and failure to publish if Lean rejects the proof. [Source tests](../tests/source.py) exercise edited and invalid programs. [The Scala tests](../tests/scala.cpp) vary parameters and operations.

`make verify-scala` and `make verify-hybrid-scala` compare the two BOOM classes compiled from Scala source against a fresh JVM build with the Icarus profile. [The testbench](../tests/native.sv) covers 23,360 forwarding and 3,200 RAS vectors. `PROVE=1` additionally requires Z3, `circt-opt` and `circt-translate` from a full CIRCT installation. [The equivalence test](../tests/native.py) cuts registers at their inputs and outputs, checks the state correspondence by name and width, and compares outputs and all 37 next-state values under arbitrary binary inputs and equal starting states. It excludes X/Z and power-up behavior.

Every cold build runs [Lean 4](../formal/HartId.lean) with warnings treated as errors. The theorem covers representability and uniqueness of 64 IDs in the ten-bit port. [The independent SV import](../tests/boom.py) checks all tile instances, their constant IDs, dispatch connectivity and core/CSR port widths. [The boot program](../tests/boot.sv) exercises the CSR path on an individual tile with deterministic initialization. IDs 0, 63 and 1023 reached their requested pages at cycle 69. These checks leave full ISA correctness, cache coherence and whole-SoC behavior unproved.

The Scala reference still emits 152 dynamic-index width warnings in the upstream design. They are visible in the JVM build's `elaboration.log`. The native compiler does not reproduce the Scala diagnostic pass.
