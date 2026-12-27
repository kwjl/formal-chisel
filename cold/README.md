# Fresh Large BOOM builds

## Results

The [hardware build measurements](../benchmarks/direct.json) cover 18 independent hardware builds on an Apple M4 Pro. The table gives medians of three wall-clock samples in seconds. All six configurations produced byte-identical SystemVerilog and Lean proof files. Each input format also matched across engines and rounds.

| Engine | IR and pipeline | Chisel and encoding | CIRCT | Link | Lean | Total |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| JVM | FIRRTL release | 4.743 | 9.899 | 0.008 | 0.122 | 14.943 |
| JVM | FIRRTL fast | 4.672 | 6.587 | 0.010 | 0.130 | 11.459 |
| Native | FIRRTL fast | 3.682 | 6.651 | 0.009 | 0.122 | 10.564 |
| Native | Direct stock | 3.198 | 5.222 | 0.008 | 0.121 | 8.597 |
| JVM | Direct fast | 4.335 | 4.373 | 0.009 | 0.132 | 8.851 |
| Native | Direct fast | 3.198 | 4.341 | 0.009 | 0.123 | **7.750** |

Native direct fast gave **1.93×** over the Scala release baseline, **1.36×** over native FIRRTL fast and **1.14×** over the JVM using the same direct path. The native text path was remeasured in the same run. [The previous measurements](../benchmarks/cold.json) are retained for comparison.

The binary handoff took 50,274,571 bytes compared with 88,423,457 bytes of text. In native direct fast, building and checking MLIR took 240 ms. Specializing the pass sequence reduced median pass and export time from 4.921 s to 4.009 s, a 1.23× speedup. In a [separate diagnostic profile](../benchmarks/direct-passes.txt), the first canonicalization took 834 ms, the two constant propagation passes together took 688 ms and type lowering took 543 ms.

**The 100× target was missed.** It would require a total of 149 ms. Lean alone took 123 ms, leaving roughly 26 ms for every other step. Chisel, direct construction and lowering each exceed that budget independently.

### Rebuilding from Scala sources

The [single clean sample per path](../benchmarks/direct-source.json) measured 48.02 s for JVM release and 117.86 s for direct native fast, including the hardware build and mandatory Lean check. Of the native total, preparation took 107.40 s, including 5.79 s for the C++ builder and 68.58 s for Native Image. For a one-off edit and full rebuild, Scala release finished earlier. The direct native path benefits subsequent fresh hardware builds with a prepared executable.

## Direct MLIR construction

`fc cold` defaults to native elaboration, direct MLIR and the specialized BOOM pipeline. Each invocation starts empty and produces a new `BoomCluster.sv`, `HartId.lean`, `elaboration.log` and `metrics.json`. The earlier snapshot build remains available as `fc boom`.

1. [The Scala entry point](src/main/scala/Elaborate.scala) elaborates the pinned hardware on the JVM or in a standalone native executable. In direct mode [the Chisel adapter](src/main/scala/DirectEvents.scala) converts modules to in-memory Chisel/FIRRTL AST nodes. Eight workers encode module bodies independently. Ordered writes keep declaration order deterministic.
2. The two processes exchange a temporary binary file in a private directory. It contains a version tag (`FCB1`), top name, annotation JSON and length-prefixed records of types, expressions, declarations and statements. No textual FIRRTL or MLIR assembly is written or parsed. The format is internal to this pair of tools. It is neither MLIR bytecode nor an accepted `fc` input. Its only producer is the current elaboration.
3. [The C++ builder](direct/ir.h) memory-maps the records, builds the circuit and module signatures, and schedules the largest bodies first across the MLIR thread pool. It constructs typed CIRCT operations and SSA references, shares literals and static bundle/vector accesses at dominating definitions and asks CIRCT to infer primitive result types. It imports the annotation JSON through CIRCT and verifies the complete module before lowering.
4. [The compiler](direct/main.cpp) runs the passes and split SystemVerilog exporter in the same process as the builder. [The Rust driver](../src/cold.rs) links the cluster, requires the Lean check to succeed, fingerprints the fresh input and removes the temporary files. Direct mode requires the matching shared CIRCT libraries. It does not launch Java or `firtool` when using the native generator.

### Pipeline options

| `--ir` | `--profile` | Behavior |
| --- | --- | --- |
| `direct` | `fast` | Specialized pass list for the fixed BOOM generator |
| `direct` | `stock` | Standard CIRCT pass list with repeated pass verification disabled, to isolate the effect of pass selection |
| `direct` | `release` | Standard CIRCT pass list with verification after each pass |
| `firrtl` | `release` | Scala comparison baseline using the standard `firtool` CLI |
| `firrtl` | `fast` | Previous text path with eight threads, source locations ignored and per-pass verification disabled |
| Either | `icarus` | Simulation RTL with initialization macros and compatible lowering settings |

The [specialized pass list](direct/pipeline.h) groups module-local transforms in parallel traversals. It leaves out work for unused constructs such as classes, domains, layers, optional instances and hierarchical metadata. It retains annotation lowering, width and reset inference, memory handling, deduplication, combinational-loop checking, canonicalization, intermodule constant propagation, dead code elimination and black-box emission. HW to SV lowering and Verilog export use the stock CIRCT APIs. The direct simulation profile uses this same specialized sequence with randomization enabled.

This adapter is specific to the pinned generator. It supports its inline black boxes, inlining directives and preservation annotations. It omits unrelated Chisel metadata. Recheck the event encoding, annotation filter and pass list if the design changes. The encoder rejects unsupported AST nodes. Use the release profile when validating new pass sequences. The fast pipeline checks the initial MLIR and skips repeated verification after each pass. Lean is mandatory for every profile.

## Workload

Both executables use [the same Scala main](src/main/scala/Elaborate.scala) and the same pinned upstream libraries. It constructs [WithNLargeBooms(64)](https://github.com/riscv-boom/riscv-boom/blob/cf8e6d7ac36bd252ccc2a41767588634228da73b/src/main/scala/v4/common/config-mixins.scala) and checks for tile IDs 0–63. Each Large BOOM v4 tile has fetch width 8, decode width 3, a 96-entry ROB and four issue queues with widths 2, 1, 3 and 1. The memory beat is 128 bits. The hart ID path is ten bits wide.

The tiles are homogeneous. Both cases elaborate **one** representative tile using a Diplomacy boundary that specifies external memory, interrupts and the reset vector. CIRCT compiles that module once per build. The same [Rust linker](../src/boom.rs) instantiates it 64 times using an SV generate loop. The top has separate TileLink ports and a common clock and reset. This workload excludes shared fabric, platform peripherals and a Chipyard test harness. A comparison with a JVM elaboration of 64 independent generators or a complete SoC would measure different work.

The source pin includes [the upstream issue-unit connection fix](https://github.com/riscv-boom/riscv-boom/commit/383f241cfe3f75d07f327ce37377e6ba66b5aa76) and [the upstream switch back to collapsing queues](https://github.com/riscv-boom/riscv-boom/commit/cf8e6d7ac36bd252ccc2a41767588634228da73b). During bring-up the intermediate matrix-queue revision elaborated with the third dispatch lane tied low and stalled the boot program. The SV test now rejects that tie-off.

## Reproducing the comparison

Run at the repository root with [the prerequisites](../README.md#build-and-check) and a C++20 compiler. The measured machine is an Apple M4 Pro with 48 GB RAM. The download scripts also have Linux x86-64 pins, untested here. Allow room for a 16 GB Native Image builder heap and up to 10 GB for the elaborator. Run the benchmarks individually and avoid concurrent builds in the same tool directory.

```sh
make bootstrap
make cold-tools
make check-cold
make verify-direct
make boot-cold
make bench-cold
make bench-cold-source
```

`make cold-tools` provisions the [matching CIRCT SDK](sdk.sh), compiles [the builder](direct/build.sh), and runs [generator preparation](prepare.py). SHA-256 locks pin the [upstream sources](sources.lock) and [Maven artifacts](maven.lock). Scala classes are compiled into fresh directories. GraalVM CE 21.0.2 then builds `.tools/cold/elaborate` with `--no-fallback -O3 -march=native`. This step requires a JDK and targets the build CPU. The [metadata](metadata) records reflection and resource names, including the upstream plusarg reader. No hardware is elaborated during preparation. Rerun `make cold-tools` after changing Scala, locks or metadata. `make direct-tools` alone rebuilds the C++ side.

For individual runs, choose an engine, intermediate representation and pipeline independently. The JVM defaults to `--ir firrtl`. To profile CIRCT passes, redirect standard error.

```sh
target/release/fc cold --frontend jvm --ir firrtl --profile release --out build/jvm
target/release/fc cold --frontend native --ir firrtl --profile fast --out build/native-text
target/release/fc cold --ir direct --profile stock --out build/stock
target/release/fc cold --ir direct --profile fast --out build/direct64 --circt-timing 2>build/passes.log
```

### Timing protocol

* `make bench-cold` starts with compiled generators. [The runner](bench.py) rotates six cases across three rounds. Each sample starts new processes and an empty directory, with no warmup and OS file caches retained.
* `make bench-cold-source` compares Scala release with direct native fast. It includes fresh extraction, Scala compilation and the hardware build. Native additionally pays for C++ compilation and Native Image. This is one sample per case. Use `python3 cold/bench.py --from-source --runs 3 --json build/cold/source.json` for more repetitions.
* Both timings include launch, elaboration, encoding, CIRCT, linking, Lean, input fingerprinting, file publication and cleanup. They exclude tool downloads, Cargo, external output comparisons, SV re-import, simulation and physical synthesis. The direct `mlir_ms` and `passes_ms` are components of `circt_ms`. Independent stage medians need not sum to median wall time.
* The comparison requires identical BLAKE3 digests and byte counts within each input representation and identical SHA-256 hashes of the linked SystemVerilog and Lean proof across **all** cases. Each report includes flags, tool versions, revisions, per-sample timings and medians. Local reports go to `build/cold/timings.json` and `build/cold/source.json`.

## Verification

Run `make verify-direct` to compare both direct profiles (`fast` and `release`) against a new JVM release build. [The integration test](../tests/direct.py) also checks that the C++ tool rejects malformed records and that a rejecting Lean checker blocks publication. The regular benchmark additionally exercises `stock`.

Every `fc cold` invocation runs Lean 4 with warnings treated as errors before publishing the requested RTL. [HartId.lean](../formal/HartId.lean) proves that the index fits and that distinct indices map to distinct bit vectors. The generated theorem specializes the result to the actual ID width and tile count. The separate CIRCT SV import checks the 64 instances, their constants and the core and CSR port widths. [The boot program](../tests/boot.sv) exercises the CSR path on one tile with IDs 0, 63 and 1023 in separate simulations. It uses the `icarus` profile with deterministic initialization. Neither the proof nor the simulation establishes full ISA correctness, coherence or equivalence to a complete Chipyard system.

The measured design passed all three simulations, reaching the requested page at cycle 69. Chisel emitted 152 dynamic-index width warnings in the upstream design (one W002, two W003 and 149 W004). The unresolved warnings are retained in `elaboration.log`.
