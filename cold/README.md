# Fresh Large BOOM builds

## Results

The [cold hardware benchmark](../benchmarks/cold.json) measured the following medians in seconds across three fresh invocations per case. All nine runs produced matching FIRRTL, SystemVerilog and proof fingerprints.

| Engine and profile | Chisel | CIRCT | Link | Lean 4 | Total wall time |
| --- | ---: | ---: | ---: | ---: | ---: |
| JVM release | 4.632 | 9.834 | 0.009 | 0.125 | 14.736 |
| JVM fast | 4.588 | 6.512 | 0.009 | 0.128 | 11.236 |
| Native fast | 3.669 | 6.382 | 0.008 | 0.119 | 10.262 |

With identical CIRCT flags the native executable sped up elaboration by 1.25× and the whole build by 1.095×. Tuning CIRCT on the JVM gave a 1.31× whole-build speedup. Combined, the changes gave **1.44×** against JVM release.

The **100× target was missed**. The release baseline allows 147 ms for the entire native build at that target. Even eliminating elaboration would leave 6.38 seconds of CIRCT work at the measured median. In a [separate pass profile](../benchmarks/cold-passes.txt), FIRRTL parsing took 1.16 s, canonicalization took 1.03 s and intermodule constant propagation took 0.67 s. This diagnostic run used local binaries with `PATH` and `JAVA_HOME` set to a nonexistent directory. Its output hashes matched the benchmarks.

The [clean source comparison](../benchmarks/cold-source.json) includes generator compilation. Its single samples took 46.87 s for JVM release, 43.97 s for JVM fast and **119.10 s for native fast**. Native Image alone took 73.79 s. This makes the JVM a faster choice for a one-off build after changing the generator. The native executable is useful for recurring hardware builds on JVM-free machines. The source comparison produced the same fingerprints as the hardware-only runs.

## Workload

Both executables use [the same Scala main](src/main/scala/Elaborate.scala) and the same pinned upstream libraries. It constructs [WithNLargeBooms(64)](https://github.com/riscv-boom/riscv-boom/blob/cf8e6d7ac36bd252ccc2a41767588634228da73b/src/main/scala/v4/common/config-mixins.scala) and checks for tile IDs 0–63. Each Large BOOM v4 tile has fetch width 8, decode width 3, a 96-entry ROB and four issue queues with widths 2, 1, 3 and 1. The memory beat is 128 bits. The hart ID path is ten bits wide.

The tiles are homogeneous. Both cases elaborate **one** representative tile using a Diplomacy boundary that specifies external memory, interrupts and the reset vector. CIRCT compiles that module once per build. The same [Rust linker](../src/boom.rs) instantiates it 64 times using an SV generate loop. The top has separate TileLink ports and a common clock and reset. This workload excludes shared fabric, platform peripherals and a Chipyard test harness. A comparison with a JVM elaboration of 64 independent generators or a complete SoC would measure different work.

The source pin includes [the upstream issue-unit connection fix](https://github.com/riscv-boom/riscv-boom/commit/383f241cfe3f75d07f327ce37377e6ba66b5aa76) and [the upstream switch back to collapsing queues](https://github.com/riscv-boom/riscv-boom/commit/cf8e6d7ac36bd252ccc2a41767588634228da73b). During bring-up the intermediate matrix-queue revision elaborated with the third dispatch lane tied low and stalled the boot program. The SV test now rejects that tie-off.

## Reproducing the comparison

Run commands at the repository root. Use the [prerequisites](../README.md#build-and-check) plus a C toolchain suitable for GraalVM Native Image. The measured host is an Apple M4 Pro with 48 GB RAM. The download scripts also have Linux x86-64 pins, untested here. Allow room for a 16 GB image-builder heap and up to 10 GB for an elaborator. Do not overlap builds or benchmarks using the same installation.

```sh
make bootstrap
make cold-tools
target/release/fc cold --frontend jvm    --profile release --out build/jvm-release
target/release/fc cold --frontend jvm    --profile fast    --out build/jvm-fast
target/release/fc cold --frontend native --profile fast    --out build/cold64
target/release/fc cold --circt-timing --out build/profile 2>build/passes.log
make check-cold
make boot-cold
make bench-cold
make bench-cold-source
```

[Preparation](prepare.py) checks SHA-256 against the [source](sources.lock) and [Maven](maven.lock) locks, unpacks fresh source trees, and compiles Rocket Chip macros, libraries and the driver into fresh directories. GraalVM CE 21.0.2 then compiles those Scala classes to `.tools/cold/elaborate` with `--no-fallback -O3 -march=native`. This executable targets the build CPU. The [reflection and resource metadata](metadata) contains names needed by Native Image, including the upstream plusarg reader resource. Preparation performs no hardware elaboration. Rebuild with `make cold-tools` after editing the Scala driver, metadata or lockfiles. The benchmark checks that the prepared generators match its source inputs.

After setup the native path invokes the standalone generator, `firtool` and `lean`. It needs neither Java nor a classpath at runtime. The JVM comparison uses the same JDK and compiled classes. The [driver](../src/cold.rs) starts each elaboration in an empty temporary directory. It writes a new FIRRTL file there, lowers it to split SystemVerilog, checks the Lean proof and publishes the linked RTL. The temporary FIRRTL and split RTL disappear on exit. The snapshot importer and compiler cache are outside this path.

## What the measurements cover

* `make bench-cold` starts with compiled generators and times fresh hardware builds. [The runner](bench.py) rotates case order over three rounds. It starts a fresh process and empty output directory for every sample with no warmup. It retains OS file caches.
* `make bench-cold-source` starts with provisioned tools and downloads. It times fresh extraction, Scala compilation and the same hardware build. The native case additionally builds the executable from scratch. This is a **single sample per case**. Use `python3 cold/bench.py --from-source --runs 3 --json build/cold/source.json` to repeat it. The preparation step invokes a JDK even for the native case.
* Elapsed time includes process launch and exit, Chisel elaboration and serialization, CIRCT, linking, Lean, FIRRTL fingerprinting, file publication and cleanup. The independent stage medians need not sum to median wall time. Tool downloads, Cargo builds, output comparison, the extra SV check, simulation and physical synthesis are excluded. Reports go to `build/cold/timings.json` and `build/cold/source.json`.
* Both profiles retain CIRCT release optimizations and disable random initialization. `fast` uses eight threads, discards input source locations and skips repeated per-pass IR verification with `--verify-each=false`. Use `--profile release` for normal compiler checks. Compare JVM fast to native fast to isolate the execution engines with the same CIRCT settings. The native process uses a 6 GB initial heap and a 3 GB young generation to reduce collection overhead. Both processes have a 10 GB heap limit.
* The runner requires identical FIRRTL sizes and BLAKE3 digests, identical SHA-256 hashes of the SystemVerilog and proof, and success from [the SV check](../tests/boom.py). It rejects any missing stage or mismatched artifact. This guards this specific configuration. The Scala driver serializes the inline black boxes, inlining and preservation annotations needed here and omits unrelated metadata. Validate any new design before reusing this filter.

## Verification

Every `fc cold` invocation runs Lean 4 with warnings treated as errors before publishing the requested RTL. [HartId.lean](../formal/HartId.lean) proves that the index fits and that distinct indices map to distinct bit vectors. The generated theorem specializes the result to the actual ID width and tile count. The separate CIRCT SV import checks the 64 instances, their constants and the core and CSR port widths. [The boot program](../tests/boot.sv) exercises the CSR path on one tile with IDs 0, 63 and 1023 in separate simulations. It uses the `icarus` profile with deterministic initialization. Neither the proof nor the simulation establishes full ISA correctness, coherence or equivalence to a complete Chipyard system.

The measured design passed all three simulations, reaching the requested page at cycle 69. Chisel emitted 152 dynamic-index width warnings in the upstream design (one W002, two W003 and 149 W004). Each build retains these in `elaboration.log` alongside `BoomCluster.sv`, `HartId.lean` and `metrics.json`. The tests leave those warnings unresolved.
