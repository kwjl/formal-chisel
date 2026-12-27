# Formal Chisel

Build RISC-V SystemVerilog through CIRCT. The Rust binary `fc` has four paths.

| Command | Hardware | Configuration |
| --- | --- | --- |
| `fc cold` | Fresh elaboration of [Scala Chisel Large BOOM v4](cold/src/main/scala/Elaborate.scala) from a native executable or the JVM | Fixed 64-tile benchmark with mandatory Lean 4 verification |
| `fc boom` | Berkeley Large BOOM v4 from a pinned Chisel FIRRTL snapshot | 1–1024 identical tiles, each with a distinct hart ID and its own TileLink port |
| `fc build` | An original speculative RV64 integer core written in the [embedded Rust HDL](src/dsl/mod.rs) | 1–1024 harts, power-of-two ROB depth 4–256, issue width 1–8 bounded by depth |
| `fc lower` | Existing self-contained FIRRTL, including the original Chipyard test harness | FIRRTL and optional annotation files supplied by the caller |

All three cluster paths compile one hardware definition and instantiate it across all harts. **The clusters require an external memory system.** They expose independent interfaces and omit a shared coherent fabric and platform peripherals. `fc boom` and `fc build` can reuse a compiled tile across count changes. `fc cold` always elaborates and lowers from scratch.

## Cold builds of 64 Large BOOM tiles

**Fresh native builds took 7.75 s**, a 1.93× speedup over Scala/JVM release and 1.36× over the earlier JVM-free path. The 100× target would require 149 ms. Constructing and verifying MLIR alone took 240 ms, followed by 4.01 s for CIRCT passes and export.

[The 18-run comparison](benchmarks/direct.json) used the same 64-tile configuration on an Apple M4 Pro. Each measurement included Lean 4. All six variants matched on SystemVerilog and Lean proof bytes.

| Median of three fresh builds | Scala/JVM | Native |
| --- | ---: | ---: |
| Text FIRRTL, release settings | 14.94 s | — |
| Text FIRRTL, tuned settings | 11.46 s | 10.56 s |
| Direct MLIR, stock passes | — | 8.60 s |
| Direct MLIR, specialized passes | 8.85 s | **7.75 s** |

[Rebuilding the generators from source](benchmarks/direct-source.json) took **117.86 s** through SystemVerilog and Lean on the native path, compared with **48.02 s** for Scala release. These are single runs with provisioned dependencies. Native Image accounted for 68.58 s of the native build.

`make cold-tools` uses a JDK to compile the pinned Scala sources into a standalone native generator. It also builds a C++20 compiler against the matching CIRCT SDK. Subsequent native hardware builds run without Java or the `firtool` executable. Chisel emits typed binary events into a private temporary directory, and [the native builder](cold/direct/ir.h) constructs MLIR in memory. The [specialized pipeline](cold/direct/pipeline.h) emits SystemVerilog. No textual FIRRTL or MLIR assembly is produced on this path.

```sh
make bootstrap                     # CIRCT and Lean
make cold-tools                    # provision the JDK and CIRCT SDK, compile both generators and the C++ builder
make check-cold                    # native build and SV elaboration check for all 64 tiles
make verify-direct                 # compare with Scala, check bad inputs and rejection of failing proofs
make boot-cold                     # single-tile instruction tests in Icarus
make bench-cold                    # compare six configurations over three rounds
make bench-cold-source             # clean generator builds, Scala release and direct native
```

Native RTL is written to `build/cold64/BoomCluster.sv`. Use `target/release/fc cold --ir firrtl` for the earlier text path and `--circt-timing` to profile the passes. The [benchmark protocol](cold/README.md) documents the exact workload, verification scope, source revisions and pipeline choices.

## Build and check

Use a recent stable Rust toolchain with Cargo, a C compiler, Make, Python 3, curl, tar, zstd and Icarus Verilog with `vvp`. This workspace was tested on Apple silicon with Rust 1.99.1 and Icarus 13.0.

```sh
make bootstrap                     # optional local CIRCT 1.166.1 and Lean 4.19.0
make check-boom CORES=64           # real BOOM tiles, ID proof and SV elaboration check
make boot-boom                     # execute a small program on the real tile in Icarus
make verify                        # Rust, Lean and differential RTL tests of the native design
make large CORES=64 ROB=256 ISSUE=8
make example                       # a small, independently editable proof example
```

[Bootstrap](scripts/bootstrap.sh) uses pinned release checksums on macOS arm64 and Linux x86-64. It reuses matching tools or installs under `.tools/`. Set `FIRTOOL`, `LEAN`, `CIRCT_VERILOG`, `IVERILOG` and `VVP` to override discovery. The BOOM elaboration check needs `circt-verilog` from the CIRCT release. On a fresh machine, Cargo also needs its locked dependencies. Run commands from this directory.

The `boom` and `harness` snapshot targets download the [pinned benchmark](https://github.com/opencompl/circt-sfc-experiments/tree/4a0d6d3b84346255214e856e8c8291d5389b11ce/chipyard_tars) on first use. For an offline archive, run `python3 scripts/prepare_boom.py --archive /path/to/LargeBoomV4Config.tar.gz`. The checksum must match. Downloaded and derived third-party files stay under ignored build directories. Review the benchmark, [upstream BOOM](https://github.com/riscv-boom/riscv-boom) and Chipyard component licenses before redistribution.

## Use the binary directly

```sh
cargo build --locked --release
python3 scripts/prepare_boom.py
target/release/fc boom --cores 64 --verify
target/release/fc boom --cores 32 --out build/boom32
target/release/fc build --cores 4 --rob 64 --issue 4 --out build/four --verify
python3 tests/sim.py --sv build/four/Cluster.sv --cores 4 --issue 4
target/release/fc lower build/inputs/LargeBoomV4Config.fir --chipyard
```

`fc boom` writes `build/boom/BoomCluster.sv` and `HartId.lean`. In `BoomCluster`, `clock` and `reset` are shared. The leftmost packed dimension of each remaining port selects the hart. Drive each `auto_reset_vector_in[h]`, interrupt inputs and the five TileLink channels under `auto_buffer_out_*[h]`. The tile ID is the constant index `h`. TileLink source IDs are local to each port. An integrating fabric must route responses back to the originating port. The snapshot has disabled trace outputs.

[The importer](scripts/prepare_boom.py) checks both archive and source SHA-256, keeps the original harness and separately extracts the modules reachable from `BoomTile`. It retains black boxes, inlining, deduplication and preservation directives, drops Chisel enum/decode metadata, makes the tile reset explicitly synchronous and widens the dedicated one-bit ID path to ten bits through `CSRFile`. The tile microarchitecture remains fixed by the snapshot. For a different upstream BOOM microarchitecture, supply a new Chisel elaboration. `fc boom custom.fir` expects a standalone public `BoomTile` with flat CIRCT ports, scalar clock/reset, `auto_hartid_in` and a Verilog-only file list. It rejects counts that exceed the port width.

`fc lower design.fir --annotation design.anno.json` prints a content-addressed directory containing `filelist.f`, split RTL and any embedded collateral. Use that directory as the working directory for the file list. `--chipyard` explicitly disables optional layers and ignores unknown annotations. The full benchmark needs this flag for Chisel metadata. Review it before use with other designs. Use self-contained inputs with inline black boxes. External dependencies and arbitrary Scala source elaboration are outside the cache contract. Creating new upstream Scala/Chisel elaborations still requires the upstream build toolchain.

## What Lean checks

The [counter example](examples/counter.rs) shows the HDL in isolation. `Module` checks widths, owners, slicing and single-driver rules during elaboration. Operations share a graph of fixed-width expressions. Addition, subtraction and left shifts wrap to the left operand width. `next` returns the actual register driver including synchronous zero reset.

```rust
let next = m.next(count, m.add(count, m.zext(tick, 8)));
m.prove("monotone", m.or(m.reset(), m.not(m.lt(next, count))), &[]);
```

`prove` emits both a clocked FIRRTL assertion and a Lean `BitVec` theorem for the same predicate. The last argument lists cut points. Lean treats each such expression as an arbitrary input. `bv_decide` checks all assignments to that local cone of logic. `--verify` always runs Lean with warnings treated as errors before publishing the requested output. Without it, the tool emits the proof files and skips checking them.

* **Native core** — `Properties.lean` covers ROB occupancy and pointer induction, safe push/pop, memory transfer at retirement, no effects at a fault, control-flow recovery, decode side effects, one-hot issue, disjoint grants and the binary tag encoder. The eight-lane configuration emits 27 theorems. [Rob.lean](formal/Rob.lean) separately proves that an abstract circular store refines an ordered list over all finite legal traces, including wraps, simultaneous push/pop, and flushes.
* **BOOM** — [HartId.lean](formal/HartId.lean) specializes a proof that indices fit and remain distinct at the emitted ID width. [The SV check](tests/boom.py) elaborates the synthesized interface with CIRCT and verifies each constant in the resulting Moore IR as well as the ID widths at the core and CSR boundaries.
* **Limits** — These proofs leave the elaborator, the FIRRTL and Lean translations, and CIRCT in the trusted toolchain. They do not establish RTL equivalence, the entire ISA, forward progress, memory coherence, or internal correctness of the upstream BOOM design.

## Execution tests and interfaces

[The BOOM boot test](tests/boot.sv) executes a five-instruction sequence starting at `0x80000000`. A small TileLink responder serves instruction-cache lines. The program reads `mhartid` and jumps to `0x80001000 + (mhartid << 12)`. The test checks the resulting fetch for IDs 0, 63 and 1023 in separate single-tile simulations. `--icarus` selects a separate CIRCT lowering profile. The test enables its initialization macros with a deterministic zero pattern. The normal build omits simulator randomization logic.

The [native design](src/core.rs) follows the [BOOM reorder buffer principle](https://docs.boom-core.org/en/latest/sections/reorder-buffer.html) with an original, simpler organization. It dispatches and retires at most one instruction per cycle. Multiple ready operations can issue together. ROB slots also hold operand values, producer tags and results. Broadcasts wake waiting consumers. A fall-through prediction is repaired at retirement by flushing younger entries. Loads and stores reach the external port only at the head.

The [decoder](src/isa.rs) supports an [RV64I](https://docs.riscv.org/reference/isa/unpriv/rv64.html) subset including integer and word operations, branches, jumps, integer loads and stores, LUI, AUIPC and FENCE. FENCE needs no extra operation on the serialized memory port. Unsupported instructions including SYSTEM, misaligned data accesses and misaligned taken control transfers stop the hart with a sticky trap. There is no privileged execution, M/A/F/D/C support or cache hierarchy in this core.

`Cluster` has common `clock` and active-high synchronous `reset`. Each hart uses a flat prefix such as `h0_`. Transfers are sampled on rising edges.

| Ports after prefix | Contract |
| --- | --- |
| `pc`, `insn`, `insn_valid`, `insn_ready` | Drive the 32-bit instruction at the current PC, starting at zero. Accept when both handshake bits are high. Discard stale fetch data on redirect. |
| `mem_valid`, `mem_ready`, `mem_write`, `mem_addr`, `mem_size`, `mem_wdata`, `mem_rdata` | Byte address, log2 byte count and right-justified low bytes. Supply load data on the ready edge. Apply stores only on a handshake. |
| `commit_valid`, `commit_pc`, `commit_insn`, `commit_rd`, `commit_data` | Architectural retirement. Ignore data when rd is zero. |
| `issue_valid`, `issue_pc`, `trap` | Per-lane issue trace with lane zero in the low bits, plus a fault indicator held until reset. |

[The differential tests](tests/sim.py) compare retirements and memory effects against a sequential interpreter. They include delayed loads, younger independent issue, concurrent wakeup, register hazards, wrong-path stores, circular wrap, backpressure and fault handling.

## Incremental build performance

Local wall-clock medians on an Apple M4 Pro using the release binary. The cold runs start with an empty compiler cache. Each column times a separate CLI invocation including process launch. Unchanged and count-change runs reuse a previously compiled core. Count changes alternate 64 and 32. The last column includes a fresh Lean run on a cache hit.

| Design | Cold | Unchanged | Cold / unchanged | Changed count | Unchanged with Lean |
| --- | ---: | ---: | ---: | ---: | ---: |
| [64 Large BOOM v4 tiles](benchmarks/boom.json) | 9.540 s | 30.05 ms | 317× | 34.22 ms | 152.83 ms |
| [Original Large BOOM harness](benchmarks/harness.json) | 10.708 s | 31.85 ms | 336× | — | — |
| [64 native harts, ROB 256, issue 8](benchmarks/native.json) | 2.521 s | 8.61 ms | 293× | 10.07 ms | 2.878 s |

Reproduce with `make bench` and `make bench-boom`. [The incremental benchmark](scripts/bench.py) uses three cold runs, seven unchanged runs, seven relinks where applicable and three proof reruns. It checks cache state and compares RTL bytes outside the timed subprocess. The three cold and seven warm measurements exclude proof execution, tool installation, Cargo compilation, snapshot preparation, upstream Chisel elaboration, simulation and synthesis. **The 317× result compares a BOOM snapshot cache miss to a cache hit.** The [fresh Scala versus native comparison](cold/README.md) uses separate measurements.

The cache fingerprints the compiler executable, flags, inputs and annotations, or the generator binary and native core parameters. It checks the BLAKE3 digest of every output on reuse. Unchanged files keep their modification times. Use `fc build --fresh` to bypass the native cache, `--cache` for a different cluster cache, or a new `--out` for an independent `fc lower` run. Avoid modifying inputs during a build and use separate output directories for concurrent configurations.
