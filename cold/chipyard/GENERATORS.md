# Formal Chisel generator guide

A generator describes how to build hardware. A product fixes one set of inputs
and contains the resulting SystemVerilog. Recompile the generator after changing
its Scala definitions. Reuse it across products when only the parameters,
hart composition, cache capacity, device address or port ordering change.

The reusable workflow supports two entry points.

| Entry point | What the generator contains | What the product chooses |
| --- | --- | --- |
| A supported Chisel class | Parsed declarations for user Scala files, including child constructors, traits and methods | Integer constructor arguments, inherited values and optional port-width contracts |
| `ChipyardSystem` | The pinned Large BOOM v4 and Big Rocket generators, boundary adapters, a Scala fabric, compiled platform modules and optional Chisel peripheral | CDE mixins or groups of harts, RAM size, shared cache capacity, TileLink port order and peripheral binding |

The second entry point builds the repository's [native platform](NATIVE.md)
with top module **`NativeSystem`**. It uses Chipyard-compatible CPU generators
and its own manager, devices and AXI bridge. Stock ChipyardSystem, its
inclusive LLC, debug, clocking, pads and harness have a different integration.
The existing 16 [native system builds](NATIVE.md#native-generator-coverage)
remain available separately. The base archive covers Rocket and BOOM v4.
Use [CPU adapters](CPU_ADAPTERS.md) to include Ibex, CVA6, public or
proprietary RTL and compiled Chisel modules. Register a blocking word,
coherent TileLink-C or nonblocking 64-bit AXI4 master. The shared
TileLink manager overlaps independent lines and routes tagged responses
from AXI RAM. The CVA6 preset keeps its write-through D-cache enabled
and participates in system-wide AMOs and LR/SC.

## First build

Use a Rust toolchain, C++20 compiler, Python 3.11 or later, Make, the pinned
CIRCT SDK and Lean 4. The provisioner fetches source archives and tool packages.
The native compiler and product runs require no JDK, Scala compiler, sbt or
GraalVM. From the repository root run

```sh
make bootstrap
make hybrid-tools
fc=target/release/fc
```

`make generators` builds the five example archives in `build/generators/`.
`make generator-products` also elaborates all eight
[example specifications](../../examples/products). These convenience targets
recompile the examples. For a product change alone use `fc elaborate`.

### One Chisel module, two products

[RotatingXor](../../examples/RotatingXor.scala) builds lanes with
`Seq.tabulate`, then reduces them through a closure. Each
[Lane](../../examples/Lane.scala) inherits its rotate function.

```sh
"$fc" compile-generator --top RotatingXor \
  --sources examples/RotatingXor.scala examples/Lane.scala \
  --output build/generators/rotate.fcgen
"$fc" inspect-generator build/generators/rotate.fcgen
"$fc" elaborate build/generators/rotate.fcgen --spec examples/products/xor-small.yaml
"$fc" elaborate build/generators/rotate.fcgen --spec examples/products/xor-wide.json
```

The first product has three 12-bit inputs and the second has five 20-bit
inputs. Open `build/products/xor_small/RotatingXor.sv` and
`build/products/xor_wide/RotatingXor.sv`. Both have a fresh hierarchy and a
separate checked interface. To create another product, change the following
values and save a new spec.

```yaml
module:
  name: xor_small
  parameters:
    n: 3
    width: 12
  portWidths:
    io_in_2: 12
    io_out: 12
```

* `--sources` accepts Scala files or directories searched recursively.
  Supply all constructors and utility dependencies in the supported subset.
  The [queue and arbiter example](../meta/README.md#compile-once-and-elaborate-multiple-specifications)
  shows how to include the upstream Chisel utility sources.
* `inspect-generator` validates the archive and displays constructor names,
  types and unevaluated defaults. The signature omits inherited inputs.
  A class can parse successfully and encounter unsupported operations when
  an instantiation first executes a branch.
* `parameters` is optional. Values are signed 32-bit integers. Keys use
  constructor names or inherited paths such as `tileParams.btb.get.nEntries`.
  Supply inherited values only when they are used. An unknown parameter,
  a failed Scala `require` or a missing required binding fails the product.
* `portWidths` is optional. Keys name flattened top-level SystemVerilog
  ports. A missing port or incorrect expected width blocks publication.
  `ports.json` lists the observed directions and widths. The interface
  extractor accepts the flat scalar and packed integer ports emitted by
  the direct exporter.

### Unchanged upstream BOOM module

BOOM's return-address stack inherits `nRasEntries` and `vaddrBitsExtended`.
Those values come from the enclosing design in Scala. The standalone
generator takes them from the product instead. Its explicit constructor
signature is empty because it only takes an implicit parameter object.

```sh
"$fc" compile-generator --top BoomRAS \
  --sources .tools/upstream/boom/src/main/scala/v4/ifu/bpd/ras.scala \
  --output build/generators/ras.fcgen
"$fc" elaborate build/generators/ras.fcgen --spec examples/products/ras16.yaml
"$fc" elaborate build/generators/ras.fcgen --spec examples/products/ras32.yaml
```

Both products use 40-bit addresses. Changing the stack from 16 to 32
entries doubles the register count and grows the read and write indices
from four to five bits. Each spec includes width contracts checked by
Lean. Changing a standalone module here leaves the full tile unchanged.

### One system generator, three products

```sh
"$fc" compile-generator --top ChipyardSystem --sources .tools/upstream \
  --output build/generators/chipyard.fcgen
"$fc" inspect-generator build/generators/chipyard.fcgen
"$fc" elaborate build/generators/chipyard.fcgen --spec examples/products/rocket.json
"$fc" elaborate build/generators/chipyard.fcgen --spec examples/products/mixed.yaml
"$fc" elaborate build/generators/chipyard.fcgen --spec examples/products/boom64.yaml \
  --emit systemverilog --verify lean4
```

The system input is one upstream root with the
[required layout](../native/LIBRARY.md#what-compilation-preserves). A checkout
with a `generators/` directory is resolved beneath that directory. The compiler
also recognizes `berkeley-hardfloat` and `rocket-chip/hardfloat` in place of
`hardfloat`. If the tree lacks `chisel/src/chisel3`, compilation uses the
pinned Chisel utilities from `.tools/upstream`. The reproducible input is the
source set prepared by `make upstream-sources`. Other revisions can require
frontend changes.

| Example | Global hart IDs | Main memory | Shared cache | Crossbar ports in order |
| --- | --- | ---: | ---: | --- |
| [rocket.json](../../examples/products/rocket.json) | Big Rocket 0–1 | 512 MiB | 32 KiB | 0, 1 |
| [mixed.yaml](../../examples/products/mixed.yaml) | Big Rocket 0–1, Large BOOM 2 | 64 MiB | 8 KiB | 2, 0, 1 |
| [boom64.yaml](../../examples/products/boom64.yaml) | Large BOOM 0–63 | 256 MiB | 16 KiB | 0 through 63 |

```yaml
system:
  name: mixed
  config: new WithNLargeBooms(1) ++ new WithNBigCores(2)
  memory:
    size: 64MiB
  cache:
    shared: 8KiB
  interconnect:
    protocol: TileLink
    portOrder: [2, 0, 1]
```

The following `cores` block can replace that `config` line. Both forms
resolve the same CDE configuration.

```yaml
  cores:
    - generator: BigRocket
      count: 2
    - generator: LargeBoom
      count: 1
```

| Field | Contract |
| --- | --- |
| `system.cores` | Groups in ascending hart-ID order. Each `count` defaults to one. Total 1–64. |
| `system.config` | Alternative to `cores`. Join `new WithNLargeBooms(n)`, `new WithNBigCores(n)` or `new WithNAdapterCores("Name", n)` with `++`. The rightmost mixin gets the lowest IDs. |
| `system.axiDepths` | Queue capacity by selected AXI4 CPU family. Choose 2, 4, 8 or 16 independently of the CPU's AXI ID width. |
| `system.adapterParameters` | Numeric bindings by selected [compiled CPU family](CPU_ADAPTERS.md#bind-a-specification). All harts in that family share the specialization. |
| `memory.size` | Power of two from 1 MiB to 1 GiB. Default 256 MiB, base `0x80000000`. |
| `cache.shared` | Power of two from 256 B to 64 KiB. Default 16 KiB. Native direct-mapped write-through cache with 16-byte sectors. |
| `interconnect.protocol` | TileLink. The coherent data bus is 128 bits. |
| `interconnect.transactions` | Shared line contexts and external RAM IDs. Choose 4, 8 (default) or 16. One context is reserved for C-channel traffic. |
| `interconnect.portOrder` | Permutation of the global hart IDs. Entry zero names the hart on crossbar input zero. Defaults to ascending IDs. |
| `peripheral` | Optional attached Chisel module described below. Omit to leave the slot absent. |

Sizes accept integer bytes or a number followed by `B`, `KiB`, `MiB` or
`GiB`. Choose exactly one of `cores` and `config`. The system translates
`cores` into mixins and resolves the complete chain through the native CDE
evaluator. It supplies ten-bit hart IDs, 16-byte beats, 64-byte cache blocks,
disabled TileLink monitors and BaseSubsystemConfig. Inspect `cde.json` for the
expression, tile parameters and IDs. The CDE attachment list can differ from
hart-ID order. The linker uses the resolved IDs to index `fabric.json`.

**Microarchitecture limits.** Large BOOM uses the pinned 96-entry ROB,
three-wide decode and eight-slot fetch. The [configuration guard](../meta/api.cpp)
checks the specialization against [large.json](../meta/large.json).
Product-level core overrides such as `robEntries`, `decodeWidth`, issue
queues, predictor selection and L1 geometry are unsupported. The compiler
rejects unknown spec fields. Upstream implementation edits outside the
interpreted subset can instead be ignored by specialized bindings. Check a
new upstream revision against the Scala reference before relying on it.

### Compose a compiled Chisel peripheral

[ProductRegister](../../examples/ProductRegister.scala) provides a
32-bit scratch register with a configurable reset value. Compile it once,
then include its generator in a system library. A board product can
instantiate the module with a new address and parameters, or omit it.

```sh
"$fc" compile-generator --top ProductRegister --sources examples/ProductRegister.scala \
  --output build/generators/device.fcgen
"$fc" compile-generator --top ChipyardSystem --sources .tools/upstream \
  --peripheral build/generators/device.fcgen --output build/generators/board.fcgen
"$fc" elaborate build/generators/board.fcgen --spec examples/products/peripheral.yaml
```

```yaml
system:
  name: peripheral
  cores:
    - generator: BigRocket
  peripheral:
    address: 0x10000000
    parameters:
      initial: 37
```

The slot accepts one module with the following exact flattened interface.
A request takes one cycle. Reads have a zero mask. Write strobes select
byte lanes in the aligned 128-bit beat. `io_address` retains the low byte
offset, so a byte write to base plus one has offset one and mask two.

| Direction | Signals |
| --- | --- |
| Input | `clock`, `reset`, `io_valid` (1 bit each), `io_address` (12), `io_wdata` (128), `io_wmask` (16) |
| Output | `io_rdata` (128), `io_error` (1) |

The 4 KiB page must be aligned and start between `0x10000000` and
`0x7ffff000`. It is uncached and non-executable. Its address is included in
the negotiated map, router, generated wrapper, DTS, DTB, ROM and Lean
certificate. Use unique SystemVerilog module names across the device and
system. This adapter has no backpressure or device interrupt line.

## Architecture and methodology

```text
                                compile once
Scala files ── native parser and declaration compiler ──┐
CDE, tile sources, boundary and fabric definitions ─────┼── .fcgen
Optional compiled peripheral and platform primitives ──┘      │
                                                              │
                           repeat for each product             │
YAML / JSON ── schema and parameter checks ────────────────────┤
                                                              ▼
                 module constructor or system CDE composition
                              │
                   Diplomacy graph and edge solver
                              │
                   fresh Chisel elaboration events
                              │
                 native HW/Comb/Seq or FIRRTL MLIR
                              │
                 CIRCT transforms and SV export
                              │
            hierarchy linking, device tree and boot image
                              │
                 linked RTL import  +  Lean 4
                              │
                   verified product directory
```

Standalone modules skip the system-only stages. The Rust
[command line](../../src/main.rs) parses YAML and JSON and invokes the
[Python driver](generator.py). The C++ native frontend executes the
generators and constructs the hardware event stream. Python coordinates
processes, emits the wrapper and invokes verification. There is no persistent
compiler daemon. Changing the spec starts a new elaboration process.

### 1. Compile and inspect the library

The `.fcgen` archive is a deterministic, uncompressed ZIP container with
a versioned `generator.json`, fixed entry names and per-entry SHA-256
digests. The generator is **data for the installed runtime**. It needs
compatible native tools, the Python driver and the proof library. It can
move independently of the original source checkout. Recompile when changing
sources, the fabric or a bundled peripheral. Use a trusted source for the
archive. Checksums detect damage and do not establish provenance.

* [FCMODI01](../meta/README.md#compile-once-and-elaborate-multiple-specifications)
  stores indexed declarations, parameter/default syntax, method headers,
  grouped expressions and ordered initializer plans. It preserves host-level
  choices until binding. It can specialize the same child at several widths.
* [FCUPIR01](../native/LIBRARY.md) stores the upstream Scala token trees and
  CDE units by virtual path. The full text of the selected files is
  included. The compiler adapts the two pinned harnesses to accept
  a hart count and omits their launchers. The system includes compiled
  NativePlatform and the hand-authored NativeDevices, NativeFabric,
  NativeResponses and NativeMemory RTL primitives. An optional
  `peripheral.ir` embeds a standalone module generator.
* Optional `--cpu-adapter` inputs add an adapter registry, any required bridges
  and one implementation per family. Supplied RTL is stored as source.
  A compiled module retains its parameterized IR. No product FCB1 stream,
  elaborated FIRRTL, MLIR, Scala classes or JVM image are needed. Changes in widths and structure
  are evaluated at product time. Some source-dependent parsing and
  generator-specific C++ logic remain in the system evaluator.

### 2. Bind parameters and negotiate the design

The [CDE evaluator](../meta/config.cpp) composes configuration layers,
including lookups into earlier layers. The system solves the entire
composition before sharing a tile definition per supported family. Each
boundary sees local dense indices. The wrapper supplies the original global
hart IDs and interrupt vectors. Family-specific validation prevents combining
incompatible tile definitions. The runtime can compile both families in
parallel, even for interleaved groups.

[Fabric.scala](Fabric.scala) connects the ordered clients to a TLXbar.
Use `--fabric FILE.scala` at system compilation to supply alternative
bindings. Its contract is a sequence called `clients` and one node called
`manager`. The [Diplomacy evaluator](../meta/diplomacy.cpp) resolves
binding cardinality, compatible transfers, widths, coherence and ID offsets.
The system linker currently implements a single crossbar with one input
per hart and one manager output. A successful graph calculation alone
cannot supply missing hardware for an arbitrary LazyModule.

The [platform generator](NativePlatform.scala) gets numeric address prefixes,
cache depth and a sequence of little-endian 32-bit ROM words as constructor
arguments. Changing memory size updates the address decoder, fabric,
device tree and boot ROM together. The linker also checks the exported
128-bit ROM beats against the generated image. See the
[platform contract](NATIVE.md) for coherence, reset and external RAM assumptions.

### 3. Construct and lower hardware

Each elaboration creates temporary binary Chisel events. The
[direct backend](../direct/README.md) constructs CIRCT operations through
C++ MLIR APIs. The [backend guide](../direct/NATIVE_HW.md) covers
supported operations, tradeoffs, proof assumptions and test cases.

| `fc elaborate --backend` | Behavior |
| --- | --- |
| `fast` (default) | Optimized in-memory FIRRTL lowering |
| `release` | Stock FIRRTL reference with pass verification |
| `hw` | Strict native HW/Comb/Seq plus a separate stock FIRRTL comparison in Lean |
| `auto` | Checked HW when supported, with per-stream fallback to `fast` |
| `hw-only` | Strict native HW/Comb/Seq with standard product checks and no reference generation |
| `hw-synth` | Homogeneous Large BOOM synthesis, no FIRRTL, linked import and 26 shared Lean obligations |

An explicit option overrides `FC_BACKEND`. See `backend.json` for the
selection and certificate names. With `hw` or a native selection under
`auto`, Lean compares two independent SystemVerilog exports over arbitrary
finite traces from corresponding state. For BOOM this means the 17,289
state fields that can feed an output, including the projections of ten
repacked memories. The [fixed-point proof](../direct/NATIVE_HW.md#closing-the-full-tile-trace)
checks all 58 outputs. A failed comparison blocks publication.

To qualify the pinned BOOM product, use
`FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1` and
`fc elaborate` with `--backend hw`. This operation is substantially
more expensive than the standard 67 checks. Inspect `HWEquiv_boom.lean`
and `BoomFullTrace.json` in the paired product. `--backend hw-only`
keeps the 67 checks and skips paired qualification.
No path requires a textual FIRRTL round trip.

#### Deterministic BOOM reset

The [ordinary product](../direct/NATIVE_HW.md#default-product-counterexamples)
leaves some FIFO contents and scratch CSRs dependent on power-up state.
For independent power-up use `system.reset: deterministic` on the
homogeneous 64-hart Large BOOM v4 product with `--backend hw-only`.
The default policy is selected by omitting the key. Compile once and
select either policy at elaboration.

```sh
export FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1
make verify-native-reset
target/release/fc elaborate build/generators/boom64-reset.fcgen --backend hw-only \
  --spec examples/products/boom64.yaml --out build/products/boom64-ordinary
```

The first command after the environment setup builds the generator and
[reset-enabled spec](../../examples/products/boom64-reset.yaml).
It writes `build/products/boom64-hw-reset/`. Inspect `backend.json` for
the original and linked tile digests. The driver applies the reset pass
to the reviewed split exports and independently repeats it from the
original ordered bytes in memory. It checks equality with the linked
tile. The driver also replays the shared reset transformation from
the original fabric and platform inputs. The private and shared protocol
checks use the ordinary branches. Wrapper wiring and linked CIRCT import
use the transformed product. Reapplying the pass checks the connection between these inputs.
It does not formally prove the transformation preserves the original
active behavior.

On a synchronous reset, every raw tile output is clamped to zero.
Register state and memory validity clear. Payload arrays retain their
addressed writes and can contain stale bits. An extra recovery edge
runs the existing reset assignments. Use `make verify-boom-inference`
to compare the memory primitives, clocks and write logic with Yosys.
Review the [proof, boot protocol and hardware costs](../direct/NATIVE_HW.md#deterministic-reset-and-independent-traces)
before selecting this policy. Run `make verify-boom-power` for universal
reset of all non-payload state and the software-visible store regressions.
Run `make verify-boom-reset-trace` for equivalence over every finite
trace starting with reset, from independent power-up. The importer
reads the actual command connections of all 96 observable SRAMs.
Lean proves both edge projections. A separate consumer requires the
closed theorem signatures. Inspect `build/native-hw/command/BoomFullTrace.json`
for instances, ordered writes, open reads, proof names and both pairs of
digests. The native and FIRRTL exports have the same reset policy.
Use `make verify-boom-axioms` for the [connected 64-hart proof and audit](../direct/NATIVE_HW.md#64-hart-soc-trace-and-axiom-audit).
It includes the paired tile qualification and checks the actual shared
controller and cache from independent power-up. The reset variant clamps
fault and state-dependent AXI payloads during reset, clears small queue
entries and adds a validity bit per shared RAM row. These separate
qualifications run outside the 67 product checks.

Identical eligible definitions can
share work **within one product**. The compiled generator does not store
the resulting hardware. The fast backend uses the stock width solver on
a smaller constraint graph with a full-graph fallback. BOOM emits separate
clocked blocks to reduce the cost of the subsequent linked import.

### 4. Verify and publish

The driver imports the complete linked file list with the selected top and
`SYNTHESIS` defined. The [in-memory verifier](../direct/check-sv.cpp)
checks CIRCT Moore IR. A CIRCT CLI fallback is available. In parallel,
Lean runs with warnings treated as errors. Both checks must succeed.

| Evidence | Scope |
| --- | --- |
| `Interface.lean`, `ports.json` | Positive extracted port widths and the optional user-specified width constraints at their actual port indices |
| `Platform.lean` | Contiguous specified hart IDs, distinct ten-bit encodings, unique in-range crossbar slots, non-overlapping address and source ranges, and cache tag/index/offset arithmetic against emitted SRAM geometry |
| [Fabric modules](../../formal/Fabric.md) | Extracted register transitions, line exclusion and directory coverage, grant acknowledgements, AMO data and sequencing, LR/SC history, AXI ID ownership, burst assembly, write lanes, scheduler progress and coherent reads from A through D |
| [Wiring](../../formal/Wiring.lean.in) | Instantiated hart IDs and negotiated client lanes, bridge parameters, interrupts, manager parent graph, shared cache, response mux, optional MMIO page and AXI path |
| [Large BOOM v4 DCache](../../formal/Global.lean.in) | Single effective owner, competing installations, in-flight grants, probe interlocks, replay permissions and TLBuffer ordering |
| [BOOM tile transactions](../../formal/Reply.lean.in) | A issue through manager slot and D completion, E sink reuse, B/C recall and synchronous tag sampling |
| [BOOM load writeback](../../formal/LoadGrant.lean.in) | Fast hits and replays, MSHR and device responses, store forwarding, integer and floating-point selection, and last sector write |
| [Dirty sector transfers](../../formal/Visibility.lean.in) | Old SRAM read through C, shared memory and D to the selected refill write, given matching transfers and commit |
| Attached module | ABI names and directions checked by the driver, port-width proof appended to the system certificate |
| CPU adapters | Linked Moore interface widths and directions, bridge slots, probe sources, AXI queue and ID geometry, byte lanes, reset handoffs and per-hart PLIC routing |
| Import, simulation and differential tests | Link and type consistency, behavior exercised by the tests, and exact output agreement at the selected reference boundary |

A shared nonblocking product contains 26 Lean sources. Instantiating Large
BOOM v4 adds 39 private-cache sources, `RVFI.lean` and `BoomALU.lean`
once per design. Big Rocket adds `RocketALU.lean`. A linked CPU AXI
bridge adds `Bridge.lean`. BOOM-64 therefore checks 67 modules and
`protocols64` checks 69. Independent checks begin during tile elaboration.
Once CIRCT emits the configured platform, wrapper and tile, the driver
extracts the wiring and cache logic in parallel. It runs the proof graph
in an empty module directory on every build, including generator reuse.
It checks the linked RTL against the snapshots before publication.

For a nonblocking system, check `Platform.lean` and `Wiring.lean`
together. The first proves properties of the negotiated IDs and geometry.
The second follows [typed signal connections](../direct/README.md#wiring-contracts)
and reads parameter overrides on the instantiated modules. The manager
also has a frozen parent specification. The AXI adapter has a frozen
full-transition reference, specialized at each distinct parameter set.
An identical design mistake in a reference and its implementation can
pass these comparisons. Separate functional theorems cover the behaviors
listed in the [proof guide](../../formal/Fabric.md).


Recompile older archives to pick up changes in the bundled RTL.

The [proof guide](../../formal/Fabric.md) explains how to replay the proofs,
the wiring projections and the fairness assumptions. Liveness covers
continuously eligible requests and accepted transactions. It requires
participating clients and RAM. The parser, RTL projection and linking remain
trusted. For BOOM v4, `Global.coherence` proves that two harts claiming
the same line at one cycle must be the same hart. The interlock proof
rules out competing installations during the matched probe window.
Ownership safety is independent of progress. Lean follows the actual
MSHR, prober, SRAM and queue equations to match transfers and samples.
For a load, start at [LoadGrant.every](../../formal/LoadGrant.lean.in)
and follow [the data proof](../../formal/Fabric.md#what-a-boom-load-returns).
The same-address result requires a residency interval and aligned read.
The proof still has pin, traffic, burst and forwarding conditions. It
does not establish architectural latest data for every retired load,
complete netlist refinement, ISA equivalence or equivalence to arbitrary
Scala code.

### 5. Consume the product

The spec has one `module` or `system` root. Use a simple identifier for
`name`. It defaults to the archive stem. By default the target directory is
`build/products/<name>/` relative to the caller. `--out PATH` overrides it.
The name labels a product and preserves the generator's HDL top name.
The driver stages the build in a temporary directory, checks it and then
replaces a managed output. Use separate directories for concurrent products.
Review `manifest.json` for the top, file order, proof list and file digests,
and `product.json` for the spec and generator identity.

Use `filelist.f` from inside the product directory. For example, with
Verilator installed, run

```sh
(cd build/products/mixed && verilator --lint-only -DSYNTHESIS -Wno-fatal \
   --top-module NativeSystem -f filelist.f)
```

Systems also include per-family reports, `cde.json`, `fabric.json`,
`system.dts`, `system.dtb` and `bootrom.bin`. Supply external AXI memory
and a payload at `0x80000000` before releasing reset. The products stop
at verified RTL. Synthesis, physical implementation and loading external
memory remain separate tasks.

## Reproduce the checks

The default public checks include BOOM and Rocket. For commands that use
CVA6 or Shuttle, configure the [external core inputs](../../LICENSING.md).

| Command | Coverage |
| --- | --- |
| `make verify-generators` | Deterministic and relocatable IR, corruption and typo rejection, parameter changes, mixed CDE, custom fabric, peripheral relocation, invalid specs and preservation of the last good product. Requires Icarus. |
| `make protocol-products` | One archive with three public CPU presets and five products up to 64 harts. |
| `make verify-fabric-proofs` | Lean transition proofs and rejection of semantic RTL mutations, unsupported wiring and mismatched proof inputs. |
| `make verify-private-cache` | Rebuild BOOM-64, check ownership, transaction matching, tag timing, load writeback, refill and bypass history, and reject mutated RTL. |
| `python3 tests/chipyard_coherence.py --boom` | Simulate two Large BOOM v4 harts with a dirty handoff and eight alternating writes to aliasing lines. Requires Icarus. |
| `make verify-protocol-adapters` | Queued AXI4 bridge, multi-line fabric, interleaved RAM responses, typed CPU links, negative proof tests and private runner tests with public fixtures. |
| `make boot-protocol-adapters` | Verilator 5 tests for CVA6 snoops, contended AMOs, LR/SC and dirty line handoff to Ibex and CVA6. |
| `make boot-generators` | Public CLI tests plus Verilator 5 boot from AXI, peripheral reset, word and byte writes, readback and MSIP. Set `VERILATOR` if needed. |
| `make verify-native-hw` | Check paired BOOM and Rocket modules, BOOM tile observations, state layout, reset traces and issue-slot counterexample against FIRRTL. |
| `make verify-native-private` | Build BOOM-64 with all 67 checks, then reject six mutations in the emitted tile. |
| `make check-jvm-free` | Offline compiler rebuild with Java, Scala and firtool launch blocked. Removes the source trees and platform files in an isolated copy, then uses the archive for multiple specs and compares BOOM-64 outputs. |
| `make verify-meta` | Chisel, CDE and Diplomacy evaluator tests and scoped Lean proofs. |
| `make verify-direct` | Optimized versus release lowering, invalid inputs and the Scala reference. Requires Scala tools. |
| `make check-chipyard-native-systems` | Native systems through HW import plus coherence and boot regressions. The default public matrix includes 13 configurations. |
| `make verify-rvfi` | Build one archive, simulate single-hart BOOM and Rocket products, compare actual retirements with Sail and replay each trace in Lean. |
| `make verify-sail` | Also build a mixed system, prove the simulation and product ALUs agree, and compose with [generated Sail semantics](../../formal/Sail.md). |
| `make bench-hw-full` | Both frontends use HW/Comb/Seq and all 67 product checks, including the 41 BOOM private modules. |
| `make bench-hw-synthesis` | Both frontends use HW/Comb/Seq with identical 26-proof synthesis coverage. |
| `make bench-generators` | Matched time, CPU and memory measurements for cold builds and reuse. The Scala comparison needs the reference JDK and dependencies. |

The offline test assumes the Rust crates, SDKs and pinned source archives
are already available locally. The optional Scala tests and baseline use
their own JVM. Run `make scala-tools` to provision the reference.

## Measuring cold compilation and generator reuse

### Comparing generation and verification

Use `make bench-cold-matrix` for the three comparisons on
[64 Large BOOM v4 harts](../../examples/products/boom64.yaml).
The [driver](bench_matrix.py) needs the native tools, Lean 4, a JDK and
`uv` for the pinned YAML reader. The Make target provisions dependencies
with `python3 cold/prepare.py --fetch-only` before timing. The report goes to
`build/chipyard/bench-matrix.json`. To repeat offline after provisioning,
run the following from the repository root.

```sh
FC_LEAN_JOBS=8 LEAN_NUM_THREADS=2 uv run --offline --script cold/chipyard/bench_matrix.py \
    --rounds 4 --out build/chipyard/bench-matrix.json
```

Each round builds four fresh products. The generation comparison uses
the two builds without Lean. The verified comparison uses both Lean
builds. The replacement comparison uses the same verified native and
unverified Scala samples. This avoids repeating the two shared builds.
Each mode occupies each position once over four rounds, with every
ordered pair of adjacent modes occurring once within the rounds.
The driver calculates ratios of medians and tests the 100× wall time,
10× CPU time and 10× peak RSS goals separately for each comparison.

* All runs extract sources, compile the generator, elaborate, lower
  through direct CIRCT, link the native platform, check the full linked
  SystemVerilog and publish inside a fresh temporary directory. Compiler
  installation, the separate Sail suite and simulation are excluded.
  Operating system file caches remain warm.
* Scala rebuilds the macros, classes and driver with `--force` in a
  private directory. Scala Chisel generates the CPU tile. The reference
  shares the native platform and CIRCT backend with the JVM-free build.
* Native recompiles the generator archive on every run. The verified
  path uses public `fc elaborate`. The generation-only worker reads the
  same specification with PyYAML, runs the internal product builder and
  discards its result after hashing. Public product verification stays
  mandatory. The generation-only workers block Lean launches through
  `LEAN` and `PATH` and reject products containing Lean files.
* The comparison stops on any mismatch in ordered RTL bytes, file list,
  boot ROM, fabric JSON, DTS or DTB. All native archives and native CDE
  outputs must agree. Both verified paths must reproduce the same full
  digest including all 67 Lean sources. No pre-elaborated FIRRTL,
  previously compiled archive or previous proof result enters a run.

Both verified paths use eight concurrent Lean module workers with
`LEAN_NUM_THREADS=2`. Pilot runs with seven, eight and nine workers
produced matching verified digests. Elapsed times varied across repeats,
so these trials do not establish an optimal worker count.

The earlier [four-round run at `73de4f3`](../../benchmarks/cold-matrix-lifetime.json) on an
Apple M4 Pro produced 16 matching hardware digests. All eight verified
products also matched on all 67 Lean sources. The specification, archive,
hardware and CDE digests match the [previous run](../../benchmarks/cold-matrix-refill.json).
The verified digest changed with the direct simplification of the LSU kill condition.
Wall times are listed in round order. Other columns show medians.

| Build | Wall seconds by round | Wall s | CPU s | Busy cores | Peak RSS GiB | Peak footprint GiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| JVM-free | 3.30, 3.20, 3.03, 3.23 | 3.214 | 7.40 | 2.31 | 0.763 | 0.717 |
| Scala | 30.71, 31.24, 29.98, 30.66 | 30.687 | 110.30 | 3.62 | 3.397 | 3.341 |
| JVM-free + Lean | 15.54, 15.51, 16.57, 16.54 | 16.038 | 128.50 | 8.10 | 3.525 | 1.607 |
| Scala + Lean | 41.65, 41.48, 40.88, 42.67 | 41.566 | 228.88 | 5.52 | 3.384 | 2.846 |

| Timed JVM-free path | Scala baseline | Speed | CPU efficiency | Peak RSS efficiency |
| --- | --- | ---: | ---: | ---: |
| JVM-free | Scala | 9.547× | 14.903× | 4.449× |
| JVM-free + Lean | Scala + Lean | 2.592× | 1.781× | 0.960× |
| JVM-free + Lean | Scala | 1.913× | 0.858× | 0.964× |

Each factor divides the Scala median by the JVM-free median. CPU time
counts user and system time for the build and its waited descendants.
Busy cores equal CPU time divided by wall time for each run. Peak RSS
sums the process group at each sample, which can count shared pages
more than once. The separate macOS footprint column is informative.
Sampling every 20 ms can miss short peaks.

Against Scala without Lean the target budgets for a verified JVM-free
build are **0.307 wall seconds**, **11.03 CPU seconds** and
**0.340 GiB peak RSS**. The generation-only JVM-free path takes
10.5 times this wall budget and uses 2.2 times the memory budget.
At the sampled generation peaks `check-sv` alone accounted for
714–717 MiB. During verification the Lean workers accounted for
2.19–2.64 GiB at peak RSS. Parallel verification overlaps elaboration,
so subtracting wall medians does not measure proof cost in isolation.

### Matched native revision check

#### Smaller Lean imports with automatic backend selection

The 4.29 module path uses `prelude` and specific private imports for
tactics, lists, arithmetic and propositions. This avoids loading unrelated
parts of `Init` in each process. The product still checks freshly generated
representations of the actual circuits. SAT certificates and kernel
checking are unchanged. [Sail replay](../../tests/sail_boom_refill.py)
accepts only an exact match to either supported generated header before
restoring legacy imports in a scratch copy.

The [interleaved comparison](../../benchmarks/native-revision-hw.json)
uses eight workers, one Lean thread per worker, separate release builds
and the same SDK. The hardware, generator, spec and proof names matched.
Only the generated headers changed in the 67 Lean files. The newer
generator also probes each event stream for HW support before selecting
the optimized FIRRTL path on this spec.

| Native version | Wall seconds in run order | Median wall s | Median CPU s | Median peak RSS GiB |
| --- | --- | ---: | ---: | ---: |
| `02a0a68` | 12.727, 12.718 | 12.723 | 86.72 | 3.101 |
| Explicit prelude | 11.893, 12.346 | 12.119 | 83.90 | 2.714 |

The median changes were **-4.7% wall time**,
**-3.2% CPU time** and **-12.5% peak RSS**.
There are only two observations per revision. Treat small differences
as inconclusive.

```sh
FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 python3 cold/chipyard/bench_revision.py \
  --baseline /path/to/separate/checkout --label 02a0a68 \
  --baseline-report benchmarks/generators-fair.json \
  --current-report benchmarks/generators-hw.json \
  --out build/chipyard/revisions.json
```

#### Lean elaboration and imports

For the Lean 4.29 module build, the [driver](build.py) skips deriving
unused structural sizes for generated records and their equation lemmas
with `-DgenSizeOf=false -DgenSizeOfSpec=false`. The platform and RVFI
sources import `Std.Tactic.BVDecide` in place of the full standard library.
The scheduler uses all module workers during tile elaboration and reserves
one slot during cache translation. With multiple module workers it uses
synchronous elaboration within each 4.29 graph worker by default. The
bit-vector certificates, kernel checks and complete set of 67 generated
Lean sources remain in both paths.

The [matched comparison](../../benchmarks/native-revision-fair.json)
used separate release builds, eight single-threaded workers and Lean
4.29 in both checkouts. Each revision was checked against its own
three-pair product digest. The archive, specification and hardware
matched. The proof imports change the verified source digest.

| Native version | Wall seconds in run order | Median wall s | Median CPU s | Median peak RSS GiB |
| --- | --- | ---: | ---: | ---: |
| `b5534c7` | 11.974, 12.062 | 12.018 | 86.34 | 3.343 |
| Tuned modules | 12.145, 11.937 | 12.041 | 82.64 | 3.123 |

Relative to `b5534c7`, median wall time changed by **+0.2%**,
CPU time by **-4.3%** and peak RSS by **-6.6%**.
Two runs per revision cannot establish a stable speed difference.

```sh
FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 python3 cold/chipyard/bench_revision.py \
  --baseline /path/to/separate/checkout --label b5534c7 \
  --baseline-report benchmarks/generators-progress.json \
  --current-report benchmarks/generators-fair.json \
  --out build/chipyard/revisions.json
```

#### Lean 4.29 module mode

Run `cold/sail/setup.sh --lean` once. Leave `LEAN` unset to select the
pinned binaries. Set `FC_LEAN_MODULES=1` for system builds to use Lean
4.29 modules for the generated proof graph and platform. The default
mode remains compatible with the standalone 4.19 toolchain. Setting
`LEAN` explicitly overrides the compiler selection.

The [proof driver](build.py) inserts the module header, re-exports imports
and makes definitions available for downstream unfolding. Consumers can
import a public interface without loading private proof data. Generated
sources disable the 4.29 unused-simp-argument lint for compatibility with
4.19. Warnings otherwise remain errors. A panic aborts the module job.
SAT checks and kernel checking still run. Every proof job starts from
fresh RTL in both modes. Auxiliary Lean files stay in the temporary
directory. The product contains the exact Lean sources checked.

The [Sail import bridge](../../tests/sail_boom_refill.py) validates the
module header before restoring the legacy imports in scratch copies.
It checks digests on the original product files. In a local cross-check
of BOOM-64 built in both modes, applying the header transformation to
each default source reproduced all 67 optimized sources byte for byte.

The [two-checkout comparison](../../benchmarks/native-revision-progress.json)
ran `37cf0bb`, the original 4.29 mode twice and `37cf0bb` again. Both used
independent release builds, the same archive bytes, identical hardware,
the same 67 proof filenames and eight single-threaded Lean workers.
Each product digest matched its own three-pair report. The header and
cross-version template edits change the proof digest between revisions.
The measurement combines the compiler upgrade and module change.

| Native version | Wall seconds in run order | Median wall s | Median CPU s | Median peak RSS GiB |
| --- | --- | ---: | ---: | ---: |
| `37cf0bb` | 16.467, 15.661 | 16.064 | 119.89 | 3.473 |
| Lean 4.29 modules | 12.019, 12.288 | 12.154 | 88.36 | 3.374 |

The native median changed by -24.3% in wall time,
-26.3% in CPU seconds and -2.8% in peak RSS.
Two builds per revision give a short comparison on one host.

```sh
FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 python3 cold/chipyard/bench_revision.py \
  --baseline /path/to/separate/checkout --label 37cf0bb \
  --baseline-report benchmarks/generators-atomics.json \
  --current-report benchmarks/generators-progress.json \
  --out build/chipyard/revisions.json
```

#### Earlier proof scheduler measurements

The [proof scheduler](native_system.py) records the imports of each
generated source once. While CIRCT is still producing sources, every
completed module exports an object for possible later imports. Once
all sources are known, the remaining proofs without consumers run
without writing temporary `.olean` files. Every proof is still checked
from source. Trials changing priority and asynchronous elaboration
did not improve wall time consistently. The original settings remain.

A separate instrumentation run restored `-o` for each omitted object
and wrote it outside the import path. The five files for `MemoryRTL`,
`BoomALU`, `BufferGraph`, `Xbar` and `LoadGrant` totaled 9,787,936 bytes.
The verified product digest matched. This measures temporary file
output. Peak process memory is a separate measurement. The files
omitted can depend on when the final translations arrive.

The [interleaved comparison](../../benchmarks/native-revision-atomics.json)
used two builds per revision in baseline, current, current, baseline
order. It reproduced the same generator and product digests at both
revisions, including every Lean file. The two checkouts had separately
built release tools, eight Lean workers and one Lean thread per worker.

| Native version | Wall seconds in run order | Median wall s | Median CPU s | Median peak RSS GiB |
| --- | --- | ---: | ---: | ---: |
| `1c586b0` | 14.931, 14.990 | 14.961 | 117.58 | 3.535 |
| Skip unused compiled outputs | 15.024, 14.912 | 14.968 | 117.89 | 3.550 |

Median changes were +0.05% wall time, +0.26% CPU time
and +0.43% peak RSS. Two runs per version do not establish a
reliable change in performance. Cross-session cold timings also reflect
machine load.

```sh
FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 python3 cold/chipyard/bench_revision.py \
  --baseline /path/to/separate/checkout --label 1c586b0 \
  --baseline-report benchmarks/generators-rvwmo.json \
  --current-report benchmarks/generators-atomics.json \
  --out build/chipyard/revisions.json
```

#### CPU cost of product verification

The [explicit prelude profile](../../benchmarks/lean-cpu-hw.json)
attributed **65.68 of 88.43 CPU seconds (74.3%)** to Lean and its
children. The largest modules by CPU time (`Memory`, `LoadMiss`, `Permission`, `Replay`, `LoadLSU`)
took 11.25 CPU seconds combined. The largest Lean process,
`Memory`, reached 359.3 MiB RSS. The new 10× peak target for
the entire build is 390.2 MiB. This is a separate instrumented
reuse run. It cannot attribute wall time to individual stages that overlap.

The [previous reuse run](../../benchmarks/lean-cpu-fair.json)
attributed **65.43 of 87.13 CPU seconds (75.1%)** to Lean and its
children. The five most expensive modules (`Memory`, `LoadMiss`, `Permission`, `Replay`, `Atomic`)
took 10.90 CPU seconds combined. The largest Lean process,
`Memory`, reached 402.0 MiB RSS. The 10× peak target for
that entire build was 386.7 MiB.

The [earlier Lean 4.29 run](../../benchmarks/lean-cpu-progress.json)
attributed **68.04 of 89.55 CPU seconds (76.0%)** to Lean and its
children. The five largest modules were `Memory`, `LoadMiss`, `Match`,
`Permission` and `Replay`, totaling 11.13 CPU seconds. At the measured
Scala baseline, the entire product budget for 10× CPU efficiency is
18.93 CPU seconds. The largest single Lean process, `LoadMiss`, reached
482,787,328 bytes of RSS, above the whole-build target of 399,671,296
bytes. Changing the worker count alone cannot address that individual
peak in this run. A [second profile](../../benchmarks/lean-cpu-progress-repeat.json)
under concurrent load measured 76.22 of 99.19 CPU seconds (76.8%) in
Lean. Its largest process was also `LoadMiss` at 484,048,896 bytes.

Run the [profiler](profile_lean.py) after the cold comparison. It reads
the mode, worker count and thread count from the report. It checks the
generator and product digests and requires exactly one record per proof
listed in the manifest. Each worker uses `wait4` for user plus system
CPU seconds, including waited children. This separate reuse build has
extra wrapper launches and concurrent host load. The per-process maximum
RSS figures occur at different times and must not be summed.

```sh
python3 cold/chipyard/profile_lean.py \
  --reference benchmarks/generators-hw.json \
  --archive build/generators/chipyard.fcgen \
  --out build/chipyard/lean-cpu.json
```

#### Previous Lean 4.19 profile

A separate [per-module profile](../../benchmarks/lean-cpu-atomics.json)
of one archive reuse run attributed **93.31 of 113.48 CPU seconds
(82.2%)** to the 67 Lean processes. The five largest were `Memory`,
`Replay`, `Permission`, `Match` and `LoadMiss`. Together they accounted
for 16.16 CPU seconds. Even the full CPU budget for 10× efficiency
at that earlier Scala median was 21.87 seconds. Cutting only
generator compilation or CIRCT passes cannot close this gap while
the same proof work remains.

The profile includes an extra wrapper launch per module and ran with
other work on the host. It measures where CPU time went in that one
process tree. It is separate from the nine timed products. The verified
digest matched. The `exported` flag records whether Lean received `-o`.
The standalone platform proof already omitted that option. The other
five omitted outputs are the leaves listed above.

The profiler above also accepts a 4.19 report for its matching revision.
It selects the previous toolchain when the module flag is absent.

#### Earlier measurement of proof-only views

The [interleaved comparison](../../benchmarks/native-revision-rvwmo.json)
used two builds per revision in baseline, current, current, baseline
order. All four reproduced the same generator archive, RTL, platform
files and 67 proof filenames. Each reproduced the verified digest in
its *own* generator report. The [driver](bench_revision.py) can check
both reports. Rebuild the release tools in each checkout. Copying a
binary can retain paths to templates in the source checkout and give
the wrong proof sources even with identical hardware.

| Native version | Wall seconds in run order | Median wall s | Median CPU s | Median peak RSS GiB |
| --- | --- | ---: | ---: | ---: |
| `73de4f3` | 16.075, 15.091 | 15.583 | 122.16 | 3.532 |
| 11 additional proof-only views | 15.553, 15.271 | 15.412 | 121.80 | 3.537 |

Median changes were -1.10% wall time, -0.30% CPU time
and +0.12% peak RSS. The two wall ranges overlap.
This is too little evidence to conclude the earlier regression is fixed.

```sh
FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 python3 cold/chipyard/bench_revision.py \
  --baseline /path/to/separate/checkout --label 73de4f3 \
  --baseline-report benchmarks/generators-lifetime.json \
  --current-report benchmarks/generators-rvwmo.json \
  --out build/chipyard/revisions.json
```

#### Earlier LSU import change

The [interleaved run](../../benchmarks/native-revision-lifetime.json)
compares `c37dab7` with the revised cache extraction, Lean scheduling
and kill proof. All four fresh builds matched the same RTL, archive,
specification and list of 67 proofs. Each reproduced the verified digest
from its own four-round report.

| Native version | Wall seconds in run order | Median wall s | Median CPU s | Median peak RSS GiB |
| --- | --- | ---: | ---: | ---: |
| `c37dab7` | 17.102, 17.822 | 17.462 | 126.18 | 3.509 |
| Separate LSU import and revised priorities | 17.044, 17.033 | 17.038 | 136.07 | 3.528 |

The measured wall time fell 2.43%, CPU time rose 7.84% and peak RSS
rose 0.55%. Two samples per revision limit what can be inferred.
The four-round verified native median fell from 16.669 to 16.038 s.
The verified Scala median also fell, from 44.394 to 41.566 s. Host
variation matters across runs. That native result remained
above the earlier 15.789 s median.

#### Earlier probe grouping

The [interleaved native measurements](../../benchmarks/native-revision-refill.json)
compare `c37dab7` with `e3f421d` using fresh build directories. Each
revision reproduced its own matrix digest, with identical RTL, generator
archive, specification and proof file names across all four runs.
The proof driver batches compatible probe wrappers and uses direct
case analysis for small bit fields and atomic alignment. These changes
leave the hardware untouched.

| Native version | Wall seconds in run order | Median wall s | Median CPU s | Median peak RSS GiB |
| --- | --- | ---: | ---: | ---: |
| e3f421d | 15.919, 15.579 | 15.749 | 122.59 | 3.559 |
| Probe and Lean changes | 16.317, 16.572 | 16.444 | 119.85 | 3.532 |

Wall time rose 4.41% while CPU time fell 2.23% and peak RSS fell 0.75%.
Two samples per version cannot resolve small changes. Across the two four-round reports,
the verified native median rose from 15.789 to 16.669 s, while Scala
with verification rose from 41.550 to 44.394 s.

#### Earlier controller change

The [interleaved comparison](../../benchmarks/native-revision-fresh.json)
built `5ff7178`, the controller changes twice, then `5ff7178` again.
All runs used separate fresh work directories and the same executable
dependencies. The two revisions used distinct release binaries. The
archive and hardware matched, and each revision reproduced its own
matrix digest for the verified product.

| Native version | Wall seconds in run order | Median wall s | Median CPU s | Median peak RSS GiB |
| --- | --- | ---: | ---: | ---: |
| `5ff7178` | 15.204, 14.772 | 14.988 | 115.21 | 3.526 |
| Controller changes | 14.789, 14.733 | 14.761 | 115.46 | 3.574 |

The 0.227 s improvement in the median lies within the run variation.
CPU time and RSS both increased slightly. In the four-round matrix the
verified native median rose from 15.683 to 15.789 s. These samples do
not establish a consistent efficiency gain.

The [earlier comparison](../../benchmarks/native-revision-clocks.json)
used separate release binaries for `186fe02` and `5ff7178`.
It measured the same specification, generator archive and hardware in
all four cold runs. Each version reproduced the verified digest of its
own four-round matrix. The proof file names match between versions.

| Native version | Wall seconds in run order | Median wall s | Median CPU s | Median peak RSS GiB |
| --- | --- | ---: | ---: | ---: |
| `186fe02` | 14.634, 15.007 | 14.821 | 115.51 | 3.526 |
| Proof definitions | 14.457, 14.692 | 14.575 | 113.70 | 3.522 |

The paired median difference is 0.246 s and 1.81 CPU seconds in favor
of `5ff7178`. Both ranges overlap. The larger cold matrix had
a slower native median than the previous report (15.683 versus 15.012 s).
The [isolated earlier proof test](#tuning-lean-cpu-usage) shows a CPU saving in
the changed modules. These small samples cannot establish a repeatable
end-to-end speedup.

An earlier [four-build comparison](../../benchmarks/native-revision-speculation.json)
ran commit `5be4919`, then `aab0497` twice, then `5be4919` again on
the same host. The two release binaries used separate checkouts.
All four runs matched the generator archive and complete verified
product digest of the [earlier Scala matrix](../../benchmarks/cold-matrix-speculation.json).
That revision used 4.6% less
CPU time and 5.7% less peak RSS by median. The 0.039 s wall difference
is smaller than the range of the new version's two measurements.
This small sample gives no evidence of a wall-time improvement.

| Native version | Wall s | CPU s | Peak RSS GiB |
| --- | ---: | ---: | ---: |
| `5be4919` | 14.900 | 119.48 | 3.794 |
| `aab0497` | 14.938 | 113.97 | 3.577 |

To reproduce, build the baseline release tools in a separate checkout
and run from the new checkout.

```sh
FC_LEAN_JOBS=8 LEAN_NUM_THREADS=2 python3 cold/chipyard/bench_revision.py \
    --baseline /path/to/previous --label c37dab7 --out build/chipyard/revisions.json
```

### Tuning Lean CPU usage

Eleven more generated views in `Directory`, `Ingress`, `Permission`,
`ReplyA`, `ReplyBits` and `Refill` now skip executable code generation.
The [binding registry](../../formal/modules.json) selects them.
Dependent functions, including those in the `Routing` and `Network`
proofs, are marked `noncomputable`. All 67 generated Lean sources
match `73de4f3` after removing these modifiers. The same kernel checks
run. The generated controllers still support theorem reduction.
They cannot be used directly for executable replay.

The [isolated test](../../benchmarks/proof-views-rvwmo.json) measured
the six defining modules serially. Median CPU time fell 2.93% and the
total size of the six compiled modules fell 2.77%. Memory barely
changed. The cold tests above compile every dependency afresh.

| Sources | Median wall s | Median CPU s | Maximum process RSS, median MiB | Total .olean bytes |
| --- | ---: | ---: | ---: | ---: |
| `73de4f3` | 14.950 | 13.189 | 367.7 | 25,963,448 |
| Additional proof-only views | 14.597 | 12.802 | 367.2 | 25,244,528 |

To repeat this isolated measurement, generate BOOM-64 at both revisions
and run the [isolated driver](bench_views.py).

```sh
python3 cold/chipyard/bench_views.py \
  --baseline /path/to/old/build/products/boom64 --label 73de4f3 \
  --out build/chipyard/proof-views.json
```

The driver compiles the identical `Data`, `Slot` and `HazardBits` imports once and
uses that directory as `LEAN_PATH`. It checks the six modules above
in the listed order, one process per module with a fresh output
directory per pass. It runs the old, new, new and old sources with Lean 4.19,
`LEAN_NUM_THREADS=1`, `-DwarningAsError=true`, `-DElab.async=false`,
`-Dcompiler.extract_closed=false` and `-o`. Sum wall and CPU times per
pass and take the maximum process RSS from macOS `wait4`.

#### Earlier controller optimizations

The product generator skips executable code for nine earlier translated
controller functions. In `Ports` these are the rotating selector, port
transition and memory issue logic. In `Replay` they cover the two queues,
enqueue and MSHR connection. In `Monitor` they cover request decisions
and reservations. Dependent definitions are marked `noncomputable`.
Removing the markers from the old and new generated Lean files gives
identical sources in a 64-hart comparison. This reduces code generation
while retaining all kernel checks. Product proofs still require a fresh
build. The separate Sail checks use executable views for clock replay.

An [isolated check of the three controllers](../../benchmarks/proof-views-fresh.json)
measured **3.0% less CPU time**. The median wall time fell from 7.390
to 7.191 s, and median CPU time from 6.445 to 6.251 s. Median peak RSS
for the largest process stayed within 0.2 MiB. There were two runs per
version. The [whole-build test](#matched-native-revision-check) includes
all dependent proofs and generation, where that saving was too small to
distinguish from variation.

To reproduce the isolated test, generate the 64-hart product at `5ff7178`
and the current revision. In order, check the old sources, the new
sources twice, then the old sources again. Each pass checks `Monitor`,
`Ports` and `Replay` serially in separate empty directories with
Lean 4.19.0. Each imports only `Std.Tactic.BVDecide`. The report lists
the options, two-thread setting and source hashes. CPU and maximum
process RSS come from macOS `wait4`. Wall times sum the three processes.

The earlier six BOOM proof modules omit executable code for 16 translated
functions. The [registry](../../formal/modules.json) marks these
functions `proof_only`. Their callers in the proof templates are
`noncomputable` too. Lean can still unfold the same bodies and check the
same theorem statements. A downstream application that needs to evaluate
these functions as native code must restore executable definitions.
This change does not affect the hardware or remove any product checks.

The [isolated comparison](../../benchmarks/proof-views-clocks.json)
compiled `ProbeBase`, `LoadLSU`, `LoadMiss`, `Permission`, `HazardBits` and
`Load` serially from the 64-hart product. Only `noncomputable` markers
differed. Each file was built with Lean 4.19 in a fresh directory, using
the same already compiled imports for both versions. The sequence was
old, new, new, old. CPU time fell by 8.0%. Peak RSS barely changed.
This measures the cost of checking these six modules in isolation.
The cold benchmarks compile all dependencies afresh and run modules
concurrently.

| Sources | Wall seconds per pass | Median CPU s | Median maximum process RSS MiB |
| --- | --- | ---: | ---: |
| `186fe02` | 15.579, 15.441 | 14.102 | 436.4 |
| Proof definitions | 14.428, 14.293 | 12.980 | 436.6 |

The [manager slot](../../formal/Slot.lean.in) now uses `proof_only` for
the CIRCT translation of `slotHW`. Together with `noncomputable` on
`tick` and `bank`, this skips executable code generation for the wide
tuple returned by the transition. Lean can still unfold these definitions
in proofs. The kernel checks the same statements. The product does not
use these three functions for simulation.

An isolated check used the 64-hart `Slot.lean` before and after this
change, with identical CIRCT output apart from the three declarations
and one comment. Each invocation used Lean 4.19 in a fresh directory,
two threads, `-DElab.async=true` and `-Dcompiler.extract_closed=false`.
The order was A B B A A B B A. macOS `wait4` supplied process CPU time
and maximum RSS. This measures one module outside the parallel build.

| Slot source | Wall seconds in run order | Median wall s | Median CPU s | Median peak RSS MiB |
| --- | --- | ---: | ---: | ---: |
| A, executable definitions | 0.991, 0.991, 0.997, 0.993 | 0.992 | 1.035 | 317.8 |
| B, proof definitions | 0.459, 0.477, 0.472, 0.472 | 0.472 | 0.499 | 311.3 |

With multiple module workers, `FC_LEAN_ELAB_ASYNC=auto` uses synchronous
theorem elaboration in Lean 4.29 graph modules. The 4.19 mode enables
asynchronous elaboration for selected network and reply proofs.
Buffer and reply dependencies take priority over independent leaves.
The scheduler reserves one slot during cache translation.
A single module worker retains Lean's own scheduling.
Set `FC_LEAN_ELAB_ASYNC=true` or
`FC_LEAN_ELAB_ASYNC=false` to override all Lean calls on both paths.
This affects scheduling only. Every verified product still builds its
own modules from source, including the translated hardware declarations.

The [CIRCT proof importer](../direct/README.md) now shares immutable
input bytes between workers. In an isolated comparison of three runs
per version on the same BOOM tile, the median peak RSS of the cache
certificate process fell from 1033 to 924 MiB. All 47 generated sources
were byte identical. Median CPU time was 8.15 and 8.17 seconds.
The stage result does not predict the full build's RSS peak.

In a [separate trial](../../benchmarks/cold-matrix-lean.json) the JVM-free
worker rebuilt from sources four times with eight workers and two Lean
threads each. A wrapper passed `-DElab.async=true`, then `false` twice,
then `true` to all 67 Lean invocations per build. Every hardware,
generator, CDE and verified digest matched within that trial.

| Async elaboration | Wall seconds in run order | Median CPU s | Median peak RSS GiB |
| --- | --- | ---: | ---: |
| On | 19.097, 20.698 | 172.07 | 3.986 |
| Off | 19.765, 19.887 | 141.58 | 3.885 |

With asynchronous elaboration off, median CPU time fell by 17.7% and
peak summed RSS by 2.5%. Median wall time changed by less than 0.1 s.
Two observations per setting and varying host load limit this estimate.
An additional cold build using the environment setting directly through
the public CLI reproduced the same digests and proof list.

### Deterministic reset cold builds

```sh
FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 make bench-hw-reset
```

The [eight-worker matched build](../../benchmarks/boom64-hw-ports.json)
uses [the deterministic spec](../../examples/products/boom64-reset.yaml)
with 64 Large BOOM v4 harts at
`cf8e6d7ac36bd252ccc2a41767588634228da73b`. Both frontends use the same
[CIRCT passes](../direct/NATIVE_HW.md#native-synthesis-of-the-64-hart-product).
The C++ elaborator now stores each expression in 72 bytes on this
host, down from 104. It shares equal write decoders after sizing.
For the native tile this removed 38,826 comparisons and 38,446 ANDs
before common subexpression elimination. All 100,192 muxes remained.
The emitted SystemVerilog matched the previous emitter byte for byte.

The reset transformation now streams the checked split modules directly
from memory into the linked tile, avoiding an extra write and read of
about 28 MiB each. It still replays the transformation from the original
proof inputs and compares all bytes. The wiring checker locates module
declarations in the raw file before decoding the selected ANSI header.
It checks for duplicate declarations and uses the general scanner for
unusual formatting. On Darwin the checker links directly to Lean and
drops the unused Lake dependency. It skips diagnosis only for empty
logs with no nested tasks.

For the deterministic product the [Lean driver](../../formal/ProductCheck.lean.in)
builds from source inside the timed run. It occupies one proof worker
during compilation. Other workers use the SDK command line until the
driver is ready. The driver releases diagnostic trees after each command,
checks terminal jobs without exporting them and writes a public object
only for later imports. It drains solver output concurrently and polls
at 2 ms instead of 50 ms. Proof generation and LRAT verification still
use the Lean SDK. A solver exit status alone cannot validate a theorem.
Setting `FC_LEAN_ELAB_ASYNC=false` selects the stock CLI for comparison.
The separate [paired qualification](../direct/NATIVE_HW.md#64-hart-soc-trace-and-axiom-audit)
retains private proof dependencies for the axiom audit.

The [LRAT formatter](../../formal/ProductLRAT.c) writes trimmed RUP and
deletion steps into a Lean string without allocating a string for each
literal. RAT and large-integer cases use the SDK formatter. The helper
is compiled with the driver inside each cold run. Lean still parses
and trims the original solver certificate and checks the resulting proof.
[Tests](../../tests/test_product_checker.py) compare the encoding and
public objects with the SDK and reject bad solver output.

On Darwin a freshly compiled checker worker processes up to four proof
modules in one product. Each worker now saves one immutable SDK environment
before setting a module name or running user commands. Reuse requires
matching imports and pinned SDK paths. Generated dependencies are reloaded
for every consumer. The checker verifies the public path to BVDecide on
those actual loaded objects, discarding the seed when that path fails.
Each module has fresh command state. Workers exit after 5 ms without work
and never carry generated declarations across builds.

The cold build generates an SDK import map for the checker itself.
It loads public declarations and IR for ordinary imports and retains
the default resolver for the transitive `import all` dependencies.
With no SDK sources, the compiler falls back to its default resolver.
The single-use checker skips closed-term extraction and compiler reuse
analysis. Proof modules keep their normal compiler settings. Two more
proofs avoid SAT calls by decomposing the enable bit directly and checking
the four beat offsets by reduction. The miss payload proof projects the
data before bit-blasting.

Six scalar proofs reduce repeated bit-vector normalization. The AXI queue
head proof uses bit-vector cancellation directly, avoiding a solver call.
The [isolation tests](../../tests/test_product_checker.py) exercise missing
imports and declarations left behind by previous work in the same process.

The private proof pipeline also [simplifies selected Moore slices](../direct/slice_pipeline.h)
before LLHD lowering. It delays a canonicalization pass on loop-free
slices. The reset verifier releases the normal split RTL once the
private translation and independent replay have both finished.

The [AXI ring proof](../../formal/AXI.lean.in) now checks the occupancy
bound and the selected slot in one solver query. The [probe proof](../../formal/Match.lean.in)
uses explicit congruence and arithmetic for the capacity bound. The
[scheduler](native_system.py) starts LoadMiss and LoadLSU earlier. During
the linked import it can admit up to six proofs while Network is queued.
After Network launches, it admits new work below a four-job limit until
the import completes. The global worker limit still applies.

Three product proofs now try direct reductions before invoking a
solver. The [ingress checks](../../formal/Ingress.lean.in) specialize
the grant pins and initial priorities at reset. The
[sector check](../../formal/Transaction.lean.in) compares the 128-bit
data paths by definitional equality and checks the select conditions
on their single-bit inputs. Each proof retains the bit-vector solver
for other generated circuit shapes and counterexample diagnostics.
On the 64-hart Lean 4.29 product the dependencies of `Ingress.pins`,
`Ingress.initialized` and `FabricRTL.sector_io` were limited to
`propext` and `Quot.sound`. On the legacy Lean 4.19 path the ingress
initialization still uses the bit-vector proof. A regression test
checks the three-hart Rocket/BOOM arbiter with both SDKs. This
compatibility fix followed the timing run. Rebuilding the measured
configuration after that fix reproduced the exact proof and product
bytes.

| Median | JVM-free cold | Scala cold | JVM-free reuse | Scala / native cold |
| --- | ---: | ---: | ---: | ---: |
| Wall seconds | 8.587 | 34.833 | 8.267 | 4.06× |
| CPU seconds | 59.036 | 158.152 | 57.730 | 2.68× |
| Mean busy cores | 6.755 | 4.546 | 6.987 | — |
| Peak RSS in GiB | 2.349 | 4.032 | 2.364 | 1.72× |

All six cold builds and three archive reuses passed the product comparison.
The fresh native product matched the hardware, backend, generator archive
and 67 proof sources recorded by the benchmark. Its RTL hashes match the
[SoC report](../../benchmarks/boom64-soc-trace.json).

Against the [prior three pairs](../../benchmarks/boom64-hw-step.json),
native median wall time fell 0.9%, CPU time fell 1.1% and
peak summed RSS fell 0.5%. Against the [pre-regression run](../../benchmarks/boom64-hw-orig.json)
native wall time fell 1.3%. Native samples in seconds were
8.537, 8.759, 8.587. The sample size does not establish the
effect of each change individually. Darwin physical footprint medians
were 1.704 GiB native and 3.991 GiB Scala. Integrated RSS was
15.06 and 56.17 GiB·s respectively. The target uses peak summed RSS.

At these Scala medians the target budgets are 0.348 s wall,
15.815 CPU seconds and 0.403 GiB peak RSS. All three remain open.
Median native phases took 0.055 s for source preparation,
0.168 s for generator compilation and 8.310 s from elaboration
through verified publication. The phases are medians taken separately.
The last phase alone exceeds the wall budget by about 24×.

The cold timers include generator compilation from sources, elaboration,
HW/Comb/Seq lowering, reset transformation and replay, linked import,
all 67 product proofs and publication. Scala recompiles the macros,
classes and driver. The native worker blocks JVM launchers and
`firtool`. Neither consumes pre-elaborated FIRRTL. Reuse starts from a
compiled generator. Installed toolchains and warm OS filesystem caches
remain available. On this 14-logical-CPU Apple Silicon host, CPU time
includes waited descendants. Summed process-group RSS sampled every
20 ms can count shared pages more than once and miss short peaks.
Three pairs give a limited estimate of speed and resource use.

The [paired trace proof](../direct/NATIVE_HW.md#64-hart-soc-trace-and-axiom-audit)
and [native dependency audit](../../benchmarks/boom64-soc-axioms.json)
run separately. They require both exports and a much larger set of Lean
modules. Boot replay and Yosys inference are also outside the cold timer.

### Earlier 64-hart SoC comparison

The [64-hart SoC comparison](../../benchmarks/boom64-hw-soc.json) used
[the deterministic spec](../../examples/products/boom64-reset.yaml) and
Large BOOM v4 at `cf8e6d7ac36bd252ccc2a41767588634228da73b`. Three pairs
alternated the first frontend. All six cold builds and three archive
reuses matched on hardware, backend audit, 67 proof sources and verified
product digests. At `52d4de7` the archived generator and native RTL digests also
matched the CLI build in `build/generators/boom64-reset.fcgen` and
`build/products/boom64-hw-reset/`. The [SoC qualification](../../benchmarks/boom64-soc-trace.json)
records the same native RTL hashes.

| Median | JVM-free cold | Scala cold | JVM-free reuse | Scala / native cold |
| --- | ---: | ---: | ---: | ---: |
| Wall seconds | 10.891 | 36.784 | 10.590 | 3.38× |
| CPU seconds | 62.810 | 164.436 | 62.750 | 2.62× |
| Mean busy cores | 5.760 | 4.459 | 5.938 | — |
| Peak RSS in GiB | 2.273 | 3.890 | 2.296 | 1.71× |

Each cold timer starts with fresh sources and generator compilation.
Scala rebuilds its macros, classes and driver. The native path blocks
JVM launchers and `firtool`. Both paths use HW/Comb/Seq, with no
pre-elaborated FIRRTL. Both include reset transformation and replay,
linked import, the same 67 fresh product checks and publication. The
paired FIRRTL trace proof, axiom audit, boot replay and Yosys checks
run separately. Toolchains are installed and OS caches warm. On the
shared 14-logical-CPU Apple Silicon host, CPU includes waited descendants.
Sampling summed process-group RSS every 20 ms can double-count shared
pages and miss short peaks.

Compared with [the previous run](../../benchmarks/boom64-hw-commands.json)
at `947ff7a`, native wall time fell 3.53%, CPU time fell 6.83% and peak
RSS fell 0.74%. Native wall and CPU also fell below the earlier SRAM
medians of 10.979 s and 66.195 CPU seconds. The current shared reset
hardware changed between revisions. Only comparisons within the new
run have identical RTL. The increase in Scala RSS accounts for most
of the improved memory ratio. Three pairs give a limited estimate.

The reset build caps concurrent Lean jobs at seven during early lowering,
six during extraction and four during linked import. In module mode,
the generated logic models for 66 proofs are `noncomputable`. This skips
executable code generation and prevents direct `#eval` of those models.
Unused constructor injectivity lemmas are suppressed where possible.
The theorem bodies, kernel and SAT checks remain. The separate replay
and byte certificates still use executable definitions. An [isolated
four-run comparison](../../benchmarks/boom64-reset-lean-models.json)
of the 67 proof sources with three workers reduced median wall time by
4.25% and CPU by 5.13%.

The measured Scala medians for that run would require
0.368 s wall, 16.444 CPU seconds and 0.389 GiB peak RSS or less. Median
native preparation and generator compilation took 0.055 s and 0.157 s.
Elaboration through verified publication took 10.622 s. Even a reused
generator still spends most of its time in that phase.

### Earlier SRAM command comparison

The [command comparison](../../benchmarks/boom64-hw-commands.json) alternated
three pairs of cold builds of [64 Large BOOM v4 harts](../../examples/products/boom64-reset.yaml).
All six cold builds and three reuses matched on hardware, backend audit
and verified product digests. The generator and hardware digests also
match the [previous SRAM comparison](../../benchmarks/boom64-hw-sram.json).
The platform proof source changed.

| Median | JVM-free cold | Scala cold | JVM-free reuse | Scala / native cold |
| --- | ---: | ---: | ---: | ---: |
| Wall seconds | 11.289 | 38.132 | 10.763 | 3.38× |
| CPU seconds | 67.415 | 169.150 | 66.033 | 2.51× |
| Mean busy cores | 5.972 | 4.508 | 6.147 | — |
| Peak RSS in GiB | 2.290 | 3.042 | 2.274 | 1.33× |

The cold timers cover source preparation, generator compilation, elaboration,
CIRCT HW/Comb/Seq lowering, reset transformation and replay, linked import,
67 fresh Lean checks and publication. Scala rebuilds the macros, classes and
driver. Native blocks JVM launchers and `firtool`. Neither side starts
with pre-elaborated FIRRTL. The private checks cover the ordinary tile.
The wiring and linked import check the reset-enabled hardware. The
[376-source paired qualification](../direct/NATIVE_HW.md#deterministic-reset-and-independent-traces),
physical boot replay and Yosys inference run separately. Installed toolchains
and warm OS caches are shared. CPU includes waited descendants. Summing
process-group RSS every 20 ms on this 14-logical-CPU host may double-count
shared pages and miss short peaks.

For identity routes Lean reuses the checked routing equation and
`List.nodup_range`. Other permutations retain the decision procedure.
Reset replay compares the ordered RTL fragments directly with the linked
tile, avoiding extra whole-tile copies. For plain unique input filenames
the linked checker lets Slang read files once. It still verifies the
complete Moore module. A separate [four-pair checker trial](../../benchmarks/boom64-linked-import.json)
gave identical
Moore IR and a 2.33% reduction in median RSS with little change in physical
footprint.

Compared with the previous SRAM trial, native wall time rose 2.82%,
CPU time rose 1.84% and peak RSS fell 1.31%. Three pairs
provide a limited estimate. The native phases took median times of
0.057 s to prepare sources, 0.174 s for generator compilation and
11.015 s for elaboration through verified publication. The remaining
work dominates even with archive reuse.

**All targets remain open.** The measured Scala medians would require
at most 0.381 s wall, 16.915 CPU seconds and 0.304 GiB peak RSS.

### Earlier SRAM cold builds

These results use commit `240540c`.

```sh
FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 make bench-hw-reset
```

The [three paired runs](../../benchmarks/boom64-hw-sram.json) alternate
the first frontend on the [same 64-hart spec](../../examples/products/boom64-reset.yaml).
The [source lock](../sources.lock) pins BOOM v4 to
`cf8e6d7ac36bd252ccc2a41767588634228da73b`. Both frontends elaborate
from source without pre-elaborated FIRRTL and use the same CIRCT
HW/Comb/Seq backend. All nine builds matched on hardware, backend
audit and verified product digests.

| Median | JVM-free cold | Scala cold | JVM-free reuse | Scala / native cold |
| --- | ---: | ---: | ---: | ---: |
| Wall seconds | 10.979 | 38.070 | 10.686 | 3.47× |
| CPU seconds | 66.195 | 169.669 | 65.951 | 2.56× |
| Mean busy cores | 6.029 | 4.487 | 6.172 | — |
| Peak RSS in GiB | 2.320 | 3.777 | 2.312 | 1.63× |

The timers include source preparation, generator compilation, elaboration,
lowering, applying and rechecking the reset transformation, linked import,
67 fresh Lean checks and publication. Scala rebuilds its macros, classes
and driver. Native blocks JVM launchers and `firtool`. Reuse starts with a
compiled generator. The 41 private checks use the ordinary logic while
wiring and linked import use the SRAM product. Separate
[paired trace qualification, boot replay and Yosys inference](../direct/NATIVE_HW.md#deterministic-reset-and-independent-traces)
are outside these times. Toolchains are installed and OS caches stay warm.
CPU time includes waited descendants. On this 14-logical-CPU host the
20 ms process-group RSS samples can double-count shared mappings and
miss short peaks.

The goals require at most 0.381 s wall, 16.967 CPU seconds and 0.378 GiB
peak RSS. **All three remain open.** Median native preparation took
0.056 s and generator compilation took 0.169 s. The remaining stages
took 10.613 s. At peak RSS the linked CIRCT importer alone used about
1.20 GiB and Lean workers used 0.86–0.90 GiB. Against the earlier
parallel-clear product below, median native wall time increased 0.13%,
CPU time increased 1.66% and peak RSS increased 0.48%. The RTL changed
and the samples are small. They do not isolate the cost of the memory
policy or establish an end-to-end performance gain.

The Lean 4.29 driver limits SDK import hints to public dependencies,
prioritizes proofs that unblock later imports, and releases temporary
private, server and IR files after a successful export. Ordinary imports
retain their public objects. The [CIRCT importer](../direct/literal_slice.h)
can select literal-only output views with no cut inputs in verified
Moore IR before lowering to LLHD. A missing, hierarchical or nonliteral
output keeps the full lowering path. In a [separate extraction test](../../benchmarks/boom64-hw-literals.json)
on the ordinary tile, regenerating the 47 cache sources took a median
2.599 s versus 2.754 s, 5.189 versus 5.668 CPU seconds and 580 versus
680 MiB peak RSS. All 67 sources matched byte for byte. This trial used
three runs per version, up to three CIRCT workers, and shared the host
with other verification jobs. It excluded Lean compilation and linked import.

### Earlier parallel-clear cold builds

These results use commit `6f61746` and its parallel-clear RAM policy.
The same command on the current revision selects the SRAM design above.

```sh
FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 make bench-hw-reset
```

The [reset report](../../benchmarks/boom64-hw-reset.json) covers three
alternating pairs of fresh 64-hart Large BOOM v4 builds and three
separate archive reuses. The [source lock](../sources.lock) pins BOOM
to `cf8e6d7ac36bd252ccc2a41767588634228da73b`. The two frontends
produce identical hardware, reset audits and 67 Lean proof sources
on the shared HW/Comb/Seq backend. Both apply and recheck the same
reset policy. The [separate tile proofs](../direct/NATIVE_HW.md#deterministic-reset-and-independent-traces)
compare native HW to FIRRTL. They are outside this frontend benchmark.

| Median | JVM-free cold | Scala cold | JVM-free reuse | Scala / native cold |
| --- | ---: | ---: | ---: | ---: |
| Wall seconds | 10.965 | 37.152 | 10.670 | 3.39× |
| CPU seconds | 65.117 | 165.984 | 64.985 | 2.55× |
| Mean busy cores | 5.953 | 4.468 | 6.090 | — |
| Peak RSS in GiB | 2.309 | 3.868 | 2.283 | 1.68× |

Cold includes source preparation, fresh generator compilation, elaboration,
lowering, linked import, the standard 67 Lean checks and publication.
Scala recompiles its macros, classes and driver. The native path blocks
JVM launchers and `firtool`. Installed compilers and warm OS file caches
are shared. CPU includes waited descendants. The 14-core host samples
summed process-group RSS every 20 ms. Shared pages can be counted more
than once and short peaks missed.

The goals would require at most 0.372 s wall, 16.598 CPU seconds and
0.387 GiB peak RSS. All three remain open. Median phase times were
0.055 s for native source preparation, 0.166 s for generator compilation and
10.644 s for the rest. Reusing an archive leaves most of the work.
Against the earlier ordinary product below, native wall time fell
2.5% and CPU fell 6.4%. Peak RSS **increased 4.7%**. The reset
policy changes the RTL, so this comparison cannot isolate any one optimization.

The Lean driver limits import hints to the common SDK dependency tree
and leaves other lookups to Lean. The CIRCT slice pipeline combines
redundant canonicalization and common subexpression elimination for
loop-free selected modules. A [separate extraction test](../../benchmarks/boom64-hw-slices.json)
on the ordinary tile reduced median wall time from 1.810 to 1.655 s,
CPU from 4.479 to 4.190 s, and peak RSS from 678 to 663 MiB.
All 67 generated sources matched. The extraction test excludes Lean
compilation and linked import. Its wall time alone exceeds the overall
100× budget.

### Native HW full verification

Run the [64-hart Large BOOM v4 spec](../../examples/products/boom64.yaml)
through Scala Chisel and the JVM-free generator with the same downstream
HW/Comb/Seq pipeline, linked import, publication and 67-module Lean 4 gate.

```sh
FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 make bench-hw-full
```

The [eight-worker report](../../benchmarks/boom64-hw-full-8.json)
contains three alternating cold pairs and a reuse measurement after
each pair. Every cold sample starts with fresh source preparation
and generator compilation. Scala rebuilds macros, classes and its driver.
Compiler installation, paired FIRRTL qualification, power-up replay,
simulation and Sail are outside the timer. The OS file cache stays warm. Neither path
reuses a circuit, RTL or proof object. The reuse runs start from the
compiled JVM-free generator. Hardware and proof digests agreed across
all nine products. The native archive matched across cold compilations.

| Median | JVM-free cold | Scala cold | JVM-free reuse | Scala / native cold |
| --- | ---: | ---: | ---: | ---: |
| Wall seconds | 11.249 | 36.912 | 10.797 | 3.28× |
| CPU seconds | 69.602 | 167.669 | 66.156 | 2.41× |
| Mean busy cores | 6.121 | 4.519 | 6.246 | — |
| Peak RSS in GiB | 2.205 | 3.750 | 2.202 | 1.70× |

CPU includes waited descendants. RSS sums simultaneous process samples
every 20 ms. Shared mappings can count multiple times and short peaks
can be missed. The host has 14 logical CPUs.

Native source preparation took a median 0.057 s and generator compilation
0.176 s. Elaboration through publication took 10.956 s, including the
linked import and proof checks. Each phase has its own median.

Revision `ec8d814` measured 11.002 seconds overall, 65.954 CPU seconds
and 2.337 GiB peak RSS with eight workers. Native wall time
rose 2.2%, CPU rose 5.5% and sampled peak RSS fell 5.7%. The archive,
hardware and verified product hashes match that revision. Host load
and sampling vary across runs. The [six-worker archive](../../benchmarks/boom64-hw-full.json)
predates the issue-slot fix.

To check whether the regression repeated, a [separate native comparison](../../benchmarks/boom64-hw-native-pairs.json)
alternated the two revisions on this host. Three cold builds of each
used `bench_system.sample` in native mode, eight workers and one thread
per Lean process. Each revision used its own `fc` and CIRCT translator.
Every archive and verified product digest matched. The medians moved
from 11.150 to 10.967 seconds wall, 66.928 to 66.318 CPU seconds and
2.350 to 2.212 GiB peak RSS. Wall and CPU ranges overlap. All three new
memory peaks were below all three old ones. The Scala ratios above
use only the matched Scala comparison.

The [Lean driver](build.py) supplies the public import paths for
`Init` and `Std` from the installed Lean 4.29 toolchain via `--setup`.
This avoids mapping server and private library data for ordinary
module imports. The driver discovers these paths once per invocation.
Lean resolves generated dependencies in the fresh product directory
and checks every generated source. Custom toolchains keep their own
lookup behavior.

The platform proof now uses the same import setup as the other 66
modules. The [scheduler](native_system.py) gives priority to checks
that other proofs depend on. For the overlapping BOOM build, it admits
up to six checks during extraction and four as the memory-intensive
whole-system import starts. Running jobs finish normally. A completion
callback immediately releases the remaining capacity, up to the chosen
worker limit. The scheduler still allows progress with one worker.

All three goals remain open. The Scala medians put the targets at
0.369 seconds wall, 16.767 CPU seconds and 0.375 GiB peak RSS.
At this wall target, even perfect use of 14 logical CPUs allows only
5.17 CPU seconds. Tile construction and export alone took
1.207, 1.263 and 1.272 seconds in the native cold runs. These are
the sums of `mlir_ms` and `passes_ms` in the [direct compiler](../direct/main.cpp)
reports for `BoomTile`, converted to seconds. They overlap other work.
The compiler alone exceeds the wall budget. Improving only the proof
scheduler cannot close this gap.

The [buffer and cache proofs](fabric_proof.py) share one import
of `BoomNonBlockingDCache`. The independent frontend and bus views can
run concurrently. In [an earlier comparison](../../benchmarks/boom64-hw-dcache.json)
on this same tile, regenerating the 47 cache sources took median times
of 2.084 s with the separate imports from `abfa808` and 1.941 s with
the shared import. CPU went from 6.067 to 5.332 seconds and peak RSS
from 905 to 748 MiB. Each fresh process regenerated all 67 sources
and compared them byte for byte with the verified product after timing.
This measures extraction alone. Use `python3 cold/chipyard/bench_closure.py
--worker closure` on the same product with the two versions of
`buffers_proof.py` and `fabric_proof.py` to repeat that comparison.

The [instance selection measurement](../../benchmarks/boom64-hw-instance.json)
compares revision `ec8d814` with the new `--root-instance` option.
The DCache and MSHR each share their import with an observation wrapper.
The proof still takes arbitrary inputs at the original module ports.
Across three alternating pairs, median process CPU fell from 5.324 to
4.673 seconds (12.2%) and peak RSS from 757 to 660 MiB (12.8%).
Median wall time increased from 1.938 to 1.945 seconds (0.3%).
The timer covers extraction of the 47 cache sources. All 67 generated
proof sources matched the verified product byte for byte on each run.
To reproduce this measurement, run `make direct-tools` and
`python3 cold/chipyard/bench_closure.py --worker closure` at both
revisions against the same verified product. Alternate which version
goes first. Each measurement starts a fresh Python process with the
matching in-process translator.

The private proof translator now [selects the required modules](../direct/README.md)
from the freshly generated tile before repeated Slang imports. All
67 Lean checks and the separate whole-system import remain inside
the timer. The cold benchmark uses a common native backend for
both frontends. It measures the cost of changing generator frontends
on this system, separately from the paired FIRRTL qualification.

An [isolated extraction benchmark](../../benchmarks/boom64-hw-closure.json)
on an earlier tile revision compares whole-file imports with module selection.
Across three alternating pairs, median time to regenerate the 47 cache
sources fell from 3.082 to 2.163 seconds, process CPU from 9.854 to
6.622 seconds and peak RSS from 1,506 to 914 MiB. All 67 regenerated
sources matched the product byte for byte on each run. This measurement
excludes Lean compilation and linked import. Reproduce it after
`make verify-native-private` with `python3 cold/chipyard/bench_closure.py`.

The [earlier fast FIRRTL measurement](#verified-generation-and-archive-reuse)
took 11.980 seconds native. Different worker settings,
observation wires, retained RTL and changed proof terms prevent isolating
a backend cost from these separate runs. The 26-module measurements
below use a smaller verification scope.

### Native HW synthesis

The [three-pair report](../../benchmarks/boom64-hw-synthesis.json) measures
the same [64-hart Large BOOM specification](../../examples/products/boom64.yaml)
from two frontends. Run on a host with the Scala dependencies and the
Lean 4.29 toolchain installed.

```sh
FC_LEAN_MODULES=1 FC_LEAN_JOBS=6 LEAN_NUM_THREADS=1 make bench-hw-synthesis
```

The native timer includes fresh source preparation, compilation of the
generator archive and a separate invocation of `fc elaborate`. The Scala
timer includes compilation of Scala macros, generator classes and driver
before elaboration. Both paths construct HW/Comb/Seq from fresh events
and use the same native platform, shared fabric, linked CIRCT import and
26 Lean modules. These checks include RTL wiring and shared-cache and AXI
proofs. They exclude private BOOM obligations, FIRRTL comparison, Sail,
simulation and installation of toolchains. The [proof boundary](../direct/NATIVE_HW.md#current-equivalence-boundary)
applies to all nine products. The regular 67-proof benchmark below has
a different scope.

| Median | JVM-free cold | Scala cold | JVM-free reuse | Scala / native cold |
| --- | ---: | ---: | ---: | ---: |
| Wall seconds | 7.208 | 33.309 | 6.848 | 4.62× |
| CPU seconds | 30.185 | 135.798 | 29.948 | 4.50× |
| Mean busy cores | 4.207 | 4.077 | 4.361 | — |
| Peak RSS in GiB | 2.492 | 3.781 | 2.502 | 1.52× |

All nine products matched on the ordered hardware, boot data, device
tree and fabric digest `753e26af5296850c2c27c7879a934874cb7f5a4ed2c5aaaeb3d6e01eb05a4fad`.
The benchmark also requires an exact match of the backend audit and
every proof file. The three generators matched at
`5e8c17c0d3c1637fa7939a022858e95dfdaba0e591a85999b98ccea78c6676f1`.
The profile counts 668 simulation assertions and 668 print statements
omitted from the synthesis export. No reference export or earlier
elaboration is reused in the two cold arms. The reuse column starts with
the first compiled generator and still performs fresh elaboration and
verification.

The 100× time and 10× CPU and memory goals would require at most
0.333 seconds, 13.58 CPU seconds and
0.378 GiB peak RSS against these medians. All three remain open.
CPU includes waited child processes. Memory is the highest concurrent
process-group sum sampled every 20 ms, so shared mappings can count
multiple times and brief peaks can be missed. The OS file cache stays
warm. See the per-process breakdowns and physical footprint in the report.

### Verified generation and archive reuse

The [benchmark driver](bench_system.py) performs three alternating cold
pairs on the same native 64-hart Large BOOM v4 system. It separately runs
the first compiled generator after each pair. The previous
[three-pair measurement](../../benchmarks/generators-hw.json)
used `FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 make bench-generators` on
an Apple M4 Pro. All nine products matched on hardware and all
67 Lean files. All cold native archives matched. Times below are wall
seconds. That revision used `auto`. Both event streams fell back to
`fast` for annotations on BoomTile and an unsupported expression on
NativePlatform. The `bench-generators` target selects `fast` directly. The comparison measures the complete JVM-free compiler
and the Lean import changes. It does not exercise native HW lowering on
the 64-hart product. The proofs in `make verify-sail` and simulations are separate.

| Run | Cold JVM-free | Cold Scala Chisel | Reuse JVM-free |
| --- | ---: | ---: | ---: |
| 1 | 11.980 | 38.410 | 11.445 |
| 2 | 11.571 | 38.460 | 11.176 |
| 3 | 12.149 | 38.533 | 11.339 |
| Median | **11.980** | **38.460** | **11.339** |

| Median per product | Cold JVM-free | Cold Scala Chisel | Reuse JVM-free | Scala / cold native |
| --- | ---: | ---: | ---: | ---: |
| Wall seconds | 11.980 | 38.460 | 11.339 | 3.210× |
| CPU seconds | 81.49 | 182.82 | 79.52 | 2.243× |
| Mean busy cores | 6.80 | 4.75 | 7.03 | — |
| Peak RSS in GiB | 2.659 | 3.811 | 2.690 | 1.433× |
| Peak macOS footprint in GiB | 1.557 | 3.770 | 1.579 | 2.421× |
| RSS integral in GiB·s | 22.05 | 63.26 | 21.21 | 2.869× |

At these Scala medians, the three native budgets are **0.385 s**
wall, **18.28 CPU seconds** and **0.381 GiB** peak RSS.
The native path missed all three. Both paths verify the same design and
proof set. The previous [three-pair test](../../benchmarks/generators-fair.json)
used the same workers. Its medians were 12.534 s native, 39.416 s Scala
and 11.965 s reuse. The
[interleaved test](#matched-native-revision-check) compares versions
on the same host in one session.

* **Cold native** extracts sources into a new directory, invokes both public
  commands, and publishes a new verified product. JVM, GraalVM, sbt and
  external firtool launches are blocked. The median archive compilation
  step took 0.174 s. Extraction took 0.062 s. The median product step took
  11.627 s. These medians are independent and exclude worker startup.
* **Cold Scala** forces macro, generator and driver recompilation from
  pinned sources. Scala Chisel elaborates the same tile. Both flows share the
  direct CIRCT lowering, the native system platform, full linked import and
  Lean checks. This comparison does not time the stock Chipyard harness.
* **Reuse** launches a new process against the archive from the first cold
  native build. It still elaborates, lowers, links and verifies the entire
  product. All three cold archives must be byte-identical. No output from a
  previous elaboration is an input to the next product.

Archive compilation took 1.5% of median cold native time.
Generator reuse took 29.5 times the entire 100× time budget.
The largest measured phase combines elaboration, lowering, verification
and publication. Its timing alone cannot isolate the cost of Lean.
The [translation and FIFO proof changes](../direct/README.md#typed-slices-and-batched-views)
reduce repeated work inside that phase. Verification runs in parallel
with lowering, so a reduction in CPU seconds need not shorten the build.

The driver hashes the ordered RTL filenames and bytes, file list, fabric
graph, ROM, DTS, DTB and every Lean source in the manifest. A mismatch
stops the comparison.
Frontend diagnostics and generator-specific metadata differ by design.
The installed compiler binaries, SDKs, previously downloaded dependencies,
simulation and synthesis are outside the timers. Fresh processes and
generated outputs define cold here. The operating system's file cache
is left intact. The results live in `build/chipyard/bench-generators.json`.

### Earlier cold build regression

The [previous measurement](../../benchmarks/generators-pinmaps.json)
recorded 17.837 s, 155.70 CPU seconds and 4.487 GiB peak RSS for the
native build. Its [predecessor](../../benchmarks/generators-native-views.json)
recorded 16.191 s, 148.01 CPU seconds and 4.111 GiB. Changes in machine
load can affect comparisons across sessions.

A [second experiment](../../benchmarks/cold-regression.json) ran native
cold builds on this host in the order `52142e0`, current, current,
`52142e0`. Each checkout had its own release build of `fc` and direct
CIRCT tools. The two checkouts shared the same native Chisel compiler,
source archives, CIRCT SDK and Lean installation. The [driver](bench_revision.py) calls
`bench_system.sample` from a fresh process in the corresponding checkout
using an empty temporary directory and a new archive path. To repeat it,
build `make hybrid-tools` in both checkouts, then run from the newer one.

```sh
python3 cold/chipyard/bench_revision.py --baseline ../formal-chisel-old \
    --label 52142e0 --out build/chipyard/cold-regression.json
```

| Native cold medians | 52142e0 | This revision | Change |
| --- | ---: | ---: | ---: |
| Wall seconds | 18.185 | 16.989 | -6.6% |
| CPU seconds | 156.569 | 155.521 | -0.7% |
| Peak summed RSS in GiB | 4.560 | 4.218 | -7.5% |

The four outputs have the same hardware digest. The digest includes
the ordered RTL, file list, boot ROM, fabric, DTS, DTB and CDE. Each run
rebuilt all 67 Lean sources. Each revision reproduced its own full
product digest, including those proofs. The changed proof terms make the
full digests different between revisions. Two samples per revision are
a check on the direction of the change, with limited precision.

### Earlier results

The [earlier verification-only experiment](../../benchmarks/verification-pinmaps.json)
compared `026eebb` with `52142e0` on fixed RTL. It measured median times
of 17.477 and 16.854 s respectively and excluded elaboration.

An [earlier 67-module comparison](../../benchmarks/generators-circt-lean.json)
measured 22.227 s native and 49.782 s Scala, with 164.93 native CPU seconds
and 4.677 GiB peak native RSS. Both frontends use the same implementation
within each pair. Changes to the manager, proof coverage, scheduling and
Lean compilation limit attribution across revisions.

The [earlier 66-module results](../../benchmarks/generators-efficiency.json)
measured 16.462 s native and 44.956 s Scala. That run used a dedicated
AXI memory reader. The current product adds a proof of the full memory
transition, translates additional BOOM hierarchy and manager logic, and
uses smaller FIFO proofs. Differences between runs reflect changes in
proof scope and host load as well as optimizations. Attribution files
are included in generation and publication, outside the comparison digest.

### CPU and memory accounting

For every new matched comparison, report the ratio of the cold Scala
median to the cold JVM-free median in three dimensions. The goals are
**100× shorter wall time**, **10× fewer CPU seconds per verified product**
and **10× lower peak aggregate resident memory**. The
[resource sampler](build_usage.py) records each run and computes the limit
and pass status for each goal under `resources.goals`. Keep the results
separate. A lower CPU percentage alone can mean the same work took longer.

* Each worker starts a fresh process group. `wait4` sums user and kernel
  CPU time for the worker and its waited descendants, including short
  processes. CPU seconds divided by wall seconds gives mean busy cores.
* Every 20 ms the parent samples the whole group using libproc on macOS
  or procfs on Linux. The highest simultaneous sum of resident bytes is
  peak RSS. The report includes the executable breakdown at that instant.
  Shared mappings can count multiple times, and peaks between samples can
  be missed. On macOS the report also records the peak summed physical
  footprint, which uses different kernel accounting.
* The sampled RSS integral in byte-seconds captures the cost of holding
  memory for the duration of the build. The benchmark parent, sampler and
  unrelated processes are outside the totals. The driver rejects missing
  measurements, failed workers and products with different contents.

An [earlier measurement](../../benchmarks/generators-sail.json) covered
65 Lean sources and took 16.074 s native and 44.675 s Scala. It predates
the hierarchical buffer proof and group resource measurements.

### Controlling verification memory

[Four scheduling runs](../../benchmarks/lean-scheduling.json) measured
the native tile build, linked import and 66 Lean modules before adding
the full AXI response transition. The new nine-worker scheduler ran first
and last. The original ten-worker scheduler ran in between. Median peak
RSS fell from 5.15 to 4.80 GiB, wall time from 22.72 to 21.10 s and CPU
time from 155.05 to 152.71 s. With two runs per scheduler, the ranges
for elapsed time and CPU time overlap. These measurements exclude
generator compilation and publication.

`FC_LEAN_JOBS` caps the number of fabric and cache modules checked
concurrently. Valid values are 1 through 9. The default is the smaller
of nine and the host CPU count. The platform check can run in parallel.
For full BOOM verification, the [stage limits](#native-hw-full-verification)
reduce worker admissions during cache extraction and linked system import.
The scheduler then restores the configured limit and continues to
prioritize ready proofs on long dependency paths.
Lowering the limit leaves all Lean sources and dependency checks in place.
For a memory-constrained machine, run the same limit for both frontends.

```sh
FC_LEAN_JOBS=3 LEAN_NUM_THREADS=1 make bench-generators
```

The report records the effective module limit and the `LEAN_NUM_THREADS`
setting. Compare total CPU seconds, peak RSS and wall time together when
changing either limit. More concurrent Lean processes can increase peak
RSS through shared mappings and increase contention for the SAT solver.

### Trials with three workers

A [single matched pair](../../benchmarks/generators-circt-lean-limited.json)
on the previous 67-module product used `FC_LEAN_JOBS=3 LEAN_NUM_THREADS=1` on both
paths. The generator and product hashes matched the default run. The
worker limit and Lean thread setting both changed. One observation per
mode cannot isolate their effects.

| Metric | Cold JVM-free | Cold Scala Chisel | Reuse JVM-free | Scala / cold native |
| --- | ---: | ---: | ---: | ---: |
| Wall seconds | 31.895 | 56.320 | 31.411 | 1.77× |
| CPU seconds | 140.43 | 246.88 | 139.09 | 1.76× |
| Peak RSS in GiB | 2.786 | 3.760 | 2.813 | 1.350× |

Compared with the default native medians for that revision, this run used 40% less
peak RSS and 15% fewer CPU seconds. Elapsed time increased by 43%.

### Earlier three-worker measurements

The following historical runs use the 66-module product.

[Two single-pair trials](../../benchmarks/generators-limited.json)
used `FC_LEAN_JOBS=3 LEAN_NUM_THREADS=1` on both paths. Both matched the
corresponding 66-module generator and product digests. During the first trial the
host recovered from low throughput. The main tile pass took 16.37 s
on the native run and 1.81 s on Scala. That pair took 108.75 s and 63.74 s
respectively. We report it separately because conditions changed mid-run.

We repeated the trial after the default measurements. The table shows
the second pair. One pair gives limited evidence about the tradeoff.

| Metric | Cold JVM-free | Cold Scala Chisel | Scala / native |
| --- | ---: | ---: | ---: |
| Wall seconds | 30.86 | 57.60 | 1.87× |
| CPU seconds | 123.11 | 233.93 | 1.90× |
| Peak RSS in GiB | 2.788 | 3.793 | 1.36× |

Relative to the default native medians, the second native run used
43% less peak RSS and 18% fewer CPU seconds. Elapsed time increased
by 87%. Both the worker limit and Lean thread setting changed, so the
trial cannot separate their effects.

### Earlier experiments and build scheduling

[Four isolated translator comparisons](../../benchmarks/sail-translation.json)
held the earlier set of 62 non-platform sources fixed. Median time for
extraction fell from 1.363 s with the Python importer to 1.183 s with
the native library. The command-line translator took 2.455 s when
started separately for each call. All proof sources matched byte for byte.
The `make verify-sail` simulations, external ISA model build and separate
Lean 4.29 checks are outside the cold timers on both sides.

The verification scheduler starts independent proofs as soon as their
CIRCT views and Lean imports are available. It prioritizes the paths
through load selection and grant ordering that meet in `LoadGrant`.
Two local MSHR transition lemmas now run beside the translated GrantAck
equations in [ReplyBits](../../formal/ReplyBits.lean.in). This lets Lean
check them while the global invariants are still compiling. The linked
system import waits for completion of the cache translations so that the
two largest CIRCT workloads no longer peak together. Lean continues to
consume completed translations during both phases.

The in-process native translator releases the Python interpreter lock.
Independent worker threads use a shared, immutable snapshot and each
translation owns its own MLIR context. A changed snapshot, missing
obligation or unequal replica fails verification. The driver disables
Lean's closed-term hoisting for module checks to reduce code generation
and temporary object size for single-use SAT certificates. All theorems
and certificates are still checked. Each product starts with an empty
Lean module directory. Checked imports are shared only inside the build.

The [bindings](../../formal/modules.json) explicitly mark 54 views as
`proof_only`, including three previously marked by position in templates.
The definitions are available for reduction and proof checking without
generating executable code for them. ALU fault tests still evaluate
the executable functions. The [ALU equations](../../formal/IntegerALU.lean.in)
use definitional simplification before the bit-vector proof. A buffer reset
is independent of the enqueue pointer, dequeue pointer, fullness and
handshakes, so the [reset proof](../../formal/Buffers.lean.in) now runs
once on symbolic inputs. The direct translator also uses smaller
[lossless pin maps](../direct/README.md#wiring-contracts).

The private-cache extractor groups compatible CIRCT entry points but
runs the large `TagLSU` top separately. This lets the permission and
hazard proofs start without waiting for an unrelated LSU translation.
The verification queue prioritizes these proofs when they become ready.
The [LSU kill theorem](../../formal/Tag.lean.in) substitutes the known
ready signal before simplification. It also avoids an internal Lean 4.29
simplifier panic encountered when rechecking the product in Sail.

[Two isolated trials per mode](../../benchmarks/private-imports-lifetime.json)
reproduced all 17 proofs byte for byte with each grouping. Times are
medians on the same tile.

| Probe imports | Total imports | Wall s | CPU s | Peak RSS MiB |
| --- | ---: | ---: | ---: | ---: |
| Separate | 9 | 3.701 | 6.67 | 666.4 |
| Grouped as in `c37dab7` | 7 | 4.309 | 6.00 | 669.8 |
| Grouped except `TagLSU` | 8 | 3.577 | 5.92 | 646.9 |

Reproduce this measurement with `make private-cache-product`, then
`python3 cold/chipyard/bench_private.py`. Each trial uses a new process
and four workers on the same verified tile. Only private-cache import
is timed. The matched revision comparison above covers the full build.

The
[load selector](../../formal/LoadLSU.lean.in) uses an algebraic proof of
the index calculation for both fields. [AXI](../../formal/AXI.lean.in)
proves the packed one-bit update once for all ID widths. Lean still
checks the complete translated definitions. The large hazard and replay
functions are proof inputs and skip executable code generation.

An earlier comparison of Python executor choices used a smaller proof graph.
[Four isolated extraction pairs](../../benchmarks/load-extraction.json)
reduced median wall time for `cache_certificates` from **1.851 s to
1.179 s**. Both executors used six workers on the same emitted BOOM-64
product. Every one of the 44 resulting source hashes matched the product
manifest. This timing excludes compiling the Lean sources.

The [direct MLIR builder](../direct/ir.h) now reserves space for values
and subfields from the encoded module size. In [six isolated alternating
pairs](../../benchmarks/load-circt.json) the median direct backend time
changed from 1.691 s to 1.674 s. All 220 emitted files agreed. The
timing ranges overlap. This experiment replays the same tile events
to isolate the backend. The cold measurements above always regenerate
the events and include the linked Moore import alongside Lean.

The [16-pair direct experiment](../../benchmarks/native-system-widths.json)
reduced median width inference from 97.25 to 41.60 ms with all 220 files
unchanged. Only half the direct runs improved in total time. The data does
not establish an end-to-end speedup from that change.

## Troubleshooting

* **Unknown constructor or method** — Include the required Scala units
  and inspect the class signature. Recompile when a definition changes.
  If a Scala construct is outside the interpreter, the evaluator may need
  an extension. There is no JVM fallback.
* **Unsupported core or incompatible configuration** — Check the supported
  mixins and the CDE guard. `fc config --expression 'new WithNLargeBooms(1)'`
  inspects configuration independently. Resolving parameters does not imply
  that the complete tile supports every resolved geometry.
* **Wrong port or address** — Inspect `ports.json`, `fabric.json` and
  `system.dts`. Use a complete permutation of hart IDs and an aligned,
  disjoint device page. Wrong width contracts fail in Lean.
* **Archive version or digest mismatch** — Rebuild from the same trusted
  source revisions with the installed tools. Do not edit the IR by hand.
* **Unmanaged output directory** — Choose a fresh `--out` path. Keep source
  and product directories separate. A successful replacement owns the
  complete managed product directory.
