# Formal Chisel

Build RISC-V SystemVerilog through CIRCT. The Rust binary `fc` supports the following workflows.

| Command | Hardware | Configuration |
| --- | --- | --- |
| `fc compile-generator`, `fc inspect-generator`, `fc elaborate` | [Reusable JVM-free generators](cold/chipyard/GENERATORS.md) for Chisel modules and Rocket/BOOM systems | Compile once to `.fcgen`, then supply JSON or YAML for each SystemVerilog product with Lean 4 checks |
| `fc config` | [Native CDE evaluation and Diplomacy](cold/meta/README.md) for selected BOOM and Rocket sources | Constructor fields and negotiated boundary as JSON |
| `fc module` | Compile Scala Chisel classes and child modules from one or more files | Standalone SystemVerilog with constructor arguments |
| `fc cold` | Large BOOM v4 or Big Rocket using the [hybrid frontend](cold/meta/README.md), [native port](cold/boom/LargeBoom.nch) or [Scala Chisel reference](cold/src/main/scala/Elaborate.scala) | Fixed 64-tile benchmark with mandatory Lean 4 verification |
| `fc boom` | Berkeley Large BOOM v4 from a pinned Chisel FIRRTL snapshot | 1–1024 identical tiles, each with a distinct hart ID and its own TileLink port |
| `fc build` | An original speculative RV64 integer core written in the [embedded Rust HDL](src/dsl/mod.rs) | 1–1024 harts, power-of-two ROB depth 4–256, issue width 1–8 bounded by depth |
| `fc lower` | Existing self-contained FIRRTL, including the original Chipyard test harness | FIRRTL and optional annotation files supplied by the caller |

The cluster paths compile one hardware definition and instantiate it across all harts. **The clusters require an external memory system.** They expose independent interfaces and omit a shared coherent fabric and platform peripherals. `fc boom` and `fc build` can reuse a compiled tile across count changes. `fc cold` always elaborates and lowers from scratch.

## Agent skills for CPU integration

Use the repository skills from the Formal Chisel checkout.

| Skill | Example request |
| --- | --- |
| [`$formal-chisel-public-core`](.agents/skills/formal-chisel-public-core/SKILL.md) | Compile the upstream BOOM return stack once, generate 16- and 32-entry designs and check the interface proofs. |
| [`$formal-chisel-private-core`](.agents/skills/formal-chisel-private-core/SKILL.md) | Run the approved private job locally and report only the check status and scope. |

Use the private workflow when a public CPU has a restricted patch, device or
specification. A system `.fcgen` archive can contain complete source files.
The [private job runner](.agents/skills/formal-chisel-private-core/references/jobs.md)
keeps generated artifacts and diagnostics in an owner-only directory outside
the checkout. Use a trusted host with the required network and storage
controls. Plain RTL jobs check CIRCT import only. Generator products also
run Lean 4. Run `make verify-core-skills` with public fixtures to test the workflow.

## Compile once, configure each product

Run from the repository root with the native toolchain installed.

```sh
make bootstrap
make hybrid-tools
fc=target/release/fc
"$fc" compile-generator --top ChipyardSystem --sources .tools/upstream --output build/chipyard.fcgen
"$fc" inspect-generator build/chipyard.fcgen
"$fc" elaborate build/chipyard.fcgen --spec examples/products/mixed.yaml
"$fc" elaborate build/chipyard.fcgen --spec examples/products/boom64.yaml
```

Each invocation writes a verified product to `build/products/<name>/`.
Use `filelist.f` in that directory and the top in `manifest.json`.
The archive retains generator definitions. Elaboration starts with fresh
CDE parameters, Diplomacy edges and Chisel events. It runs without the
source checkout or a JVM.

The [generator guide](cold/chipyard/GENERATORS.md) covers standalone
Chisel modules, compiled peripherals, the spec schema, verification and
benchmarks. `make generator-products` builds eight base examples, including
two depths of the upstream BOOM return-address stack. The reusable
system generator supports Big Rocket and Large BOOM v4, mixed compositions
up to 64 harts, configurable shared cache and RAM, TileLink binding order
and an optional Chisel MMIO device. The tile microarchitectures are pinned.
The system uses the repo's native fabric and requires external AXI RAM.

Add [reusable CPU adapters](cold/chipyard/CPU_ADAPTERS.md) with
`--cpu-adapter ibex`, `ibex-tlc` or `cva6`. Repeat `--cpu-adapter cpu.json`
for local RTL and compiled Chisel modules. Native CDE assigns hart IDs and
Diplomacy negotiates word, coherent TileLink-C and nonblocking 64-bit AXI4
clients. `make protocol-products` compiles once and emits five designs,
including a [coherent CVA6 pair](examples/products/cva6-smp.yaml) and
a [64-hart mix](examples/products/protocols64.yaml). The shared manager
and AXI RAM port support 4, 8 or 16 transaction slots. The external RAM
must echo AXI IDs. Run `make verify-protocol-adapters` for link, protocol
and Lean checks or `make boot-protocol-adapters` for cache handoffs and
contended AMO and LR/SC tests on two real CVA6 harts. The word-only
examples remain in `make adapter-products`.

Each new shared product includes [Lean 4 proofs extracted from the fabric RTL](formal/Fabric.md).
They follow Get and AcquireBlock beats from A through the generated shared
cache to D. They check owner handoff, same-line exclusion, AMO sequencing,
LR/SC history and progress through the TileLink-C and AXI4 schedulers.
Lean derives the shared cache and AXI connections from the generated
wrapper. For Large BOOM v4, [Global.coherence](formal/Global.lean.in)
proves at most one effective owner of a line across concurrent caches,
including competing metadata writes and in-flight grants.
Lean now [matches transactions and synchronous tag samples](formal/Fabric.md#how-transaction-identity-and-tag-timing-are-checked)
through the projected controllers. [LoadGrant.every](formal/LoadGrant.lean.in)
traces integer and floating-point LSU writebacks to fast cache data, an
MSHR or device response, or store forwarding. [Latest](formal/Latest.lean.in)
identifies the last physical write and extends a successful dirty
handoff to a same-address load while the line remains resident.
These checks rely on the documented pin, burst and queue conditions.
A complete netlist proof and architectural latest data for every retired
load remain open. Liveness requires fair clients and RAM.
Run `make verify-private-cache` and `make verify-fabric-proofs` for the
proofs and mutation tests, or `python3 tests/chipyard_coherence.py --boom`
for two-hart RTL handoffs.

Run `make verify-sail` for the [BOOM and Rocket ISA checks](formal/Sail.md).
One compiled generator produces the two simulation tiles and a mixed SoC.
A [two-BOOM replay](cold/sail/Concurrent.md#replay-with-two-real-boom-tiles)
checks 60 dirty beats and 84 returned beats on two conflicting cache
lines over 1,043 clocks. [The two-hart memory proof](cold/sail/RVWMO.md)
checks 42 ordinary loads and stores among 120 retirements against one
shared Sail RAM. Sorting by retirement clock fails. Lean verifies an
order preserving all same-hart pairs and connects each operation to
the Sail decoder and LW or SW action under register and routing
assumptions. The last alias store has no matching C transfer before
the test ends.

Four [atomic handoffs](cold/sail/AtomTrace.md) cover both homogeneous
and both mixed BOOM and Rocket pairs. Lean checks a [global memory
order](cold/sail/AtomOrder.md) for each run, including AMOADD.D, LR.D
and both SC.D outcomes. The [parameterized Sail dispatcher](cold/sail/SailAtom.md)
takes the reservation from the preceding history. The proof also checks
the decisions against 4,284 private cache samples. These are finite
witnesses for the test program. A separate [Rocket induction](cold/sail/Coupled.md)
connects fetch, operands, execution and redirect feedback for arbitrary
finite prefixes under the integer pipeline assumptions.

Under [fair instruction and resource service](cold/sail/RocketFair.md),
Rocket eventually retires each supported integer region with all 32
register reads matching Sail. [BOOM probe service](cold/sail/ProbeFair.md)
derives eventual receipt of a charged C head and the corresponding
number of tail beats after a manager B handshake. The [parallel memory proof](cold/sail/Parallel.md)
orders simultaneous BOOM and Rocket S2 requests under explicit copy,
routing, offset and byte transfer conditions. It uses the
[translated AMO write paths](cold/sail/AtomicWrite.md).
Full ISA refinement and global RVWMO for arbitrary RTL schedules remain
open. Lean also checks
[an AXI read that waits forever](cold/sail/ExternalProgress.md) when
the environment never returns data. Progress requires external service.

Lean [reconstructs 814 retirements](cold/sail/ClockReplay.md) from 3,573
sampled clocks across ten single-hart simulations. It checks BOOM ROB
validity, busy bits, head and tail pointers, Rocket pipeline registers
and both retirement masks against translated RTL. For all 206 loads,
it [checks each observed byte](cold/sail/LastStore.lean) against the
latest covering store or the initial zero, including partial overwrites.
[Refill replay](cold/sail/ClockReplay.md#refill-and-writeback-observations)
checks 212 GrantData beats and 211 cache writes, including 72 writes
after dirty evictions. Symbolic proofs connect [BOOM issue banks to the
ROB](cold/sail/Whole.md), [BOOM manager replies to cache
installation](cold/sail/BoomRefill.md) and [Rocket refill to
writeback](cold/sail/RocketRefill.md).
[BOOM cancellation](cold/sail/Lifetime.md) excludes later retirement of
a killed ROB occupant and derives tag lifetimes from local allocation and
write rules. [Rocket redirects](cold/sail/Connected.md) follow the request
through the tile into the frontend PC register. The [AXI memory model](cold/sail/External.md)
explains physical writes and supplies the read contract for a
[concurrent handoff proof](cold/sail/Concurrent.md) through a receiving
Sail load. [Dirty publication](cold/sail/Publish.md) follows private
stores through probe capture, the C queues and the shared write to a
rival load. [BOOM allocation](cold/sail/Provenance.md) and the
[Rocket frontend](cold/sail/Advance.md) supply tag and fetch invariants
for [register agreement](cold/sail/Joint.lean). The proofs still require
the remaining pipeline, cache connection and memory conditions.
[A four-clock BOOM execution](cold/sail/LifetimeWitness.lean) checks
ADDI and a cancellation with a surviving physical write. [Paired](cold/sail/Paired.lean)
derives common-prefix agreement for independently checked executions.
Full ISA refinement from unrestricted whole-core RTL remains open.
Separate symbolic proofs cover [BOOM ROB ownership](cold/sail/RobReach.md),
[BOOM resident hits](cold/sail/BoomFresh.md) and [Rocket RAM writes through
writeback](cold/sail/RocketFresh.md) under their documented conditions. At
each retirement prefix, the proof derives the accessed bytes under an
explicit flat RAM routing assumption. It uses the
generated Sail decoder and execution functions for 54 distinct instruction
words. Separately, the [register instruction proof](formal/Sail.md#register-instruction-refinement)
covers arbitrary finite sequences of 28 RV64I register, immediate and
word operations, excluding three Zicbop prefetch patterns.
[The physical register proof](formal/Sail.md#pipeline-reachability-and-operand-provenance)
compares Rocket's overlapping pipeline and a serial BOOM schedule on
the same instruction stream. Lean derives the consumed operands from
physical files and older producers. [BOOM issue arbitration](cold/sail/Issue.md)
covers all three 16-slot ALU banks and a schedule with younger writeback
first. [Speculative execution](cold/sail/Speculation.md) covers BOOM
checkpoint recovery after wrong-path writes, Rocket redirects and
agreement of all 32 architectural reads under explicit scheduling and
program conditions.
[Mixed schedules](cold/sail/MemoryTrace.md) combine independently timed
integer blocks with aligned LD and SD, outstanding reads, replay after a
conflicting store and delayed writes. For equal retirement counts Lean
proves agreement on PC, mapped registers and initialized words under
explicit fetch, scheduling and RAM conditions.
The [loop proof](cold/sail/PacketLoop.lean)
allows idle cycles, sparse retirement lanes and 64-bit order wraparound.
Full-core refinement still requires each pipeline to satisfy the
[retirement and memory contracts](formal/Sail.md).
`make verify-rvfi` runs the native Sail comparison and project Lean checks.

[CIRCT-to-Lean](cold/direct/README.md) translates the ALUs, retirement
counter, forwarding, shared cache, AXI queues and response merger,
directory, LR/SC monitor, AMO datapath, TileLink scheduler and manager
transitions, system feedback paths and selected BOOM cache and LSU logic.
Lean checks actual clock, interrupt, protocol and adapter routes against
the negotiated contract. The [proof guide](formal/Fabric.md#direct-hardware-translation)
distinguishes functional proofs from comparisons with frozen manager
and AXI bridge references.

### FIRRTL-optional backend

The [native HW/Comb/Seq backend](cold/direct/NATIVE_HW.md) lowers the
complete pinned Large BOOM v4 hierarchy and NativePlatform without
constructing FIRRTL. Use `hw-only` for all 67 product checks.

```sh
make hybrid-tools
target/release/fc compile-generator --top ChipyardSystem --sources .tools/upstream \
  --output build/generators/boom-hw.fcgen
FC_LEAN_MODULES=1 FC_LEAN_JOBS=6 LEAN_NUM_THREADS=1 \
  target/release/fc elaborate build/generators/boom-hw.fcgen --backend hw-only \
  --spec examples/products/boom64.yaml --out build/products/boom64-hw-only
```

Both the tile and platform use HW/Comb/Seq. The generator runs the linked
CIRCT import, 26 shared obligations and 41 BOOM private obligations.
The earlier `hw-synth` experiment checks only the shared subset. `fast`
remains the default.

Run `FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 make verify-native-hw`
to compare fresh native and FIRRTL exports. The
[whole-tile proof](cold/direct/NATIVE_HW.md#closing-the-full-tile-trace)
checks all 58 outputs over arbitrary finite traces from corresponding
state, including traces beginning with reset. It checks all 5,920
former open reads and follows their inputs until the 17,289-field
state relation closes. Lean also replays the previous issue-slot
counterexample without masking the busy bit. Both raw busy and valid
are zero. The proof covers the synthesized tile in the 64-hart design.
It requires matching initial observable state.

**Independent power-up requires the deterministic reset variant.**
[The default BOOM design](cold/direct/NATIVE_HW.md#default-product-counterexamples)
retains inactive TileLink payloads and can expose different `mscratch`
values through accepted stores. Use
[boom64-reset.yaml](examples/products/boom64-reset.yaml) to clear scratch
CSRs and other register state and invalidate each independently writable
memory lane. The original payload write ports remain inferable. One
recovery cycle runs BOOM's reset logic. Old SRAM bits are physically
retained until overwritten.

```sh
export FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1
make verify-boom-axioms   # builds the product, tile proof and connected SoC proof
make verify-boom-power    # physical tile replay and Icarus boot comparisons
make verify-boom-inference  # requires Yosys
```

[Lean's connected SoC proof](cold/direct/NATIVE_HW.md#64-hart-soc-trace-and-axiom-audit)
compares the HW/Comb/Seq and FIRRTL exports of the deterministic 64-hart
product. `BoomSoC.independent64` starts with two independent power-up states
and a shared first reset edge. All 27 top-level outputs and all 58 outputs
per tile agree throughout any finite continuation, including inactive
AXI and TileLink payloads. The shared controller resets its queues and
clamps fault and state-dependent AXI payloads during reset. The native
hardware adds 55,741 validity bits per tile and 1,024 for the shared RAM
before synthesis optimization. The ordinary product is unchanged.

Lean checks the 64-hart wrapper, shared RAM opening and both normalized
controller graphs. It also [checks lowering and slicing](formal/CIRCTPrivate.lean)
for 578,477 private instructions across both backends.
[Next-state extraction](formal/CIRCTNext.lean) covers all 90,559 register
and SRAM slots across the two normalized tiles. On each backend,
[the 64-hart simulation proof](formal/CIRCTFeedback.lean) preserves all
observations and the entire final state for arbitrary finite input
histories. [The cross-export proof](formal/CIRCTDeep.lean)
uses one CIRCT valuation per tile and export for all observations and
all 188 feedback banks, including the 180 deeper banks. The
[combined theorem](formal/CIRCTComplete.lean) also checks all 96
physical SRAM command selectors and visible next images per export.
[Row projection](formal/CIRCTProjected.lean) accounts for ten wider
native SRAMs and preserves the order of competing writes.
The [trace report](benchmarks/boom64-soc-trace.json) records the RTL,
graph, replay and proof hashes.

[Canonical graph images](formal/GraphWire.lean) preserve every operand,
width, literal and result. Lean proves both directions of the byte codec.
The [packed RTL proof](formal/SVTrace.lean) decodes the two tile and two
controller images, executes a structured two-state SystemVerilog subset,
and proves success with a common 64-hart trace. Run `make check-boom-images`
after qualification to compare the files to the proof values and exercise
corruption tests. The four flat SV renderings are inspection artifacts.
They leave the inference-preserving production RTL unchanged.

The [64-hart transition](formal/BoomVerified.lean) uses the original
SystemVerilog for all 58 tile outputs and the eight immediate banks.
These cover the sampled reset, outer queue controls, [cycle counter and
ROB pointers](formal/BoomMore.lean) and 96 ROB validity bits.
[Incoming](formal/BoomInbound.lean) and [outgoing](formal/BoomFIFO.lean)
packet proofs derive all five outer SRAM writes from tile pins and state.
The shared controller uses [AXI master](formal/BoomBusLink.lean) and
[response merger](formal/BoomFabricSourceLink.lean) equations.

Lean now checks [direct register captures](formal/BoomWriters.lean)
for 3,254 native and 1,396 reference destinations. For each export the
[remaining 91 SRAM commands](formal/BoomCommandLane.lean) cover 334
ordered write sites. They start at named parent nets. Together with the
five outer FIFOs this covers 339 sites in 96 paired memories and
[155 read registers](formal/BoomPipeLink.lean).

All 1,231 shared state slots now have source updates. They include the
[manager](formal/BoomManagerLink.lean), [devices and platform](formal/BoomDevicesLink.lean)
and the 30 earlier AXI and response slots. The [overwrite proof](formal/BoomSharedWrites.lean)
rules out gaps in the installed updates. The proof still uses graph
values for some predicates, data inputs and other private writers.
[Full original RTL equivalence remains open](cold/direct/NATIVE_HW.md#register-writers-private-sram-ports-and-shared-responses).

Run `make check-boom-source` after qualification to recompile 46 source
proof modules, check the twelve staged inputs, compare the original
hierarchies with the SSA headers and run [mutation tests](tests/test_boom_source.py).

The [strict Lean audit](benchmarks/boom64-soc-axioms.json) found
**zero local or native evaluation axioms** across 3,175 theorem roots. It checks all 180
bank equalities, both tile imports and the 64-hart trace theorems.
[Resolution replay](formal/GateResolve.lean) and
[reusable bit proofs](formal/GateReuse.lean) turn solver hints into
kernel-checked proof terms. `CIRCTSSA.Shell.Verified.qualified64` reaches 957 local
modules and only the standard Lean axioms `propext`, `Classical.choice`
and `Quot.sound`. The paired qualification was incremental. See
[reproduction and scope](cold/direct/NATIVE_HW.md#64-hart-soc-trace-and-axiom-audit).
The remaining trust includes selecting source spans, associating names
with state slots, and the Slang and CIRCT transformations used to capture
and normalize the rest of the design. The codec theorem covers the new
binary format. Rendering and file I/O have executable checks. The result compares visible
traces under a shared first reset. Discarded padding, unused internal
state and invalid RAM data can differ between the exports.
ISA refinement, coherence and liveness are separate questions.

Use `--backend hw` for a fresh paired proof of the ordinary spec inside
the build. The deterministic spec requires `--backend hw-only`, which
runs the 67 product checks without generating a FIRRTL reference.
Run `make verify-boom-soc` for the paired trace or `make verify-boom-axioms` to include the audit.

Run `FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 make bench-hw-full`
for [matched 67-module cold builds](cold/chipyard/GENERATORS.md#native-hw-full-verification).
Across [three pairs](benchmarks/boom64-hw-full-8.json) the median
JVM-free build took 11.249 s and Scala took 36.912 s.
The ratios were 3.28× wall, 2.41× CPU and 1.70× peak RSS. Both frontends
use the same native backend. The paired FIRRTL qualification runs
separately. The 100×, 10× and 10× goals remain open.

Run `make bench-hw-reset` with the same environment for the deterministic
SRAM product. The [matched cold builds](cold/chipyard/GENERATORS.md#deterministic-reset-cold-builds)
took a median 8.587 s native and 34.833 s Scala. The [three pairs](benchmarks/boom64-hw-ports.json)
gave Scala-to-native ratios of 4.06× wall, 2.68× CPU and 1.72× peak RSS.
Native wall time fell 0.9% from the [previous run](benchmarks/boom64-hw-step.json).
The paired reset proofs, axiom audit, boot replay and inference checks
run separately.

### Cold builds on 64 Large BOOM v4 harts

After `cold/sail/setup.sh --lean`, run
`FC_LEAN_MODULES=1 FC_LEAN_JOBS=8 LEAN_NUM_THREADS=1 make bench-generators`.
The [previous three-pair comparison](benchmarks/generators-hw.json) used
the [same 64-hart spec](examples/products/boom64.yaml). Both paths
compile their generators afresh. Scala Chisel generates the reference
CPU tile. Both paths share the native fabric, direct CIRCT lowering,
linked SystemVerilog import and 67 freshly checked Lean 4.29 sources.
The separate Sail suite, simulation and tool installation are outside
the timers. The operating system file cache stays warm. All nine
verified products matched. At that revision automatic selection used
FIRRTL for both BoomTile and NativePlatform. These timings measure the complete
JVM-free build with optimized FIRRTL and the smaller Lean imports.

| Median per product | Cold JVM-free | Cold Scala Chisel | Reuse JVM-free | Scala / cold native |
| --- | ---: | ---: | ---: | ---: |
| Wall seconds | 11.980 | 38.460 | 11.339 | 3.210× |
| CPU seconds | 81.49 | 182.82 | 79.52 | 2.243× |
| Mean busy cores | 6.80 | 4.75 | 7.03 | — |
| Peak RSS in GiB | 2.659 | 3.811 | 2.690 | 1.433× |

The verified build misses the 100× wall and 10× CPU and memory targets.
Peak RSS sums the sampled process group and may count shared pages more
than once. The median native archive compilation took 0.174 s.
Reuse still elaborates, lowers, links and verifies a new product.
See [timing and memory accounting](cold/chipyard/GENERATORS.md#verified-generation-and-archive-reuse).

The [interleaved native comparison](benchmarks/native-revision-hw.json)
measured 12.723 s at `02a0a68` and 12.119 s with
[smaller Lean imports](cold/chipyard/GENERATORS.md#smaller-lean-imports-with-automatic-backend-selection).
Across two builds per revision with identical hardware and generator
archives, wall time changed by -4.7%, CPU time by -3.2% and peak
RSS by -12.5%. The default retains Lean 4.19 compatibility.

## Chipyard CPUs and integrated systems

Shuttle and the Chipyard CVA6 wrapper require [authorized external inputs](LICENSING.md#optional-external-cores).
This also applies to CVA6 presets and protocol examples. Use `make release-source`
to produce a checked, history-free source archive. Keep the original Git history private.

| Command | What it builds | JVM |
| --- | --- | --- |
| `make chipyard-cores` | 64-hart Big Rocket and Large BOOM v4 clusters, Large BOOM v3, VexiiRiscv, Ibex and six Sodor variants | No |
| `make chipyard-native-systems` | 13 native systems with boot ROM, CLINT and PLIC, including mixed Rocket and BOOM | No |
| `make chipyard-native-boom64` | 64 Large BOOM v4 harts on the native coherent fabric with AXI4 memory | No |
| `make chipyard-soc-reference` | 12 integrated ChipyardSystem configurations, including BOOM v3, mixed Rocket and BOOM and VexiiRiscv | Yes |
| `make chipyard-boom64` | 64 Large BOOM v4 harts sharing a coherent memory system, with boot ROM and devices | Yes |
| `make chipyard-all` | All public standalone, native system and Scala reference targets | Yes |

The native integrations compile the pinned CPU configurations on a separate platform with no JVM. BOOM v3 uses 168 Scala-derived or shared generator classes and five specialized constructors. Each Shuttle width uses 129 such classes and two specialized constructors. Vexii evaluates the upstream SpinalHDL pipelines, integer execution plugins, cache arbiters, GShare and TileLink logic. One large CPU component still uses specialized native source. These paths include generator-specific C++ helpers and fixed bundle interfaces. See the [native system guide](cold/chipyard/NATIVE.md) for the remaining ports and verification scope.

For the earlier 64-hart build without a reusable archive, [three paired cold runs](benchmarks/native-system.json) measured **3.103 s native and 32.496 s Scala Chisel** (10.47×). The 100× target requires 0.325 s at this Scala median. Both paths produced identical RTL, platform configuration, boot images and Lean proofs. Run `make bench-chipyard-native` to repeat the comparison.

Run `make bootstrap` first. Select cores with `CY_CORES="ibex sodor5"` on either of the first two targets. Each output in `build/chipyard/` includes RTL, a relocatable file list, a checked Lean 4 proof and a manifest. Integrated systems also include the device tree. The [Chipyard build guide](cold/chipyard/README.md) lists dependencies, supported boundaries, the standalone Sodor adaptations and verification scope.

## Cold builds of 64 Large BOOM or Rocket tiles

Use **`make check-hybrid`** to compile the pinned 64-tile Large BOOM configuration from unchanged upstream BOOM, Rocket, HardFloat and Chisel utility sources without a JVM. The [native frontend](cold/meta/README.md) generates all **192 class specializations**, including BoomCore, ROB, LSU and Rocket CSRFile. The frontend evaluates Scala bundle declarations and Diplomacy edges, constructs annotations and builds MLIR directly from fresh Chisel events. Both upstream builds work with the entire legacy `cold/boom` directory removed. They use no pre-elaborated FIRRTL.

Use **`make check-rocket`** for the [64-hart Big Rocket design](examples/RocketBoundary.scala). It generates all 78 class specializations in the RocketTile hierarchy and writes `RocketCluster.sv` in `build/rocket64/`. With the optional Scala reference installed, `make verify-rocket-scala` compares the hierarchy and runs paired SystemVerilog simulations.

The [native interpreter](cold/meta/interpreter.cpp) can also compile user-defined classes with traits, functions, collections, generator loops and child modules. Try the [multi-file example](examples/RotatingXor.scala) after `make hybrid-tools`.

```sh
target/release/fc module --class RotatingXor --param n=3 --param width=12 \
  examples/RotatingXor.scala examples/Lane.scala
```

[BufferedFanIn](examples/BufferedFanIn.scala) uses the same unmodified Chisel queue, counter and arbiter sources as the tile builds. [Compile the example](cold/meta/README.md#compile-a-multi-file-chisel-generator) with a different payload width, queue depth or number of inputs.

The [shared interpreter](cold/meta/README.md#which-constructors-run-from-scala) executes the Scala bodies of the register files, dispatcher, cache arrays, ten floating-point specializations, TileLink buffers and equal-width widgets. Lean checks the generated read-port arbitration for all request patterns in `make verify-meta`. The frontend implements a Scala and Chisel subset. The pinned tile builds still use configuration-specific C++ constructors for parts of the core, caches, floating-point units and interconnect. Edits outside the interpreted code can be rejected or go undetected. Support for other Scala macros, compiler plugins or third-party LazyModules can require frontend changes.

In [one fresh 64-hart build per path](benchmarks/components-source.json) on an Apple M4 Pro, the JVM-free compiler took **6.458 s**. Scala Chisel took 87.614 s with standard firtool (**13.57×**) and 76.875 s with the same fast CIRCT backend (**11.90×**). These measurements include extraction, generator compilation, elaboration, lowering, linking and Lean 4, using installed tools and downloaded archives. Both direct paths emitted identical events. All three produced byte-identical SystemVerilog and hart-ID proofs.

**The 100× goal remains open.** CIRCT alone took 5.822 s. The paired comparisons with the previous native build showed slightly higher median times for both stages. See [the measurement details and scope](cold/README.md#hybrid-measurements).

```sh
make bootstrap                     # provision CIRCT and Lean 4
make -j3 hybrid-tools              # C++20 tools, Rust driver, pinned Scala source trees
target/release/fc config --expression 'new WithNLargeBooms(2) ++ new WithNBigCores(3)'
target/release/fc config --design examples/RocketBoundary.scala
make check-hybrid                  # compile, prove and import Large BOOM
make check-rocket                  # compile, prove and import Big Rocket
make verify-meta                   # test config, negotiation, standalone modules and source changes
make check-jvm-free                # rebuild native tools in isolation with JVM launchers blocked
make boot-hybrid                   # run an Icarus program on one tile at three hart IDs
```

`make check-hybrid` writes `BoomCluster.sv`, `negotiation.json`, `HartId.lean`, `Diplomacy.lean` and `metrics.json` in `build/hybrid64/`. For either design Lean checks distinct ten-bit hart IDs, disjoint TileLink transaction IDs at the tile's master crossbar and the two-region address decoder. These are properties of the identifiers and negotiated parameters. The report lists all generated classes and an empty ported class set. `make verify-meta` also checks generated fixed-priority arbiters, 132 minimized instruction outputs and all 152 mapped CSR addresses in Lean. These checks leave instruction execution and protocol correctness unproved.

The default `make cold` still builds the [original specialized port](cold/native/README.md) in `build/cold64/`. Both native paths construct MLIR directly and require no GraalVM, pre-elaborated FIRRTL or hardware cache. See the [benchmark protocol](cold/README.md) for measurement boundaries and the [license notices](cold/boom-licenses/README.md) for upstream code.

The following comparisons require a JDK for the independent Scala reference.

```sh
make verify-rocket-scala PROVE=1   # Icarus checks and two Rocket buffer proofs with Z3
make verify-config                 # compare configuration fields and negotiated ports
make verify-datapath               # compare edited sources with a fresh Scala elaboration
make bench-hybrid                  # three clean builds per case, including matched CIRCT
python3 cold/bench.py --hybrid --runs 3 --json build/cold/hybrid.json
make verify-direct                 # compare both native frontends with JVM and firtool
make verify-hybrid-scala PROVE=1   # Icarus and Z3 checks for two BOOM modules
```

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
* **Limits** — These proofs leave the elaborator, the FIRRTL and Lean translations, and CIRCT in the trusted toolchain. They do not establish RTL equivalence, the entire ISA, forward progress, coherence of every attached cache, or internal correctness of the upstream BOOM design.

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

## Licensing

Original Formal Chisel work is licensed under [Apache-2.0](LICENSE).
Upstream ports retain their own terms. Read the [licensing guide](LICENSING.md)
and [NOTICE](NOTICE) before distributing sources, generators or generated RTL.
