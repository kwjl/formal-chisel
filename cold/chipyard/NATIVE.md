# Native system builds

For a reusable Rocket/BOOM v4 generator with per-product specifications,
see the [JVM-free generator guide](GENERATORS.md). The commands below
target the wider matrix of fixed CPU configurations. The fixed Ibex
and CVA6 targets use one hart each. The [CPU adapter path](CPU_ADAPTERS.md)
supports multiple Ibex and CVA6 harts, coherent TileLink-C and queued
64-bit AXI4 masters alongside Rocket and BOOM v4.

Run from the repository root after `make bootstrap`. The native targets use
the existing native Chisel compiler, C++20, Python, CIRCT and Lean 4. They
require no JDK, sbt, GraalVM, pre-elaborated FIRRTL or generated CPU RTL.

```sh
make chipyard-native-systems
make chipyard-native-boom64
make chipyard-native-systems CY_CORES="boom3 shuttle shuttle3 vexii"
make chipyard-native-systems CY_CORES=mixed CY_HARTS=2
```

The first command builds 13 public configurations into
`build/chipyard/native-systems/<name>-<count>/`. The top is `NativeSystem`.
The Shuttle command requires the [external ports and private compiler](../../LICENSING.md#optional-external-cores). CVA6 also requires an external wrapper.
Use `filelist.f` relative to its directory. Each system is a separate design.
Use `-DSYNTHESIS` for the synthesizable Rocket plusarg reader.

| CPU | Native configurations | Memory interface |
| --- | --- | --- |
| Big Rocket and Large BOOM v4 | `rocket-1`, `boom-1`, `boom-64`, `mixed-2` | Coherent TileLink-C to shared cache and AXI4 |
| [Large BOOM v3](boom3/README.md) | `boom3-1` | Coherent TileLink-C to shared cache and AXI4 |
| [Shuttle](shuttle/README.md) | `shuttle-1`, `shuttle3-1` | Two or three retirement lanes, coherent TileLink-C |
| [VexiiRiscv](vexii_native/README.md) | `vexii-1` | Two execution lanes, coherent TileLink-C |
| Ibex and CVA6 | `ibex-1`, `cva6-1` | CPU adapters to shared platform and AXI4 |
| Sodor | `sodor1-1`, `sodor2-1`, `sodor3-1`, `sodor3-single-1`, `sodor5-1`, `sodor-ucode-1` | 256 KiB scratchpad with preload port |

Rocket, both BOOM versions, both Shuttle widths and Vexii accept 1–64
harts. Mixed systems require at least two and have Rocket at the low IDs.
Ibex, CVA6 and Sodor are single-hart. The explicit
[Scala system reference](README.md) remains available for all 16 configurations.

## Native generator coverage

Each tile specialization is compiled once per build. These paths combine
upstream source evaluation with editable native Chisel constructors.
They target the pinned configurations. Upstream changes to specialized
bodies need a source port update.

| Tile | Evaluated on the native path | Specialized native source |
| --- | --- | --- |
| BOOM v3 | 168 classes including all four predictor banks, issue and register-read variants, floating-point pipeline, instruction cache and MSHRs | Five constructors for BoomCore, BoomFrontend, BoomNonBlockingDCache, LSU and Rob |
| Shuttle, either width | 129 classes including the tile, frontend, BTB, instruction cache, both TLBs, MSHRs, floating-point pipeline, CSR file and TileLink width converter | ShuttleCore and ShuttleDCache per width |
| Vexii | Eight pipelines, compressed and integer decoders, 12 integer execution plugins, operand selection, atomic ALU, L1 arbitration, register files, divider, square root, GShare, streams and TileLink fabric | One component for the remaining CPU logic including branch control, MMU, dispatch, floating-point arithmetic and most cache control |

These counts include shared C++ generators that recognize specific Scala
patterns. The native frontend still relies on specialized bundle schemas.
BOOM v3 retains 454 declarations and Shuttle shares 174 across both widths.
A JVM-free build of the pinned configurations does not establish compatibility
with arbitrary upstream edits or new plugins.

The optional Scala comparisons in `tests/chipyard_boom3.py --oracle`
and `tests/chipyard_shuttle.py --scala` compare full tile RTL with fresh
Chisel builds. The 185 BOOM v3 files and all 136 files for each Shuttle
width matched byte for byte. These tests cover the negotiated native tile
boundary. The [Vexii comparison](vexii_native/README.md) checks all
65,536 compressed input words, both layers of the integer decoder, the
integer execution units, operand, atomic and cache arbitration logic,
and 16 other components. Lean checks that each of the 81 integer masks
admits a 32-bit instruction word and that overlaps select the same operation.
A separate test runs an upstream SpinalHDL CPU beside each native hart.
TileLink transfers matched through the dirty cache-line handoff at cycle 4,283.

```sh
make scala-tools
python3 tests/chipyard_boom3.py --oracle
python3 tests/chipyard_shuttle.py --scala
python3 tests/chipyard_vexii_native.py --oracle   # also needs Icarus and Verilator 5
```

See [Shuttle notices](shuttle/README.md) before redistribution. The pinned
Shuttle archive lacks a top-level license file.

## Hardware scope

This is a separate implementation of the system around the selected CPUs.
The upstream ChipyardSystem uses a different interconnect, inclusive LLC,
clock domains, debug module and peripheral set. Whole-system equivalence
has not been established. The native systems use a single clock, active-high
reset, a single external interrupt, and a 100 MHz timebase assumption.
They omit the debug module, external MMIO port, pads and harness.

* The native CDE evaluator checks the requested Rocket and BOOM constructor
  arguments. The compiler specializes one tile of each type per build.
  [Fabric.scala](Fabric.scala) binds the client nodes to a TLXbar. The
  native Diplomacy solver computes the port order, widths, ID allocation
  and address ranges in `fabric.json`. The linker binds tile inputs and
  outputs to those ports. Each instance gets its own hart ID.
* [NativeFabric.sv](NativeFabric.sv) overlaps TileLink requests on
  independent 64-byte lines. Each outstanding Grant has its own sink.
  The default eight contexts include one reserved for writebacks.
  Under contention, each acceptance gives the other channel priority.
  Each channel rotates its own hart mask. This bounds competition for a
  continuously eligible request even during a stream of dirty releases.
  A last-owner table reduces probes.
  Collisions trigger probes of potential owners. Dirty data is written
  back before a conflicting read. The controller retains the physical
  client and its local source ID while servicing a request. It does not
  put the negotiated global source ID on the external bus. Coherent RAM
  must accept writebacks. Monitor the sticky `fault` output for writeback
  and protocol failures. Uncached TileLink arithmetic and logical AMOs are
  unsupported.
* [NativePlatform.scala](NativePlatform.scala) elaborates the negotiated
  address decoder, boot image and a direct-mapped 16 KiB write-through
  cache with 16-byte sectors. [NativeMemory.sv](NativeMemory.sv) issues
  concurrent aligned two-beat bursts on the 64-bit `mem_axi4_0_*` port.
  Echo the four-bit ARID and AWID on R and B. [NativeResponses.sv](NativeResponses.sv)
  routes hits and tagged refills. Use private backing memory. External
  writers cannot invalidate cached sectors. The [Lean proof](../../formal/Fabric.md)
  follows Get and AcquireBlock beats through this cache to D and proves
  eventual retirement given fair, conforming clients and RAM. The fixed one-hart Ibex and
  CVA6 adapters retain [NativeAXI.scala](NativeAXI.scala). For cached SMP
  CVA6 use [the reusable preset](CPU_ADAPTERS.md#coherent-write-through-cpus).
* The Ibex and CVA6 adapters wrap the pinned upstream SystemVerilog
  cores. Sodor uses the [standalone adaptations](README.md#hardware-boundaries)
  and elaborates the CPU, boot ROM, scratchpad and MMIO routing together
  in [SodorSystem.scala](SodorSystem.scala).

Preload code at `0x80000000` before releasing reset. Main memory is 256 MiB.
On Sodor, use physical `preload_address`, `preload_data` and byte strobes
`preload_mask` while in reset. The ROM at `0x10000` passes the hart ID in
`a0` and DTB address in `a1`, then jumps to the payload. Ibex starts at
offset `0x80`. CLINT is at `0x02000000` and the one-source PLIC is at
`0x0c000000`. The source and binary device trees are emitted alongside
`bootrom.bin`.

## Checks

```sh
make check-jvm-free                # rebuild compilers and the new systems plus BOOM-64 in isolation
make check-chipyard-native-systems # requires Icarus and vvp
make boot-chipyard-native          # requires Verilator 5
make verify-direct                 # includes Scala oracle checks
```

Each normal native system build runs CIRCT's SystemVerilog importer and
Lean. `Platform.lean` specializes the hart ID theorem to extracted tile
bindings and verifies capacity and pairwise separation of source ranges
and address windows. Vexii checks the uncached and coherent partitions,
the internal clients' source ranges and the return route for every local
source ID. Shared systems check the memory credit, tag and sink widths
and snoop mask and include the [line and reservation model](../../formal/Nonblocking.lean).
The [fabric proofs](../../formal/Fabric.md) check the nonblocking RTL,
including slot exclusion, reservations, AMOs, owner handoff, the generated
shared cache and the AXI4 scheduler. The proofs establish progress under
explicit client and RAM fairness conditions. Fixed Ibex, CVA6 and Sodor
systems retain their scoped CPU proofs. The source extraction, hardware
linker and RTL matching remain trusted. Large BOOM v4 also has
[private cache proofs](../../formal/Fabric.md) with explicit interface
hypotheses. See [Sail and RVFI](../../formal/Sail.md) for BOOM and Rocket
integer checks. Whole-processor ISA refinement and complete protocol
compliance remain open.

The native system regression blocks Java launch and lowers the 13 public systems
through CIRCT HW. It checks all six Sodor programs and the CVA6 bridge,
exercises the manager at 1, 2, 3 and 64 ports, and runs dirty-line handoff
programs on Rocket, BOOM v3 and v4, Vexii and a
mixed pair. Both Shuttle variants can be tested with the external inputs. The optional
Verilator target checks AXI stalls, cache hits, writes and error responses.
It boots the eight one-hart AXI systems and the two-hart mixed system,
reads the DTB magic through the reset argument and sets each hart's software
interrupt. A 64-hart boot is outside this simulation suite.

## Matched 64-hart cold benchmark

This section records the earlier direct source workflow. The
[reusable generator benchmark](GENERATORS.md#measuring-cold-compilation-and-generator-reuse)
also includes archive creation, product spec binding and the extended
platform proofs. Its reuse runs are measured separately.

`make bench-chipyard-native` runs three alternating pairs in fresh
processes. Both sides use the same native platform and direct CIRCT
pipeline. Only the Large BOOM tile frontend changes. The Scala side
recompiles the pinned generator sources with `prepare.py --force`. The
native side extracts fresh source trees and runs the installed native
compiler with JVM launch blocked. Both include generation, lowering,
linking, RTL import and Lean. Installed compilers, SDKs and downloaded
archives are prerequisites. The timings exclude building the compiler
executables, network downloads, synthesis and simulation. The benchmark
checks the SHA-256 identity of the complete RTL file list and contents,
fabric graph, ROM, DTS, DTB and proof before reporting any ratio. Both
paths now compile the fabric while CIRCT lowers the tile. They join
before linking and verifying the complete system.

| Local wall time in seconds | Run 1 | Run 2 | Run 3 | Median |
| --- | ---: | ---: | ---: | ---: |
| Native | 3.150 | 3.103 | 3.045 | 3.103 |
| Scala Chisel | 32.764 | 32.301 | 32.496 | 32.496 |

The [three paired runs](../../benchmarks/native-system.json) on an Apple
M4 Pro measured **10.47×** for the 64-hart Large BOOM v4 system. The
100× target would require 0.325 seconds for the complete native build.
Native generation and lowering took a median 1.870 seconds. Linked RTL
import and Lean verification ran concurrently and took a median 1.092
seconds. Each of these phases exceeds the entire 100× budget. Phase
medians are computed independently.

The preceding measurements were 4.708 seconds native and 39.419 seconds
Scala (8.37×). The runs were taken at different times. This comparison
cannot isolate the compiler changes. The RTL digest changed from that run
because register assignments now use separate clocked blocks. The outputs
from both frontends matched in every new pair. The benchmark writes
`build/chipyard/bench-system.json` on each run.

## Direct CIRCT measurements

The direct builder interns declaration names before parallel construction
and prepares aggregate names and node attributes during inference. The fast
path uses an [adapted CIRCT intermodule dead code elimination pass](../direct/dce.h)
that scans modules in parallel and uses a compact liveness worklist. The
simulation path keeps the upstream pass.

[12 alternating pairs](../../benchmarks/native-system-direct.json) compared
the direct process against commit `f6902ac` on freshly generated BOOM events.
All 220 output files matched. Median wall time decreased from 1.989 to 1.652
seconds (16.95%). MLIR construction fell from 248 to 140 ms. Passes including
export fell from 1,646 to 1,432 ms, including a decrease from 223 to 94 ms
in intermodule dead code elimination. [The measurement script](../direct/bench.py)
excludes the frontend, system assembly, linked verification and Lean from
these individual backend measurements.

[check-sv](../direct/check-sv.cpp) imports and verifies Moore IR in memory
using the same CIRCT library. The driver falls back to the CLI for SDKs
without ImportVerilog or when `CIRCT_VERILOG` is set.

For the integrated BOOM v4 systems both frontends now request
`--separate-always` during tile lowering. This keeps Slang's dataflow
analysis from processing thousands of local variables in one procedure.
In [six alternating pairs](../../benchmarks/native-system-linked.json) on the
same 64-hart system, median linked import time fell from 1.614 to 1.132
seconds. The tile file grew from 12.31 to 13.71 MB. The fast and release
pipelines emitted identical sets of 220 files with this option. It is off
by default for standalone builds, including the 12-pair direct benchmark
above.

These figures cover the native platform and its shared tile boundary.
Whole ChipyardSystem builds have a different scope.
