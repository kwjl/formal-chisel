# Chipyard CPU and system builds

Shuttle, Shuttle3 and CVA6 are [optional external integrations](../../LICENSING.md#optional-external-cores).
Default builds skip them, including Scala reference compilation.

Use the commands below at the repository root. Run `make bootstrap` for the
pinned CIRCT and Lean 4 tools. The native build also needs the usual Rust,
C++ and Make toolchain, curl and Python 3.12 or newer. The first build
downloads revision-pinned sources. It does not need a Chipyard checkout,
a RISC-V cross compiler or pre-elaborated FIRRTL.

```sh
make chipyard-cores
make chipyard-cores CY_CORES="sodor3-single ibex"
make check-chipyard                   # requires Icarus Verilog and vvp
```

For **JVM-free integrated hardware**, run `make chipyard-native-systems`
or `make chipyard-native-boom64`. See the [native system guide](NATIVE.md)
for the 16 supported configurations, hardware differences, boot tests and
matched benchmark. These variants target `NativeSystem` and use their own
output directory under `build/chipyard/native-systems`.

The integrated system reference additionally needs a full JDK, flex and
bison. It builds its own device tree compiler. VexiiRiscv uses a separate
pinned Scala 2.12 and SpinalHDL compilation in a temporary directory.
There is no global sbt installation or change to the system PATH.

```sh
make chipyard-soc-reference
make chipyard-soc-reference CY_CORES="boom3 vexii"
make chipyard-soc-reference CY_CORES=mixed CY_HARTS=4
make chipyard-boom64
make chipyard-all                      # 11 standalone, 13 native systems, 13 reference systems
make check-chipyard-systems            # also lower every system to CIRCT HW
```

## CPU selection

| Name | Standalone, JVM-free | Integrated Scala reference |
| --- | --- | --- |
| `rocket` | Big Rocket, 64 independent tiles | Big Rocket |
| `boom` | Large BOOM v4, 64 independent tiles | Large BOOM v4 |
| `ibex` | RV32 Ibex with instruction and data ports | IbexTile |
| `cva6` | RV64 CVA6 with AXI | CVA6Tile |
| `sodor1`, `sodor2`, `sodor5` | RV32, split memory ports | SodorTile with asynchronous scratchpad |
| `sodor3`, `sodor3-single` | RV32, two ports or one shared port | SodorTile with synchronous scratchpad |
| `sodor-ucode` | RV32, microcoded, one port | SodorTile with asynchronous scratchpad |
| `boom3` | Large BOOM v3 tile | Large BOOM v3 |
| `mixed` | — | Big Rocket and Large BOOM v4 |
| `shuttle`, `shuttle3` | Two-wide and three-wide Shuttle tiles | Two-wide and three-wide Shuttle |
| `vexii` | Two-lane VexiiRiscv tile | VexiiRiscv TileLink |

Every row supports an integrated JVM-free system. The four new standalone
targets each expose a single coherent client with a 128-bit TileLink bus.
The generated `fabric.json` describes the expected manager. Their Lean
checks cover the source-ID space. `mixed` is a system-only selection.

The reference defaults
to one hart, or two for `mixed`. The driver accepts counts from 1 to 64,
subject to each upstream generator's limits. Sodor supports exactly one
hart. Mixed systems have at least two harts and allocate the extra hart
to Rocket for odd counts. The default test matrix covers the table at the
default counts plus `boom` at 64. Larger unrolled configurations can need
more heap than the default. Rocket and BOOM v4 use upstream tile cloning.

## Outputs

After preparing tools with `make hybrid-tools` or `make scala-tools`, the
same driver also accepts a custom output root.

```sh
python3 cold/chipyard/build.py --cores sodor5 --out build/demo
python3 cold/chipyard/build.py --system-reference --cores ibex --out build/demo
(cd build/demo/native/sodor5 && ../../../../.tools/circt/bin/circt-verilog \
  --ir-hw --top=Sodor5Stage --single-unit @filelist.f -o /dev/null)
```

Each configuration is checked in a fresh directory before replacing its
own prior output. Keep user files outside managed output directories.
`native/<name>/`, `native-systems/<name>-<harts>/` and
`systems/<name>-<harts>/` each contain a relative
`filelist.f`, the RTL, Lean proof files and `manifest.json` with the top,
hart count and SHA-256 digests. Use the file list from its own directory.
Compile each system separately. The native top is `NativeSystem` and the
Scala reference top is `ChipyardSystem`. The reference directory also contains `system.dts`, `system.dtb` and
`harts.txt` (ID width followed by tile IDs in configuration order).

## Hardware boundaries

* The native Rocket and BOOM paths use the [existing source frontend](../meta/README.md)
  and expose one TileLink boundary per tile. Their standalone timings apply
  only to that CPU cluster. An integrated system has a different workload.
* Ibex and CVA6 are upstream SystemVerilog cores. The standalone builder
  resolves the pinned Chipyard wrapper settings, source lists and includes,
  then runs CIRCT on the resulting RTL. CVA6 uses the default 256 MiB DRAM
  map with the two uncached host lines. Standalone Ibex retains the wrapper's
  default debug addresses. Integrated Ibex takes its debug addresses from
  the negotiated debug device.
* [Standalone Sodor](sodor.py) specializes the pinned Chisel source for
  the native interpreter, including instruction patterns, lookup tables and
  microcode labels. It uses [machine-mode CSRs](SodorCSR.scala), a direct
  trap vector and external memory. CSR access traps, debug mode, PMP,
  virtualization and HPM are omitted. The three-stage variants advance
  fetch on accepted requests and block a younger memory operation during a
  system trap. UCode accepts interrupts at fetch boundaries. The
  three-stage cores expect synchronous memory, and the other variants
  expect asynchronous memory. The Scala system builds use
  the upstream SodorTile, CSRFile and scratchpad.
* [SystemBuild.scala](SystemBuild.scala) instantiates the upstream
  ChipyardSystem and Subsystem with a local CDE configuration. This covers
  the CPU families, TileLink fabric, clock/reset domains, debug, boot ROM,
  CLINT and PLIC. Main-memory systems include an inclusive last-level cache
  and external AXI memory. Sodor uses its local scratchpad. The boundary
  excludes ChipTop, pads, the simulation harness, external memory models,
  accelerators and optional board peripherals.
* Rocket and BOOM retain the Rocket boot image and its reset wait loop.
  The other systems use a short RV32/RV64 startup program. Preload the payload
  at `0x80000000` in external memory or Sodor's scratchpad. Every hart jumps
  there with its hart ID in `a0` and the embedded device tree pointer in `a1`.
  Ibex starts at `0x10080` and the other portable images start at `0x10000`.

## Checks and source pins

The build checks elaboration with CIRCT and runs Lean with warnings as
errors. The system verifier traces hart IDs from emitted constants through
the nexus to each tile domain. It compares CDE IDs with the DTS and checks
the compiled DTB against the actual ROM. Lean proves that the extracted
sequence is the requested range and the fixed-width IDs are distinct.
The Scala system path uses Python to extract IDs and check structure.
On native nonblocking systems, CIRCT resolves the pin sources and Lean
compares the resulting hart, interrupt and bus routes with the spec.
For native BOOM and Rocket, see the [CIRCT hardware translator](../direct/README.md),
[proof graph](../../formal/Fabric.md) and [Sail and RVFI workflow](../../formal/Sail.md).
For standalone
CPUs the proofs cover Rocket/BOOM ID and Diplomacy properties, Ibex reset
and interrupt-vector separation, CVA6 execute/cache ranges, or Sodor
trap/return address alignment. These are scoped invariants. They do not
prove ISA correctness, cache coherence or whole-system equivalence.

`make check-chipyard` blocks JVM launch during the native matrix, compares
Ibex and CVA6 with their original source hierarchies, and runs RV32 programs
on all six Sodor variants. `make check-chipyard-systems` checks the integrated
matrix with `SYNTHESIS` defined for the Rocket plusarg reader and also tests
the VexiiRiscv launcher. Upstream diagnostics include Ibex's unused integrity
ports, CVA6 simulator constructs, Chisel index-width warnings and device
tree warnings for clock nodes without a register range.

With Verilator 5 available, run `python3 tests/chipyard_ibex_boot.py` after
building the one-hart Ibex system. It extracts the actual ROM from the system
RTL, runs it on standalone Ibex with simulated instruction and data memory,
and checks the first PC, payload jump, hart ID and DTB pointer. Set
`VERILATOR` to use a binary outside PATH. These tests do not boot a complete
system or model its external memory controller.

[system.lock](system.lock) pins Chipyard at `48f904ae` and the additional
generators, including BOOM v3 at `5223e44c`. The benchmark's
[base lock](../sources.lock) supplies Rocket at `8f1e33b2` and BOOM v4 at
`cf8e6d7a` so that Large BOOM v4 matches the standalone benchmark.
Individual black-box source pins are in their generator scripts. Downloaded
archives, Maven artifacts and generated RTL stay outside version control.
Retain the upstream licenses when redistributing these sources or outputs.
