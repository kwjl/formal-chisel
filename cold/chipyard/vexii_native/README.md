# VexiiRiscv native TileLink generator

```sh
make chipyard-cores CY_CORES=vexii
make chipyard-native-systems CY_CORES=vexii CY_HARTS=2
python3 tests/chipyard_vexii_native.py
```

The upstream CPU uses SpinalHDL. Chipyard's Chisel wrapper normally invokes
sbt to create a Verilog black box. This native build constructs a Chisel
hierarchy with a two-lane RV64 core, I/D caches, coherent TileLink client,
FPU, MMU, predictors, register files and the bus arbitration logic. Every
build compiles native generator source, creates the hardware in memory
and lowers it through CIRCT. It needs no JDK, sbt, Spinal installation,
saved generator commands, FIRRTL or previously emitted Verilog.

* [The frontend](__init__.py) reads the pinned VexiiRiscvTile and black-box
  wrapper. It binds the Chisel connections, interrupt indices, conditional
  acquire mask, release alignment and two TileLink source ranges. The
  native Diplomacy graph allocates each hart's 15 IDs. The cache uses local
  IDs 8 through 14. The manager directs probes to 8. The build checks the
  wiring and uses Lean to prove capacity and separation of the two ranges.
* The register-file generator reads the scopt actions, plugin depths,
  memory options and zipped port assignments in the pinned upstream
  Scala sources. [regfile.py](regfile.py) specializes the asynchronous
  memories. It uses one RAM for the floating-point file. Integer writes
  use separate data banks and XOR-encoded last-writer tags.
* The physical memory attribute (PMA) generator compiles three Chisel
  decoders for the actual negotiated ranges. Fetch requires executable
  memory. The L1 data path requires tracked memory. The uncached path
  recognizes all mapped addresses. The [source mutation test](../../../tests/chipyard_vexii_native.py)
  changes an executable bit and checks that the emitted hardware changes.

## Limits

The [native program](Main.nch) uses 18 specialized Spinal component ports
for the remaining logic, including the execution plugins in
[VexiiRiscv.nch](VexiiRiscv.nch). These retain the upstream plugin topology
and resolved bit widths. A change such as a third execution lane needs
new generator support. This frontend cannot run arbitrary SpinalHDL
plugins. It implements just the pinned wrapper's Chisel constructs.

Like the Chipyard wrapper, the two-lane specialization fixes reset at
0x10000 and ties the supervisor external interrupt low. The wrapper's
undriven rdtime input is tied to zero. The native system supplies the
machine timer interrupt and memory-mapped CLINT. The source migration
preserves synthesizable assignments and memory operations. Simulation
assertions and debug metadata from Spinal are omitted, and unspecified
literal bits are resolved to zero. Boot and coherence tests exercise
programs on real CPU instances. They do not prove ISA equivalence.

## Behavioral comparison

```sh
python3 tests/chipyard_vexii_native.py --oracle
```

This optional test requires a JDK and Verilator 5. It compiles the
unmodified pinned SpinalHDL generator for the negotiated memory map. Each
native hart has a reference CPU observing the same bus inputs. The test
compares TileLink valid signals, ready signals during requests and the
applicable payload fields on each cycle. It masks the unused data of
non-data messages and applies the Chipyard wrapper's address alignment
and acquire mask. Both harts matched through the dirty-line handoff at
cycle 4,283.

## Source and reproduction

[The source pins](../vexii_sources.py) identify the upstream CPU and
Chipyard wrapper. The native sources adapt SpinalHDL/VexiiRiscv
`b9f015acde910a75612e6598f56567fb549e4604` and the SpinalHDL library
`fc89224e30e9122905da5b706fd5d1ee02332489`. See
[LICENSE.vexii](LICENSE.vexii) and [LICENSE.spinal-lib](LICENSE.spinal-lib).
The build copies these notices and the pinned wrapper license to its
output directory.

The optional [migration](../../port/spinal/migrate.py) uses a JDK and
the [pinned reference dependencies](../vexii.py). A custom Spinal phase
walks typed Scala component objects before Verilog emission. It maps
partial assignments to slices, conditional updates to Chisel control
flow, and masked stores to independently writable lanes. The offline
lifter recovers affine loops, removes the migrated register files and
replaces PMA logic with calls to the native generator. To reproduce
the specialized source files in a fresh directory, run

```sh
python3 cold/port/spinal/migrate.py build/vexii-port
for file in build/vexii-port/*.nch; do
    cmp "$file" "cold/chipyard/vexii_native/${file##*/}"
done
```
