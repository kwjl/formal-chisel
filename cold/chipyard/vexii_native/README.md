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
  The arbiter records its three client offsets and widths in `fabric.json`.
  For each local source ID, Lean checks that the high bits of the encoded ID
  recover the originating port and the low bits recover its local ID.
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
* The [Scala evaluator](spinal.py) and [typed bit-vector operations](logic.py)
  execute a subset of Scala and SpinalHDL directly from the pinned archives.
  The [component bindings](components.py) evaluate DivRadix, FpuSqrt, two
  StreamFifo instances and nine StreamArbiter instances. Arbitration and lock
  policies come from the Scala call sites. The evaluator handles host loops,
  collections and closures, generated areas, conditional assignments, memory
  ports, and stream and bundle operations.
* The [pipeline elaborator](pipeline.py) discovers payload producers and
  consumers, propagates each use back to its nearest definition and evaluates
  Spinal's StageLink, CtrlLink and Node builders. It handles the fetch, decode
  and execute controllers, three floating-point pipelines and two prefetch
  pipelines. The pinned plugin bindings identify the service endpoints and
  register initialization sites. Missing payload definitions fail the build.
* The [datapath evaluator](datapath.py) executes the RVC decompressor,
  operand and immediate generators, ALU, barrel shifter, ten bit-manipulation
  plugins, atomic ALU and three L1 arbitration areas. A single integer
  execution module serves the early and late stages of both lanes.
* The [integer decoder](decoding.py) reads the instruction masks and
  plugin registrations. Its 73 operations use 81 masks because software
  prefetch splits ORI into several patterns. The build records the table
  in `fabric.json`. [Lean](../../../formal/Decode.lean) proves that each mask
  fits in 32 bits and admits a 32-bit instruction word, and any two entries
  matching the same word identify the same operation. This covers
  the registered integer table, leaving full ISA and RTL equivalence open.
* The [branch predictor](predictor.py) evaluates the GShare plugin's hash,
  4 KiB counter memory, synchronous read and bypass, learning updates and
  initialization from Scala. The fetch and learn service connections use
  the fixed stage and port layout of the pinned core.
* The [TileLink bindings](tilelink.py) follow the fiber's master ordering,
  infer payload shapes from the active CPU interfaces, and instantiate the
  Scala Arbiter, WidthAdapter and ContextAsyncBufferFull. The top generator
  binds interrupts and the memory node, then evaluates ChannelA.compliantMask
  for the output beat width. The supported adapter upsizes single-beat MMIO.
  The compiler rejects a request for multibeat MMIO conversion.

## Limits

One specialized component remains in the [native program](Main.nch).
[VexiiRiscv.nch](VexiiRiscv.nch) contains the main CPU plugin logic,
including dispatch, branch control, floating-point arithmetic, the MMU
and most of the cache controllers. This accounts for most of the design.
The port shrank from 30,973 to 23,180 lines as native evaluation took over
pipeline and execution logic. It retains the upstream topology and resolved
widths. New plugins or changes to this logic require compiler
or port updates. The source bindings support the pinned Scala structure
and rely on native implementations of selected library methods. They
cannot interpret arbitrary Scala macros or SpinalHDL plugins.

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

This optional test requires a JDK, Icarus Verilog and Verilator 5. It compiles the
unmodified pinned SpinalHDL generator for the negotiated memory map.
Icarus compares 16 individual components to the SpinalHDL reference for
4,096 randomized cycles each. Payloads are checked on valid cycles, excluding
unspecified A-channel data, mask and corrupt fields for read-only clients.
The test also compares every 16-bit RVC input, all 81 integer masks on
both execution layers, 2,048 integer writeback vectors and 4,096 operand,
atomic ALU and cache arbitration vectors. These checks extract the relevant
logic from the fresh reference for simulation only. The default JVM-free
test changes upstream expressions and checks the resulting RTL. It also
checks trap suppression and rejects unknown operations and missing payloads.

Each native hart has a reference CPU observing the same bus inputs. The test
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
lifter recovers affine loops and retains only the CPU and manifest.
It removes migrated pipeline links and connects the CPU to the native
plugin generators. To reproduce
the specialized source files in a fresh directory, run

```sh
python3 cold/port/spinal/migrate.py build/vexii-port
for file in build/vexii-port/*.nch; do
    cmp "$file" "cold/chipyard/vexii_native/${file##*/}"
done
```
