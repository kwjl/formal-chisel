# Large BOOM v3

Build one or more instances on the native fabric from the repository root.

```sh
make chipyard-native-systems CY_CORES=boom3 CY_HARTS=2
python3 tests/chipyard_boom3.py
```

The compiler resolves `boom.v3.common.WithNLargeBooms` in the v3 package,
including the Chisel literal issue queue tags and the TAGE-L composition.
It evaluates the upstream cache client constructors and tile bindings. The
v3 tile has ten negotiated TileLink edges with no intermediate queue stages.
It exports nine source IDs, 128-bit data, a 10-bit hart ID, a 32-bit reset
vector and five interrupt inputs. The unbuffered topology matters even though
its external widths match v4.

The supported configuration is fixed to the pinned three-wide, 96-entry
ROB Large BOOM v3. The native system can instantiate 1 through 64 of these
tiles. [large.json](large.json) limits the linked hardware to the supported
parameter values. A different cache geometry or issue width needs a port
update. [annotations.json](annotations.json) lists inline and preservation
targets for this hierarchy.

## Generator coverage

Every build recompiles 173 constructor specializations and instantiates
356 modules per tile definition. The `boom3.json` report records both sets.

* 168 classes use source evaluation or shared native generators. The
  [BOOM v3 interpreter](../../meta/boom3.inc) evaluates the pinned Scala
  execution-lane constructors, including named arguments, defaults,
  `is_nth` selections and the inherited `supportedFuncUnits` method.
  It elaborates the integer and floating-point execution units, register
  read, register files, issue slots and queues, decode tables and the
  floating-point pipeline. The shared frontend also handles the fetch
  buffer, fetch target queue, renaming, dispatch, TLBs and page-table walker.
  C++ generators recognize selected source patterns in the predictor banks,
  cache arrays, miss-handling logic, CSR file and interconnect.
  For example, [the ICache lowerer](../../meta/icache.cpp) expands
  the two source-level SRAM maps into one array per way and bank.
  [The cache generators](../../meta/cache_units.cpp) implement the v3
  replay queue connection and line-buffer arbitration. The shared
  [floating-point helpers](../../meta/execution.cpp) lower boxing,
  unboxing, recoding, IEEE conversion and NaN handling for the selected
  single- and double-precision formats. Constructor linking still depends
  on known class names and parameter relationships.
* Five classes use editable native Chisel sources listed in
  [Main.nch](Main.nch). These are `BoomCore`, `BoomFrontend`,
  `BoomNonBlockingDCache`, `LSU` and `Rob`. Edits to the upstream bodies of
  these classes require corresponding changes in their native ports.
  [Bundles.nch](Bundles.nch) also provides specialized interfaces used by
  both the ports and the source interpreter. Support for Scala and Chisel
  remains specific to the patterns and interfaces used by this configuration.

The one-time migration used the [Chisel source extractor](../../port/Extract.scala)
and [loop and bulk-connection recovery](../../port/lift.py) on the v3 package
at the same boundary as [Elaborate.scala](../../src/main/scala/Elaborate.scala).
The remaining native constructors contain 377 recovered loops. The build
consumes no Scala class files, saved events, FIRRTL or generated RTL.

## Validation

The mutation test changes upstream Scala copies and checks the resulting
SystemVerilog. It exercises the execution lane selection, ALU comparison,
floating-point decoder, issue-slot initialization, register-file bypass,
fetch target queue, branch predictors, cache banks, line-buffer addressing
and replay queue flush closure. It also changes the DCache source range
and checks that Diplomacy rejects the incompatible port.

To check the complete tile against a separately compiled Scala Chisel
reference, use the optional JDK-based test.

```sh
python3 cold/prepare.py
python3 tests/chipyard_boom3.py --oracle
```

This compiles the upstream v3 Scala sources with the same 64-tile CDE
configuration, then compares the full emitted event stream, ordered file
list and every SystemVerilog byte. The test checks one shared tile definition
at the native manager boundary. Integrated fabric checks are described in
[the native system guide](../NATIVE.md).

## Attribution

These sources adapt Berkeley BOOM v3 under `src/main/scala/v3` at
`cf8e6d7ac36bd252ccc2a41767588634228da73b`, Rocket Chip, Berkeley HardFloat,
Diplomacy, CDE and Chisel. See the [pinned source revisions](../../sources.lock),
[BOOM v3 notices](BOOM-notices.txt), [BOOM license](../../boom-licenses/LICENSE),
[SiFive license](../../boom-licenses/LICENSE.SiFive) and
[shared upstream notices and licenses](../../boom-licenses/README.md).
Individual source ports identify the corresponding Scala source locations.
