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

* 80 classes come from native metaprogramming and shared generator
  implementations. These include tile and crossbar construction, branch
  predictor composition, queues, arbiters, both TLBs, the page-table walker,
  the return-address stack, forwarding age logic, and shared Rocket and
  HardFloat arithmetic. These implementations interpret selected Scala
  source constructs and use C++ intrinsics.
* 93 classes use editable native Chisel sources listed in
  [Main.nch](Main.nch), including the core, cache controllers, LSU and ROB.
  [Bundles.nch](Bundles.nch) declares the specialized interfaces. Changes
  to upstream Scala bodies for these classes require updating their native
  ports. This is a specialized frontend with partial Scala compatibility.

The one-time migration used the [Chisel source extractor](../../port/Extract.scala)
and [loop and bulk-connection recovery](../../port/lift.py) on the v3 package
at the same boundary as [Elaborate.scala](../../src/main/scala/Elaborate.scala).
The port folds shared constructors, reconstructs 1,217 loops, and replaces
common constructors with the shared native compiler implementations. The
build consumes no Scala class files, saved events, FIRRTL or generated RTL.

## Validation

The test edits the upstream RAS read index and checks for changed final RTL.
It also changes DCache source ranges and verifies that Diplomacy rejects the
incompatible port. To check the complete tile against a separately compiled
Scala Chisel reference, use the optional JDK-based test.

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
