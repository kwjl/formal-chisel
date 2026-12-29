# Shuttle tiles

This optional integration needs [external inputs](../../../LICENSING.md#optional-external-cores).
The native system builder accepts `shuttle` and `shuttle3`. Both generate a
`ShuttleTile` with RV64, four 16-bit fetch slots, and respectively two or
three retirement lanes. Build or test from the repository root.

```sh
export FC_EXTERNAL_CORES=/absolute/private/core-inputs
make hybrid-tools
cold/native/build.sh --with-shuttle
python3 cold/chipyard/build.py --native-system --cores shuttle shuttle3
python3 tests/chipyard_shuttle.py
```

## What runs on each build

* The [native CDE evaluator](../../meta/config.cpp) reads the pinned
  `WithNShuttleCores` mixin, its auxiliary constructor, the tile and core
  parameters, and Rocket Chip's cache and branch predictor parameters.
  The outer native system replicates the resulting tile and supplies each hart's identity.
* The external native Diplomacy adapter evaluates the cache client
  declarations, connects the width widgets, buffers and crossbar from
  `common/Tile.scala`, and checks the resulting graph against the supported
  hardware. The RAM manager supports 64-byte coherent blocks. The two
  64-bit cache ports feed a 128-bit external port with D-cache source IDs
  0–4 and I-cache source ID 8. The tile has 10 hart ID bits, a 32-bit
  reset vector and interrupt groups of 1, 2, 1 and 1 bits.
* The [native Chisel interpreter](../../meta/interpreter.cpp) runs the
  upstream tile wiring, frontend, instruction cache, branch predictor,
  fetch buffer, floating-point pipe, data and metadata banks, cache arbiter
  and MSHR file. It resolves imported helpers, calls methods on Chisel
  bundles and elaborates nested modules. These include Rocket Chip's
  branch history table and pseudo-LRU replacement logic. The 64-to-128-bit
  TileLink converter uses the negotiated edge parameters and evaluates the
  width widget and mask generation logic from Scala.
* The native frontend also evaluates the Scala sources for the four
  miss-status entries, I/O handler, probes and writeback, integer ALUs,
  multiply and divide, compressed instructions, CSR file, FPU decoder,
  half/single/double arithmetic and conversions, page-table walker,
  instruction and data TLBs, protection checks, TileLink crossbars and
  buffers. The [translation evaluator](../../meta/nbdtlb.cpp) runs
  Shuttle's single-port data TLB from `dmem/TLB.scala` with Rocket Chip's
  entry methods. The Chisel interpreter constructs the TLB's port bundles.
  Some use generator-specific evaluators with restrictions on source
  structure and supported configurations. For instance, the Rocket Chip
  CSR evaluator reads Shuttle's custom `marchid` from `exu/Core.scala`.
* External `Main.nch` links two remaining native source ports to
  129 Scala-derived classes and specializations per width. The compiler
  builds a fresh hierarchy of 193 or 196 instances. It sends the resulting
  commands to direct MLIR construction and CIRCT and writes the complete
  hierarchy to `ShuttleTile.sv`.

## Scope and validation

Support covers two pinned scalar configurations. The remaining source ports
are `ShuttleCore` (one body per width) and `ShuttleDCache`.
They use 174 shared external bundle schemas in `Bundles.nch`. These files originated
in a one-time migration using the Chisel command adapter in
[Extract.scala](../../port/Extract.scala) and the constructor, connection
and loop recovery in [lift.py](../../port/lift.py). Source locations appear
at the top of the class files. Production builds use no Scala compiler,
JVM, migration data, saved event streams, saved FIRRTL or previously
emitted SystemVerilog.

The default test edits upstream Scala in a temporary directory and checks
the generated hardware at both widths. It changes fetch-buffer depth,
a nested tag bank's stall counter, the hazard counter in all four miss
handlers, instruction field selection in the floating-point pipe, branch
predictor invalidation, instruction cache response logic, tile wiring,
`marchid`, the frontend fetch stride, and both the command width and miss
logic of the data TLB. It also changes the I-cache ID
range and checks that negotiation rejects the unsupported port. Run the
following commands for an independent differential test.

```sh
make scala-tools
python3 tests/chipyard_shuttle.py --scala
```

The optional test compiles upstream Shuttle with Scala Chisel and the
same tile boundary as the native build. It runs both through the same
CIRCT profile and compares the file list and every emitted module byte.
This comparison covers the tile. The surrounding native system has its
own platform tests and Lean obligations.

## Attribution and license files

The modified hardware source in this directory derives from
[UC Berkeley Shuttle at cb9313d](https://github.com/ucb-bar/shuttle/tree/cb9313d03637ca52d0ccf27ac8e986a0d454befb)
and its Rocket Chip, Berkeley HardFloat, Chisel, CDE and Diplomacy
dependencies. The [Chipyard lock](../system.lock) identifies Shuttle.
The [source lock](../../sources.lock) and [Maven lock](../../maven.lock)
identify the dependencies.

The pinned Shuttle archive has no top-level license file. The upstream
headers of `dmem/DCache.scala`, `dmem/Bundles.scala` and `dmem/TLB.scala`
each say “See LICENSE.Berkeley for license details.” The repository
includes Rocket Chip's [LICENSE.Berkeley](../../boom-licenses/LICENSE.Berkeley).
The [dependency notices](../../boom-licenses/README.md) identify the
other license texts, including
[SiFive](../../boom-licenses/LICENSE.SiFive),
[Berkeley HardFloat](../../boom-licenses/HardFloat.LICENSE),
[HardFloat source notices](../../boom-licenses/HardFloat-notices.txt)
and [Chisel](../../boom-licenses/Chisel.LICENSE).
