# Shuttle tiles

The native system builder accepts `shuttle` and `shuttle3`. Both generate a
`ShuttleTile` with RV64, four 16-bit fetch slots, and respectively two or
three retirement lanes. Build or test from the repository root.

```sh
make hybrid-tools
python3 cold/chipyard/build.py --native-system --cores shuttle shuttle3
python3 tests/chipyard_shuttle.py
```

## What runs on each build

* The [native CDE evaluator](../../meta/config.cpp) reads the pinned
  `WithNShuttleCores` mixin, its auxiliary constructor, the tile and core
  parameters, and Rocket Chip's cache parameters. The outer native system
  replicates the resulting tile and supplies each hart's identity.
* [Native Diplomacy](../../meta/shuttle.cpp) evaluates the cache client
  declarations, connects the width widgets, buffers and crossbar from
  `common/Tile.scala`, and checks the resulting graph against the supported
  hardware. The RAM manager supports 64-byte coherent blocks. The two
  64-bit cache ports feed a 128-bit external port with D-cache source IDs
  0–4 and I-cache source ID 8. The tile has 10 hart ID bits, a 32-bit
  reset vector and interrupt groups of 1, 2, 1 and 1 bits.
* The [native Chisel interpreter](../../meta/interpreter.cpp) executes the
  unchanged Shuttle fetch buffer, data banks, metadata banks and cache
  arbiter. Fetch-buffer imports resolve to the original Scala helpers,
  instruction patterns and immediate constants. The tag array invokes
  the cache's reset method as a closure and instantiates nested banks
  and arbiters. Chisel's Queue, Arbiter and LFSR also run from source.
* The native frontend also evaluates Rocket Chip and HardFloat source for
  the integer ALUs, multiply and divide, compressed instructions, FPU
  decoder, half/single/double arithmetic and format conversions, page-table walker,
  instruction
  TLB, protection checks, TileLink crossbars and buffers. Some of these
  use generator-specific Scala evaluators with restrictions on source
  structure and supported configurations.
* [Main.nch](src/Main.nch) links 20 remaining native source ports to 111
  Scala-derived classes and specializations per width. The two core
  pipelines have separate source bodies. They share the other generators,
  including retirement-dependent bundle fields, trace and frontend wiring,
  and one MSHR source instantiated with four source IDs. The compiler
  builds a fresh hierarchy of 193 or 196 instances. It sends the resulting
  commands to direct MLIR construction and CIRCT and writes the complete
  hierarchy to `ShuttleTile.sv`.

## Scope and validation

These are source ports of the two pinned scalar configurations. The native
compiler does not yet interpret every upstream class unchanged. The
remaining ports cover the core and tile, CSR file, cache and frontend
control, data TLB, FPToInt, ShuttleFPPipe and the external 64-to-128-bit
width converter. Those files and the linked bundle schemas originated
in a one-time migration using the Chisel
command adapter in [Extract.scala](../../port/Extract.scala) and the
constructor, connection and loop recovery in [lift.py](../../port/lift.py).
Source locations appear at the top of the class files. The migration
shared bundle names across widths, factored the width-dependent loops and
MSHR parameters, and removed classes handled by the interpreter. Production
builds use no Scala compiler, JVM, migration data, saved event streams,
saved FIRRTL or previously emitted SystemVerilog.

The default test edits the original Scala for the fetch-buffer depth and
a nested tag bank's stall counter. It checks both changes in the emitted
hardware. It also changes the I-cache ID range and verifies that the
unsupported negotiated port fails. For an independent differential test,
run the following commands.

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
