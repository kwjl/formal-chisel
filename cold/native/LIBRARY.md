# Reusable upstream generator library

See the [product generator guide](../chipyard/GENERATORS.md) for the public
`fc` commands, specifications and outputs. This document describes the
`upstream.ir` member of a `ChipyardSystem` generator. Its version marker
is `FCUPIR01`. It carries the pinned BOOM v4 and Rocket generator definitions
needed for multiple products.

## What compilation preserves

The [native library compiler](library_ir.cpp) resolves logical filenames
under four roots.

| Virtual path | Inputs |
| --- | --- |
| `boom/src/main/scala/v4` | BOOM v4 mixins, tile and pipeline |
| `rocket-chip/src/main/scala` | Rocket generators, common parameter definitions and bus components |
| `hardfloat/hardfloat/src/main/scala` | Berkeley HardFloat generators |
| `chisel/src/chisel3` | Chisel utilities from the pinned sources |

It also carries the source primitive `rocket-chip/src/main/resources/vsrc/plusarg_reader.v`.
The [system compiler](../chipyard/generator.py) adds the two parameterized
boundary adapters, the platform fabric and `large.json`. That JSON describes
the supported Large BOOM parameter specialization. The product's actual
tile count and CDE mixin composition are decided at elaboration.

Up to six workers scan the Scala compilation units. The
[Scala lexer](scala.cpp) handles comments and quoted text, validates balanced
delimiters and builds a compact, ordered syntax tree with token spans and
source line numbers. The [configuration compiler](../meta/config.cpp)
also parses the CDE import scope using its own grammar. This preserves the
different operator boundaries used by the two evaluators. Workers publish
their results in sorted virtual path order. Work directory names, timestamps
and scheduling have no effect on the library bytes.

The runtime still uses source spelling. Token spans point into it, source
locations identify assertions, and some C++ helpers match or combine text
slices when recognizing supported constructors. Treat the archive as
containing source code for distribution and licensing purposes.
Each product gets a fresh Chisel event stream, MLIR module, SystemVerilog
output and Lean certificate. The library contains none of these products.

## What happens for each new specification

1. The archive reader checks the expected members and SHA-256 digests. The
   native loader mounts the upstream library under an absolute virtual root,
   indexes its logical paths and source spans, and shares the immutable bytes
   within that compiler process. Requests for missing units under the mount
   fail even if a file of the same name exists on disk.
2. The CDE evaluator reads the stored configuration trees and evaluates the
   requested expression. Case bodies, constructor defaults and references
   to lower-priority mixins run with the new parameters. For example,
   `new WithNLargeBooms(2) ++ new WithNBigCores(3)` gives Rocket IDs 0–2 and
   BOOM IDs 3–4. List order and hart ID order can differ.
3. The [tile frontend](../meta/api.cpp) projects the resolved attachments
   onto each supported tile family. The local boundary uses dense local
   indices. The system linker retains the product's global hart identities.
   The frontend validates supported parameter combinations, evaluates the
   relevant constructors, and negotiates the actual tile boundary.
4. The [grouped evaluator](../meta/regfile.h) reconstructs syntax directly
   from stored spans. [Pattern-based evaluators](../meta/scala.h) share a
   flat token projection for complete library inputs. Computed source
   fragments, product expressions and the fabric are still parsed where
   needed. The [Diplomacy solver](../meta/diplomacy.cpp) recomputes edge
   bindings, transaction ID ranges and widths for the product.
5. The two platform modules use the separate
   [FCMODI01 declaration format](../meta/module_ir.inc). The system build
   combines these with fresh tile RTL and the hand-authored platform
   primitives. [The verifier](../chipyard/native_system.py) checks the linked
   RTL import and runs Lean on the generated obligations before publication.

The mount is local to one native process. A configuration query, a tile
elaboration and a fabric elaboration can each open the same file in a fresh
process. The original upstream checkout can be removed after compilation.
Elaboration still requires the native toolchain, platform linker and Lean
proof templates from Formal Chisel.

Changing the input source requires recompilation. A new supported product
specification requires only elaboration. The library does not turn the
frontend into a full Scala compiler. In particular, resolving a changed
`numRobEntries` via CDE does not imply the native Large BOOM specialization
can generate that hardware. The [frontend coverage](../meta/README.md)
describes where source-specific helpers remain.

## FCUPIR01 encoding

All integer fields are nonnegative base-128 values, seven low bits per byte,
least-significant group first. Bit 7 signals another byte. A byte string is
its length followed by that many bytes. Every offset and length is in bytes.
The outer format is independent of host pointer size and endianness.

| Field | Contents |
| --- | --- |
| Header | Eight literal ASCII bytes `FCUPIR01` |
| Unit count | Number of records |
| Unit record | Logical path, source spelling, Scala tree and CDE tree as four consecutive byte strings |

A tree begins with the number of direct children, followed by their records
in order. For `(`, `[` or `{`, the child record is immediately followed by
its own tree. The closing delimiter is implied. Non-Scala resources have
empty tree fields. Scala files outside the CDE import scope have an empty
CDE field.

* A Scala record stores the gap from the preceding encoded token's end,
  token length and line delta. The running position starts at byte 0 and
  line 1. It advances in preorder through the whole file. Gaps account for
  whitespace, comments and implicit closing delimiters.
* A CDE record stores a byte string for the token spelling followed by its
  absolute line number. This lets the CDE reader reconstruct its distinct
  token groups without running its source lexer again.

The [reader](library_ir.h) limits the library to 256 MiB, 10,000 units,
16 MiB of source per unit and 256 levels of delimiter nesting. It rejects
unknown versions, duplicate or non-local paths, truncated records and
trailing bytes. Trees are decoded on demand. The archive's checksums detect
accidental changes. Use trusted generator inputs because a checksum stored
beside a payload cannot establish its publisher.

## Reproduce the lower-level checks

From the repository root after bootstrapping the toolchain, run

```sh
make hybrid-tools
python3 tests/library_ir.py
```

[The regression](../../tests/library_ir.py) compiles two copies of the same
source tree, checks byte determinism and changes a CDE constructor default
in an isolated copy. The original library continues to yield the original
value. The rebuilt library resolves the edit. The test also compares the
complete BOOM and Rocket event streams and JSON reports against fresh
source elaboration, checks a virtual mount with no backing tree, and
rejects malformed records and accidental filesystem fallback.
