# Editing the native BOOM generator

This guide describes the default specialized port. See [native metaprogramming and Diplomacy](../meta/README.md) for the JVM-free frontend that generates all 192 class specializations for the pinned Large BOOM tile from upstream sources and native implementations.

The [program](../boom/LargeBoom.nch) selects the top class, lists the native class files and gives constructor parameters for two upstream Scala classes. The compiler is C++20. It reads source on every invocation. There are no generated class files or compiled hardware inputs.

To work on a private copy, use an empty destination.

```sh
make cold-tools
mkdir -p build
cp -R cold/boom build/my-boom
target/release/fc cold --source build/my-boom --out build/my-cluster
```

Change a file under `build/my-boom` and rerun the last command. The compiler starts from the manifest each time. The `input_digest` in the resulting `metrics.json` fingerprints the elaborated circuit. [The source test](../../tests/source.py) changes the valid-bit reset in [IssueSlot](../boom/IssueSlot.nch) and requires changes to both the circuit and the final SystemVerilog.

## What is implemented

The specialized language uses one declaration or statement per line. The program loader accepts full-line `//` comments. [Bundle declarations](../boom/Bundles.nch) precede their uses. Fields can have types `Clock`, `Reset`, `AsyncReset`, unsigned `U32`, signed `S32`, widths inferred by CIRCT (`U` or `S`), another bundle, or a vector like `Vec(24, IssueSlotIO)`. A field marked `flip` reverses its direction. The top level of a class declares directional ports.

For example, [the age-ordered scheduler](../boom/IssueUnitCollapsing.nch) instantiates and connects slots in two loops.

```
for i in 0 until 24 {
  val slots_${i} = Module(IssueSlot)
  slots_${i}.clock := clock
  slots_${i}.reset := reset
}
val issue_slots = Wire(Vec(24, IssueSlotIO))
for i in 0 until 24 {
  connect(IssueSlotIO, issue_slots[${i}], slots_${i}.io)
}
```

* Loops have constant, nonempty, half-open ranges. Identifier and expression interpolation accepts a variable, an optional integer multiplier and an optional offset, as in `${i*2+1}`.
* `Module` constructs a new instance of a class. A class declares its emitted base name with `as`. Multiple classes can share a base name when the Scala generator specialized them differently. The compiler assigns instance targets in postorder and rejects recursive hierarchies.
* `Wire`, `Reg`, `RegInit`, `Mem`, `SyncReadMem` and `memPort` create hardware. Clock and reset arguments are explicit. Named primitives include `bits`, `mux`, `cat`, comparisons, shifts and arithmetic. A literal such as `5.U(3.W)` has an explicit width. A signed literal looks like `(-1).S(8.W)`. Signed widths up to 127 bits are supported.
* `when (condition) {` and `} else {` retain ordered hardware assignments. `:=` connects a value or assigns `DontCare`. The aggregate operations `connect(Type, dst, src)` and `invalidate(Type, dst)` walk each leaf in Chisel connection order. The first accounts for nested flips. CIRCT resolves field references, checks types and infers widths.
* `product(input, inverse, "10??")` selects bit 3 from the input and bit 2 from the inverse. The [PLA generator](pla.h) builds a balanced concatenation tree and AND reduction. The [decoder](../boom/DecodeUnit.nch) uses 169 such terms. A term needs at least one specified bit.
* The current black-box interface covers integer and string parameters. [Annotations](../boom/annotations.json) include the inline plusarg reader source, preservation directives and module inlining requests. Review their names if changing the hierarchy.

[The Scala parser](scala.cpp) reads [BoomRAS](../boom/BoomRAS.scala) and [ForwardingAgeLogic](../boom/ForwardingAgeLogic.scala) from source. It implements a subset of Scala expressions, integer parameters, IO bundles, wires, registers, vectors, loops, `when`, `Mux`, `Cat`, `RegNext` and the operators those classes use. The host supplies inherited integer parameters. The parser targets a named class and assumes the imports and surrounding types from the pinned context. It does not compile Scala libraries or implement the plugin and macro system. [Tests](../../tests/scala.cpp) change loop bounds, widths, operators and source syntax.

## How the port was created

This is a specialization of an upstream Chisel elaboration. The Scala generator already made configuration, macro, Diplomacy, naming and many structure decisions when the migration tool captured the commands. The native program retains those decisions. It supports edits to its source files. Changing an upstream Scala library or selecting a different BOOM configuration requires a new port or additional frontend support. The [source licenses](../boom-licenses/README.md) and [revision lock](../sources.lock) apply.

The optional migration is a **JVM development step**. It is excluded from cold builds and timings. [Extract.scala](../port/Extract.scala) walks the internal Chisel commands and records source positions, types, names, ports and annotations. [lift.py](../port/lift.py) shares structurally identical classes, reconstructs bundles and bulk wiring, recovers balanced loops with affine indices, recognizes decoder products and copies the two Scala classes. It never reads the FIRRTL or event file from a benchmark. Some logic remains straight-line, with Chisel-generated temporaries.

To check reproducibility against the pinned sources, choose a new empty output directory.

```sh
make scala-tools
cold/port/extract.sh
python3 cold/port/lift.py build/reproduced-port
diff -ru cold/boom build/reproduced-port
```

The migration intermediates stay under the ignored `build/native` directory. They can be removed after the comparison. The normal build has no dependency on these tools or files. `make check-jvm-free` rebuilds from the native subset in isolation.
