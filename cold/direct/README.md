# Direct CIRCT backend

Every product elaboration constructs a fresh hardware hierarchy. The
[frontend](../meta/README.md) writes its types, ports, annotations, instances
and statements into a temporary FCB1 event stream. FCB1 describes **one
resolved design**. Changing a product parameter requires elaborating the
generator again. The reusable generator artifact lives upstream of this step.

[The builder](ir.h) creates FIRRTL dialect operations through the CIRCT C++
API in one MLIR context. There is no textual FIRRTL pass between generator
and backend. It creates module signatures first, builds bodies in parallel,
and verifies the initial IR. The fast path shares eligible private definitions
within this process. It retains each instance and distinguishes annotations,
parent references, unresolved widths and mixed reset networks. No hardware
is reused across products.

## Pipeline choices

* `release` runs the stock FIRRTL pipeline with the pass verifier enabled.
  Use it as a correctness reference for the optimized path.
* `fast` runs the [specialized pass sequence](pipeline.h) for the supported
  FCB1 operation and annotation set. This includes width and reset inference,
  scalarization, combinational loop checks, constant propagation, dead code
  elimination and lowering through HW and SV. The initial verifier still runs.
  The release profile adds verification after individual passes.
* `icarus` preserves simulation initialization and emits RTL suitable for the
  Icarus regressions. Expect differences from synthesis output.
* `--separate-always` requests separate clocked blocks at export. The
  integrated Large BOOM v4 path uses this option for both frontends to
  [reduce the later linked Verilog import time](../../benchmarks/native-system-linked.json).

The product driver consumes the split files in `filelist.f` order. It handles
system assembly, linked verification and Lean outside the direct process.
[The native system guide](../chipyard/NATIVE.md) describes those checks.

## Width inference

Large tiles contain many fully typed bulk connections. Traversing all their
fields in the constraint solver is expensive even when both sides already
have fixed widths. [WidthSlice](width_slice.h) builds a private circuit
containing the original module interfaces and operations needed for the
width problem. Each worker collects one module's operations. It keeps all
producers with unresolved widths, the connections that constrain them,
and mux selector constraints. A missing concrete producer contributes
its exact type through a private wire. Both arms of a conditional contribute
constraints, independent of run-time selection.

CIRCT runs its own width solver and verifier on this graph. On success the
pass transfers inferred result and port types and applies implicit truncations
to the original operations, preserving signedness. Any diagnostic, unsupported
structure or unsized literal causes the pass to use stock inference on the
unmodified circuit. Subsequent passes consume the full original hardware.
[The preparation pass](prepare.h) interns declaration names and attribute
dictionaries concurrently, using snapshots taken before inference.

[The direct tests](../../tests/direct.py) compare fast and release output,
exercise signed and unsigned conditional narrowing across module boundaries,
and check rejection of unconstrained widths and combinational loops. Run
`make verify-direct` with the Scala reference toolchain available.

## Reproducing the direct measurement

Build the direct executable at commit `ee852e7` using the same SDK and retain
it at a separate path. From the current checkout with upstream inputs and
tools installed, run

```sh
python3 cold/direct/bench.py --system-tile --pairs 16 \
  --baseline /path/to/previous/direct \
  --baseline-commit ee852e79c113bbf99ee0474ce1fd29e764179653 \
  --out build/direct-widths.json
```

[The paired report](../../benchmarks/native-system-widths.json) covers the
Large BOOM v4 tile in the 64-hart configuration. Every process gets freshly
elaborated events and an empty output directory. The script alternates
order, compares every event digest and every emitted file name and byte,
and records all timings. Direct wall time includes process startup, MLIR
construction, verification, passes and split export. It excludes frontend
compilation, source extraction, system assembly, linked import and Lean.
Use the system benchmark to measure an end-to-end product build.

In these 16 pairs all 220 files matched. Width inference was quicker in
every pair, with median time falling from 97.25 to 41.60 ms. The direct
process median moved from 1,874.24 to 1,855.67 ms. Only eight pairs showed
a wall-time reduction, so the measured phase gain is more consistent than
the small change in total process time.
