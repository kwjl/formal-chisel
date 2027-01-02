---
name: formal-chisel-public-core
description: Build, port, configure or verify public RISC-V cores and Chisel modules in Formal Chisel. Use for upstream BOOM, Rocket, Chipyard, reusable .fcgen products, open RTL adapters and matched JVM-free benchmarks. Use the private workflow for restricted sources, specifications or integration details.
---

# Public core integration

Work from the Formal Chisel checkout with `cold/chipyard/generator.py` and `Makefile`. Use the requested revision and top. Record the source pin, license and required notices before redistributing any code or generated artifacts. Public access alone says little about redistribution. Keep nonpublic patches, specs, devices and results in the private workflow even for an open CPU.

## Choose the boundary

| Requested deliverable | Route |
| --- | --- |
| Parameterized Chisel class or upstream submodule | Compile the explicit Scala file set with its child classes. Supply inherited numeric fields and constructor parameters in a `module` spec. |
| Configurable Rocket / Large BOOM v4 SoC | Compile `ChipyardSystem` once. Elaborate `system` specs into `NativeSystem` with external AXI RAM. |
| Ibex, CVA6, public RTL or compiled Chisel CPU | Repeat `--cpu-adapter` with `ibex`, `ibex-tlc`, `cva6` or a descriptor. Match the word, coherent TileLink-C or 64-bit AXI4 contract in `cold/chipyard/CPU_ADAPTERS.md`. |
| Existing BOOM v3, Shuttle, VexiiRiscv, CVA6 or Sodor variant | Choose a fixed native build from [core ports](references/ports.md). These have separate frontends and integration limits. |
| New processor, RTL delivery or unsupported Scala | Follow [core ports](references/ports.md) to check the real boundary, implement the missing adapter or extend the evaluator and test it. |
| Previously compiled, trusted generator | Inspect it and start at elaboration. A spec change needs no generator recompilation. |

Use the checkout's `cold/chipyard/GENERATORS.md` for the spec schema and `cold/meta/README.md` for supported Scala. Provision missing tools with `make bootstrap` and `make hybrid-tools` on a network-enabled setup. Both can acquire public dependencies. Reuse installed tools offline.

## Compile once and vary the hardware

This example uses the BOOM revision in `cold/sources.lock` and its prepared source tree. Use a fresh output directory so an experiment leaves existing products intact.

```sh
fc=target/release/fc
mkdir -p build
work=$(mktemp -d build/public-core.XXXXXXXX)
"$fc" compile-generator --top BoomRAS \
  --sources .tools/upstream/boom/src/main/scala/v4/ifu/bpd/ras.scala \
  --output "$work/ras.fcgen"
"$fc" inspect-generator "$work/ras.fcgen"
for depth in 16 32
do
  "$fc" elaborate "$work/ras.fcgen" --spec "examples/products/ras$depth.yaml" \
    --out "$work/ras$depth" --emit systemverilog --verify lean4
done
```

Check `ports.json` against the intended design. Here the read and write indices grow from four to five bits while both address ports stay at 40 bits. The example specs constrain both indices and the read address in Lean. Check the write address directly or add `io_write_addr: 40` under `portWidths` in a copied spec.

An empty explicit signature can still use inherited parameters. For a new module, add independent `portWidths` requirements to the spec and check a meaningful structural or behavioral change. Use `examples/products/xor-small.yaml` as a starting point.

For a system, use the same `fc` and `work` setup.

```sh
"$fc" compile-generator --top ChipyardSystem --sources .tools/upstream \
  --output "$work/system.fcgen"
"$fc" inspect-generator "$work/system.fcgen"
"$fc" elaborate "$work/system.fcgen" --spec examples/products/mixed.yaml --out "$work/mixed"
"$fc" elaborate "$work/system.fcgen" --spec examples/products/boom64.yaml --out "$work/boom64"
```

Use either ordered `cores` groups or `config` with `WithNBigCores` and `WithNLargeBooms`. The rightmost CDE mixin gets the lowest IDs. Check `cde.json`, `fabric.json` and `system.dts` together. Verify hart IDs, TileLink port permutation, source ranges, RAM and cache geometry. Supported compositions have 1–64 harts with fixed tile microarchitectures. The fabric supports one manager and an optional compiled MMIO peripheral. Stock Chipyard harnesses and arbitrary LazyModules need separate integration.

## Verify the requested claim

For registered CPUs select a family in `cores` or use
`new WithNAdapterCores("Ibex", 2)`. Verify `cpu-ports.json` and run
`make verify-cpu-adapters`. Use `make boot-cpu-adapters` for the Ibex/Rocket
boot and the same public model delivered through a local descriptor.
For TileLink-C or nonblocking AXI4 run `make verify-protocol-adapters`
and `make boot-protocol-adapters`. Check probe IDs by negotiated slot and
`system.axiDepths` by family. Set `system.interconnect.transactions`
to 4, 8 or 16 for the shared fabric. Ensure backing RAM echoes IDs.
Use `cva6-smp.yaml` for cache-enabled CVA6 and check the snoop mask,
contended AMOs and LR/SC. Plain `axi4` lacks those extensions. Check
each master's cache and atomic contract before claiming SMP support.

- Use `manifest.json` for the top, RTL order, proof names and digests. Run consumers from the product directory with `filelist.f`. Confirm the output has the requested top and parameters.
- `fc elaborate` performs linked CIRCT import and Lean 4 checks. Explain the proven properties, such as interface widths or ID and address separation. Require simulation or differential evidence for behavioral claims. A stub only validates the wrapper.
- For BOOM v4 or Big Rocket integer behavior use `make verify-sail` and `formal/Sail.md`. Separate bounded single-hart sequence refinement from universal ALU and conditional memory results. Prefer a complete CIRCT module with an exact interface in `formal/modules.json` for new RTL proofs. Document remaining projections and any unsupported operations.
- For generator changes run `make verify-generators`. For a JVM-free claim use `make check-jvm-free`. Select adapter tests from [core ports](references/ports.md) when the boundary changes.
- For a requested 64-hart Large BOOM comparison use `make bench-generators` with the Scala reference provisioned. Report cold medians including generator compilation, separate archive reuse, matched payload hashes, verification scope and exclusions from `build/chipyard/bench-generators.json`. The reference requires a JVM. Never count a cache hit or reuse as cold.
- For FIRRTL-free homogeneous Large BOOM v4 select `fc elaborate --backend hw-only` and check both `backend.json` stages. Require all 67 Lean modules. Run `make verify-native-hw` for paired proofs and `make bench-hw-full` for a matched comparison. The separate `hw-synth` profile excludes the 41 private modules. Report full-tile equivalence as open until the complete paired check succeeds. See [native synthesis](../../../cold/direct/NATIVE_HW.md#native-synthesis-of-the-64-hart-product).
- For BOOM reset claims distinguish corresponding state, equal sets of possible traces and equality from independently chosen states. Check [the reset proof](../../../cold/direct/NATIVE_HW.md#independent-power-up-states) and preserve the default product counterexamples. For independent initial states, use `examples/products/boom64-reset.yaml` with `make verify-boom-axioms`, `make verify-boom-power`, `make verify-boom-inference` with Yosys and `make bench-hw-reset`. Report the extra recovery cycle, the lane validity overhead and the trusted RTL translation boundary. Check both import lemmas, the 96 observable instances and the zero open reads in `build/native-hw/command/BoomFullTrace.json` and its Lean source. Distinguish logical initialization from physical data erasure and leaf memory inference from ASIC mapping. Report which initial values are paired, which samples are compared and whether inactive TileLink payloads are included.
- For the [64-hart proof](../../../cold/direct/NATIVE_HW.md#64-hart-soc-trace-and-axiom-audit), match the product RTL hashes in `build/native-hw/soc/BoomSoC.json`. Check all 27 top-level outputs including inactive AXI payloads, the 64 tile interfaces and the shared RAM. Inspect `BoomAxioms.json` for `independent64`, `qualified64` and `sourceIndependent64`. Verify that `BoomFabric.links` and `BoomSoC.Wiring.checked` have no local axioms. Run `python3 tests/boom_axioms.py --soc build/native-hw/soc --require-kernel` before claiming kernel-only qualification. Report standard axioms, native checks and trusted translation separately. Check `PrivateHW.certified`, `PrivateFIRRTL.certified`, `PrivatePair.agree`, `PrivateBridge.trace64` and `PrivateBridge.lowered64` separately. The last checks the replay program and sliced private output graphs with the shared controller. Check `nextState` and `nextTrace` on each export, `CIRCTSSA.Feedback.hw64` and `firrtl64` for complete per-export state, and `CIRCTSSA.Deep.qualified64` for the reset-first cross-export source trace. Check `linked` and `bound` on all 180 deeper banks per side, `commands` and `allImages` on the 96 observable memories and `narrow` on ten wider native SRAMs. Distinguish the visible trace from equality of discarded padding, invalid data or unused state. Run `make check-boom-images` against the qualified product. Check `CIRCTSSA.Wire.exactBytes` and `CIRCTSSA.SV.qualified64` in the strict audit. Distinguish kernel-checked graph transport and packed module semantics from file comparisons and simulation. Report remaining trust in Slang, the C++ builder, CIRCT passes, normalization of the original RTL and the emitted text. The 67 timed product checks use ordinary private and shared protocol logic with reset replay and linked import. Keep the paired proof and audit outside those timings.
- Run `make check-boom-source` for the [source transition](../../../cold/direct/NATIVE_HW.md#register-writers-private-sram-ports-and-shared-responses). Inspect `original_rtl`, `CIRCTSSA.Shell.Verified.qualified64` and the source mutations. Check `Writers.checked` for 3,254/1,396 direct captures, `Verified.commands` for 91 commands and 334 ordered sites per side, and both `BoomManager.checked` and `BoomDevices.checked` for the additional 1,201 shared fields. Distinguish the five outer commands derived from tile pins and state from writes at named parent nets. Report the 155 read registers and the executable hierarchy check separately. Check `SharedWrites.complete` for complete destination coverage of all 1,231 shared fields. Its inputs still include graph-supplied driver values. Identify remaining source selection, binding and private writer assumptions before claiming RTL equivalence.
- Track all three cold goals on every comparison. Report Scala divided by native median wall time (100×), waited CPU seconds (10×) and peak summed process-group RSS (10×) from `resources.goals`. Include average busy cores and memory accounting limitations. Record misses and regressions even when elapsed time improves.
- Return the source revision, configuration, archive and product locations, passing checks and any unsupported or untested behavior. Identify any specialized native path used.
