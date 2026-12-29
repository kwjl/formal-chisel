# Fixed builds and new ports

## Existing native targets

Inspect `cold/chipyard/build.py` for accepted names and hart limits and `cold/chipyard/NATIVE.md` for per-core assumptions. Example targets from the checkout root follow.

```sh
make chipyard-cores CY_CORES="ibex cva6 sodor5"
make chipyard-native-systems CY_CORES="boom3 shuttle shuttle3 vexii" CY_HARTS=2
make chipyard-native-boom64
```

Ibex, CVA6 and Sodor use one hart in the fixed builds. For multi-hart Ibex or Ibex alongside Rocket and BOOM use `make adapter-products`. The fixed `mixed` system requires at least two. The native SoC build with neither selector builds the whole native matrix. Use `python3 cold/chipyard/build.py --native-system --cores ibex --out "$work"` for a separate destination. The `chipyard-boom64`, `chipyard-soc-reference` and `chipyard-all` Make targets use Scala.

## Port a new public core

For a word, TileLink-C or 64-bit AXI4 master, prefer a descriptor and wrapper matching
`cold/chipyard/CPU_ADAPTERS.md`. Registration handles CDE, Diplomacy,
hart IDs, device tree and linked ABI checks. Only change the platform
when the required hardware exceeds this contract.

1. Establish what was delivered. Capture upstream revision, source ordering, generated dependencies, parameters, reset/clock behavior, debug and interrupt lines, boot address, hart ID width and memory protocol. For an approved public download, follow the pinned revision and archive SHA-256 convention in `cold/chipyard/sources.py`. Preserve notices and review component-specific restrictions such as those in `cold/chipyard/shuttle/README.md`.
2. For a Chisel source gap, reduce the failing constructor to a small generator, then extend the relevant evaluator in `cold/meta/` or `cold/native/`. Test parameter variation and an upstream edit that ought to alter RTL. Document any specialized code that still bypasses the Scala body. A standalone module compile does not register a CPU with the system linker.
3. For plain, self-contained RTL, try `.tools/cold/check-sv Top package.sv core.sv wrapper.sv` with the real top and ordered files. This runs a single-unit CIRCT import with `SYNTHESIS`. Use the appropriate local frontend for vendor file lists, defines or include paths. `fc compile-generator` consumes supported Scala. `fc lower` consumes FIRRTL. Neither imports general SystemVerilog as a Chisel generator.
4. For reusable generators, see `cold/chipyard/WordIbex.sv`, `TLCIbex.sv` and `CoherentCVA6.sv`. Use `make protocol-products` to vary CPU counts, port order, CPU queue depth and shared transaction capacity from one archive. For `axi4wt` verify write-through invalidation including in-flight fills and run `tests/smp_boot.py` on the CVA6 pair. Exercise dirty probes, releases and grants, or concurrent AXI reads and writes under stalls. Check outstanding IDs, response ordering, byte masks, backpressure, bus errors, burst and coherence assumptions. A memory-mapped device slot cannot act as a processor's memory master.
5. For a native integration, handle target selection in `build.py`, linking and proof extraction in `native_system.py`, and ISA, device tree and interrupt mapping in `native_tree.py`. Keep native and reference registries accurate. Adding a selectable generator family also requires CDE attachment evaluation, Diplomacy edges, `generator.py` support and matching emitted hardware.
6. Validate the complete real file list, then exercise reset, first fetch, RAM, interrupts, stalls and errors. Extend `tests/chipyard_native_adapters.py` or the closest core-specific suite. Add Lean obligations tied to actual extracted parameters. Use `make check-chipyard` for standalone regressions, `make check-chipyard-native-systems` for platform regressions, and `make boot-chipyard-native` for the available Verilator boot tests. State which configurations actually booted.
