# Reusable CPU adapters

An adapter adds a CPU family to a `ChipyardSystem` generator. Each family
can occupy one or more hart IDs in a product. The existing Big Rocket and
Large BOOM v4 tiles use coherent TileLink ports. The new CPU interface
connects an uncached, blocking word master to the same manager through
[NativeWordTL](NativeWordTL.sv). All harts share the ROM, external AXI
memory, cache, CLINT, PLIC and optional MMIO device.

The resulting top is the repository's **NativeSystem** with external
AXI4 RAM. Stock Chipyard harnesses, arbitrary LazyModules and coherent
third-party cache clients need separate integration. A peripheral slot
cannot initiate CPU transactions.

## Compile once

Provision the [native tools](GENERATORS.md#first-build) with CIRCT Moore
support. The public preset additionally uses the revision- and digest-pinned
[Ibex and Chipyard wrapper](ibex.py) archives, downloaded on first use.
From the root run `make adapter-products` or the commands below.

```sh
fc=target/release/fc
lib=build/generators/adapters.fcgen
"$fc" compile-generator --top ChipyardSystem --sources .tools/upstream \
  --cpu-adapter ibex --output "$lib"
"$fc" inspect-generator "$lib"
"$fc" elaborate "$lib" --spec examples/products/ibex-pair.yaml
"$fc" elaborate "$lib" --spec examples/products/ibex-rocket.yaml
"$fc" elaborate "$lib" --spec examples/products/ibex-rocket-boom.yaml
```

| Product under `build/products/` | Harts in ID order | Crossbar port order | RAM | Shared cache |
| --- | --- | --- | ---: | ---: |
| [ibex_pair](../../examples/products/ibex-pair.yaml) | Ibex, Ibex | 0, 1 | 32 MiB | 4 KiB |
| [ibex_rocket](../../examples/products/ibex-rocket.yaml) | Ibex, Big Rocket | 1, 0 | 64 MiB | 8 KiB |
| [ibex_rocket_boom](../../examples/products/ibex-rocket-boom.yaml) | Ibex, Ibex, Big Rocket, Large BOOM | 3, 0, 2, 1 | 256 MiB | 32 KiB |

The same archive accepts the standard [64-hart BOOM spec](../../examples/products/boom64.yaml).
A product includes only selected CPU implementations. An archive can
contain **all** registered implementations, full Scala units and vendor
RTL. Handle the archive and every derived product according to the
most restrictive input. Use the [private runner](../../.agents/skills/formal-chisel-private-core/references/jobs.md)
for restricted work on a trusted host.

## Register a CPU without modifying the compiler

Repeat `--cpu-adapter path/to/cpu.json` to register additional families.
The JSON selects exactly one of two delivery methods.

**Ordered SystemVerilog or Verilog**

```json
{
  "name": "LocalHart",
  "top": "WordTile",
  "isa": "rv32imc",
  "bootOffset": 128,
  "rtl": ["cpu/Package.sv", "cpu/Core.sv", "WordTile.sv"],
  "pins": {"io_hartid": "hart_number", "io_reset_vector": "boot_page"}
}
```

Use the actual implementation and a wrapper exposing the interface below.
The [Ibex wrapper](WordIbex.sv) converts split instruction and data requests,
keeps arbitration stable across stalls and returns each response to the
original requester. External RTL must be self-contained with includes
already expanded. The compiler preserves file order in one compilation
unit, defines `SYNTHESIS` for import and checks the interface at registration.
Preserve required third-party notices. The built-in Ibex preset packages
its notices automatically. Separately supplied RTL needs its own notice
handling. Encrypted or licensed models requiring a vendor frontend remain
in that approved tool flow.

**Compiled Chisel module**

```json
{
  "name": "LocalHart",
  "top": "WordTile",
  "isa": "rv32i",
  "generator": "tile.fcgen"
}
```

Compile the standalone module with `fc compile-generator --top WordTile
--sources WordTile.scala --output tile.fcgen` first. The system compiler
embeds its module IR, which is specialized once per selected family
on each product run. Use `system.adapterParameters.LocalHart` to supply
the constructor values. These signed 32-bit integer bindings apply to
all instances of that family. Unknown, unused and malformed bindings fail.
Fixed RTL uses its compiled wrapper parameters.

For both formats, file paths are relative to the descriptor's directory.
Use regular files without symlinks, absolute paths or parent traversal.
Use a distinct family identifier starting with an ASCII letter and up to
62 more letters, digits or underscores. Built-in family names are reserved.
Give each family a unique top and avoid collisions among submodules,
packages and macros. The optional `pins` mapping renames canonical ports
to physical ports one-to-one. It cannot change widths, polarity or timing.
The optional `bootOffset` defaults to 0. A value of 128 describes cores
such as Ibex that add 0x80 internally to their boot base.

## Bind a specification

```yaml
system:
  name: example
  cores:
    - generator: BigRocket
    - generator: LocalHart
      count: 2
  adapterParameters:
    LocalHart:
      depth: 16
  interconnect:
    portOrder: [2, 0, 1]
```

This example assumes a Chisel constructor accepting `depth`. Omit
`adapterParameters` for a fixed RTL delivery. Replace the entire
`cores` list with the following line for the equivalent CDE composition.

```yaml
  config: new WithNAdapterCores("LocalHart", 2) ++ new WithNBigCores(1)
```

The [native mixin](../meta/config.cpp) takes the first ID from
`up(NumTiles)`, the beat width from `site(SystemBusKey)` and creates
`AdapterTileAttachParams` through `TilesLocated(InSubsystem)`. Rightmost
mixins receive the lowest IDs. [Diplomacy](../meta/diplomacy.cpp)
checks Get and masked writes against every applicable manager region,
negotiates a single source per word client and assigns crossbar slots and
source ranges. The RTL manager remembers the requesting port and returns
its local source. Only clients that acquire a cache line can be probed.
Check `cde.json`, `fabric.json` and `cpu-ports.json` for the actual bindings.

## CPU interface

Use flat integer ports with these names, directions relative to the CPU,
and exact widths. The CPU and adapter run on one clock.

| CPU direction | Ports | Meaning |
| --- | --- | --- |
| Input | `clock`, `reset` | Rising edge, active-high reset |
| Input | `io_hartid[9:0]`, `io_reset_vector[31:0]` | Global ID and boot base 0x10000 |
| Input | `io_msip`, `io_mtip`, `io_meip`, `io_seip` | Per-hart interrupt levels. Supervisor input is zero on these machine-mode adapters. |
| Output | `io_valid`, `io_address[31:0]` | Request and word-aligned byte address |
| Output | `io_wdata[31:0]`, `io_wmask[3:0]` | Little-endian data and byte enables relative to the word. Mask zero reads. |
| Input | `io_ready`, `io_rdata[31:0]`, `io_error` | Completion, read result and error |

Hold valid, address, mask and data until a rising edge with valid and
ready. Sample data and error on that edge. One transaction may be in
flight. Split unaligned requests in the CPU wrapper. The bridge completes
an unaligned request with error locally. It converts aligned requests to
4-byte TileLink Get or PutPartialData at the natural lane of a 16-byte
beat. It checks returned size, source, opcode, parameter and error flags.
There is no CPU-side cache coherence, atomic operation, debug port, clock
crossing or speculative response queue in this interface.

The ISA field accepts `rv32i` or `rv64i` with optional M and C extensions in
that order. It describes a machine-mode hart with Zicsr and Zifencei.
RV64 adapters still use the 32-bit memory interface and must split wider
requests in the wrapper. A declared ISA is a contract with the supplier.
The boot ROM reads `mhartid` into a0, computes the shared DTB address in a1
and jumps to 0x80000000. Supply a payload compatible with all selected
harts, or dispatch on hart ID. Install trap vectors before enabling
interrupts, especially when the 0x10000 and 0x10080 entries share a page.

## Evidence and limits

- `make verify-cpu-adapters` covers native CDE and Diplomacy, bridge masks,
  stalls, errors, PLIC routing, ROM handoff, registration, private reuse,
  and negative cases including a 31-bit CPU address bus.
- `make boot-cpu-adapters` uses Verilator 5. Set `VERILATOR` to its executable
  if needed. The tests boot real Ibex alone and beside Big Rocket with
  reversed ports and stalled AXI reads. The mixed test repeats with public
  RTL packaged through the private runner and a renamed hart ID pin.
  The separate [synthetic Chisel client](../../tests/fixtures/AdapterClient.scala)
  exercises specialization and error handling only.
- `make check-jvm-free` rebuilds offline after provisioning, blocks JVM and
  external firtool launches, deletes the input trees from its isolated copy
  and emits multiple systems from a single archive.
- The CIRCT importer extracts actual module types from the linked Moore IR.
  Lean checks widths and directions, hart and slot routing, source and
  address bounds, word-lane arithmetic, cache geometry, reset handoffs
  and PLIC context ordering. See `Platform.lean` alongside `manifest.json`.
  The source parser, extraction and link checks remain trusted. These
  certificates do not prove ISA behavior, coherence, timing or arbitrary
  vendor logic. The pinned Ibex wrapper leaves unused integrity pins open
  and CIRCT reports them during import.
