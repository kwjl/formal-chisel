# Reusable CPU adapters

A `ChipyardSystem` archive can register public or private CPU families.
A spec chooses their hart counts, RAM and cache sizes, TileLink port order
and AXI bridge depths. Native CDE assigns IDs. Diplomacy negotiates each
client and the common fabric. All harts share the boot ROM, memory system,
CLINT, PLIC and optional MMIO device.

| CPU boundary | Public preset | Family in a spec | Fabric connection |
| --- | --- | --- | --- |
| Blocking 32-bit word | `ibex` | `Ibex` | [Single-source A/D bridge](NativeWordTL.sv) |
| Coherent TileLink-C | `ibex-tlc` | `IbexTLC` | [Ibex with a small write-back cache](TLCIbex.sv), direct A/B/C/D/E |
| Write-through AXI4 with snoops and atomics | `cva6` | `CVA6` | [Coherent CVA6](CoherentCVA6.sv) via [queued AXI4 to TileLink](NativeAXI4TL.sv) |
| Word, TL-C, plain AXI4 or AXI4 with snoops | `path/to/cpu.json` | Descriptor's `name` | Ordered local RTL or compiled Chisel module |

The generated `NativeSystem` uses the repository's Chipyard-compatible
platform and requires external AXI4 RAM. Stock Chipyard harnesses, the
inclusive LLC, debug transport, multiple clock domains and arbitrary
LazyModules need separate integration. The pinned Big Rocket and Large
BOOM v4 generators are already part of the base archive.

## Compile once

Provision the [native tools](GENERATORS.md#first-build) with CIRCT Moore
support. Public presets use digest-pinned [Ibex](ibex.py) and [CVA6](cva6.py)
sources, downloaded on first use. Run `make protocol-products` or use the
following commands from the repository root.

```sh
fc=target/release/fc
lib=build/generators/protocols.fcgen
"$fc" compile-generator --top ChipyardSystem --sources .tools/upstream \
  --cpu-adapter ibex-tlc --cpu-adapter cva6 --cpu-adapter ibex --output "$lib"
"$fc" inspect-generator "$lib"
for spec in ibex-tlc cva6-axi cva6-smp tlc-axi protocols64; do
  "$fc" elaborate "$lib" --spec "examples/products/$spec.yaml"
done
```

| Product under `build/products/` | Harts in ID order | Port order | CVA6 depth |
| --- | --- | --- | ---: |
| [ibex_tlc](../../examples/products/ibex-tlc.yaml) | 2 coherent Ibex | 1, 0 | — |
| [cva6_axi](../../examples/products/cva6-axi.yaml) | CVA6 | 0 | 8 |
| [cva6_smp](../../examples/products/cva6-smp.yaml) | 2 cache-enabled CVA6 | 1, 0 | 8 |
| [tlc_axi](../../examples/products/tlc-axi.yaml) | Coherent Ibex, CVA6, Big Rocket | 2, 0, 1 | 4 |
| [protocols64](../../examples/products/protocols64.yaml) | 16 coherent Ibex, 16 CVA6, 1 word Ibex, 15 Big Rocket, 16 Large BOOM | 0 through 63 | 16 |

The existing `make adapter-products` needs only the `ibex` preset.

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
Preserve required third-party notices. Public presets package their notices automatically. Separately supplied RTL needs its own notice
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
Fixed local RTL retains its wrapper parameters. `system.axiDepths` configures
the generated bridge independently of the CPU constructor.

For both formats, file paths are relative to the descriptor's directory.
Use regular files without symlinks, absolute paths or parent traversal.
Use a distinct family identifier starting with an ASCII letter and up to
62 more letters, digits or underscores. Built-in family names are reserved.
Give each family a unique top and avoid collisions among submodules,
packages and macros. The optional `pins` mapping renames canonical ports
to physical ports one-to-one. It cannot change widths, polarity or timing.
The optional `bootOffset` defaults to 0. A value of 128 describes cores
such as Ibex that add 0x80 internally to their boot base.

### Local protocol choices

Both delivery methods use the same descriptor options. Omit `protocol`
for the original word contract. The following names stand in for local
deliveries whose CPU wrappers expose the exact pins below.

```json
{
  "name": "LocalCache", "top": "CachedTile", "isa": "rv64imafdc",
  "supervisor": true, "protocol": "tilelink-c",
  "endSourceId": 8, "probeSource": 2,
  "pins": {"io_tl_a_valid": "request_valid"},
  "rtl": ["CachedCore.sv", "CachedTile.sv"]
}
```

```json
{
  "name": "LocalAxi", "top": "AxiTile", "isa": "rv64imc",
  "protocol": "axi4", "idBits": 5, "depth": 4,
  "generator": "AxiTile.fcgen"
}
```

Register both with separate `--cpu-adapter` arguments. To change queue
capacity without recompiling, use the selected family name in `axiDepths`.

```yaml
system:
  name: local_mixed
  cores:
    - generator: LocalCache
      count: 2
    - generator: LocalAxi
  axiDepths:
    LocalAxi: 8
  interconnect:
    portOrder: [2, 0, 1]
```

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

The two-argument `WithNAdapterCores` in a spec selects the archived profile.
The linker expands it to typed native CDE parameters. For example
`new WithNAdapterCores("LocalAxi", 1, "axi4", 8, 0, 5)` carries the source
limit, probe source and AXI ID width. The TL-C form uses `"tlc"` and zero
AXI ID bits. Changing the port order moves each client's probe source
with it. The RTL manager uses a separate slot for each client and preserves
local source IDs. The graph also assigns disjoint global source intervals.

## Nonblocking shared memory

Set `system.interconnect.transactions` to 4, 8 (default) or 16. This
selects the native CDE key `NativeMemoryTransactions`. The number of
shared contexts is independent of each CPU's `system.axiDepths` setting.
[NativeFabric](NativeFabric.sv) accepts A requests for different 64-byte
lines with distinct local sources, including from the same hart. Each
context holds a complete four-sector line and its response. One context
is reserved for C traffic so a full set of misses can still drain dirty
probes. Pending B, D, E and write-through invalidations on one port allow
independent work on other ports. MMIO is ordered. An A request holds its
line through the last D beat and, for a grant, the matching E. C data
for an owner drains before a conflicting access proceeds.

The Chisel [shared cache](NativePlatform.scala) accepts new lookups
during misses. [NativeResponses](NativeResponses.sv) uses the returning
transaction tag to recover the correct refill address and merges local
hits with external responses. Each context can have one RAM sector in
flight. [NativeMemory](NativeMemory.sv) allocates a separate physical ID
per live sector, queues AR, AW and W independently and reassembles R data
by ID. The external RAM must echo the four-bit ARID on both R beats and
AWID on B. It may interleave reads and return writes out of order.
Monitor the sticky `fault` pin for protocol and writeback failures.

Recompile archives made with the earlier single-request manager to
use this path. The loader retains their original primitives. Supplying
`transactions` to such an archive is an error.

## Common CPU pins

Use flat integer ports with these names, directions relative to the CPU,
and exact widths. The CPU and adapter run on one clock.

| CPU direction | Ports | Meaning |
| --- | --- | --- |
| Input | `clock`, `reset` | Rising edge, active-high reset |
| Input | `io_hartid[9:0]`, `io_reset_vector[31:0]` | Global ID and boot base 0x10000 |
| Input | `io_msip`, `io_mtip`, `io_meip`, `io_seip` | Per-hart interrupt levels. Supervisor input is zero on machine-mode adapters. |

The `isa` field accepts `rv32i` or `rv64i` with optional M, A, F, D and C
in order. D requires F. The device tree adds Zicsr and Zifencei.
`supervisor: true` selects the RV64 Sv39 profile with a second PLIC context.
All other adapter harts use machine mode. Verify these declarations against
the actual CPU and integration, particularly atomic support.

The ROM reads `mhartid` into a0, computes the shared DTB address in a1
and jumps to 0x80000000. Supply a compatible payload or dispatch on hart ID.
Install trap vectors before enabling interrupts, especially when both
0x10000 and 0x10080 entries share a page.

## Coherent TileLink-C

Select `"protocol":"tilelink-c"` (also `"tlc"`). Use `endSourceId` from 1 to
16, default 16. Local IDs are in `[0, endSourceId)`. The source field width
S is `max(1, ceil(log2(endSourceId)))`. The manager sends B probes to
`probeSource`, default 0, which must be in range. An endpoint that uses
only a subset of its bit patterns must obey its declared limit.

Use `io_tl_<channel>_valid`, `io_tl_<channel>_ready` and
`io_tl_<channel>_bits_<field>`, for example `io_tl_c_bits_data`. The sender
drives valid and the payload, the receiver drives ready. All handshakes are
one bit. Payload widths match the flat [manager](NativeFabric.sv) interface,
including its padded four-bit size and sink fields.

| Channel | Sender | Payload fields and widths |
| --- | --- | --- |
| a | CPU | opcode 3, param 3, size 4, source S, address 32, mask 16, data 128, corrupt 1 |
| b | Manager | opcode 3, param 2, size 4, source S, address 32, mask 16, data 128, corrupt 1 |
| c | CPU | opcode 3, param 3, size 4, source S, address 32, data 128, corrupt 1 |
| d | Manager | opcode 3, param 2, size 4, source S, sink 4, denied 1, data 128, corrupt 1 |
| e | CPU | sink 4 |

Acquire only in tracked RAM. The manager grants exclusive permission,
assigns distinct live grant sinks and probes to N before conflicting requests.
It supports AcquireBlock, AcquirePerm, ProbeBlock, ProbeAck with or without
data, Release with or without data, ReleaseAck, Grant, GrantData and GrantAck.
Each 64-byte line has four 16-byte data beats. Honor probes even when an
A request is stalled. Echo the B source and aligned address on C. A dirty
reply must deliver the complete line. Return the D sink on E. ROM and MMIO
use uncached accesses. Use Get and PutFullData or PutPartialData for
ordinary accesses. A dirty C reply or voluntary ReleaseData can progress
while a conflicting A is collecting or snooping. Once A can issue to
memory, the manager holds off a fresh same-line release until retirement.
Clean ProbeAck can still return without a free transaction slot.
Manager-side ArithmeticData and LogicalData are unsupported.

The public `IbexTLC` preset adds a single unified write-back line to
[WordIbex](WordIbex.sv). It acquires exclusive permission for RAM, writes
back dirty evictions, and responds to probes. This is an example cache for
exercising the adapter, distinct from the upstream Ibex microarchitecture.

## Nonblocking 64-bit AXI4

Select `"protocol":"axi4"`. Set `idBits` from 1 through 8 and `depth` to
2, 4, 8 or 16. Both default to 4. The spec can override depth for a
selected AXI4 family. The CPU has independent channels with flat names
`io_axi_<channel>valid`, `io_axi_<channel>ready` and
`io_axi_<channel><field>`, for example `io_axi_araddr`. Each sender drives
valid and the listed payload. The receiver drives ready.

| Channel | Sender | Payload fields and widths |
| --- | --- | --- |
| ar, aw | CPU | id `idBits`, addr 64, len 8, size 3, burst 2, lock 1 |
| w | CPU | data 64, strb 8, last 1 |
| r | Bridge | id `idBits`, data 64, resp 2, last 1 |
| b | Bridge | id `idBits`, resp 2 |

The bridge admits up to `depth` read and `depth` write bursts independently,
buffers W before AW and shares `depth` TileLink source tags across issued
beats. It reserves response storage before issue. Returning D beats can be
out of order. R and B retire in issue order within each channel, including
repeated IDs. Each plain beat becomes a Get or PutPartialData and can
overlap other beats accessing different lines.

- FIXED, INCR and WRAP bursts support 1, 2, 4 or 8-byte beats. Use little-endian
  natural lanes. A zero write strobe is an acknowledged no-op. Unaligned
  RAM transfers use aligned bus beats. Restrict MMIO to aligned requests.
- Addresses must fit the 32-bit physical map. High addresses, invalid burst
  shapes, locks and 4 KiB crossings return DECERR. Invalid strobes, WLAST
  mismatches and denied or corrupt D responses yield SLVERR. Ensure a legal
  AXI stream. The bridge cannot roll back previously committed write beats.
- This profile omits USER, ATOP, protection, cache, region and QoS sidebands.
  Resolve any required semantics in the approved wrapper. Plain AXI4 cannot
  receive probes. Disable private caching of shared writable memory or
  provide coherence externally. AXI accesses can trigger writebacks from
  other TL-C owners through the platform manager.

## Coherent write-through CPUs

The `cva6` preset and local `"protocol":"axi4wt"` descriptors use the
AXI4 pins above with four additions. This is a platform-specific extension.

| CPU direction | Pin | Contract |
| --- | --- | --- |
| Input | `io_inv_valid` | Invalidate the addressed line, including outstanding fills |
| Input | `io_inv_address[31:0]` | Aligned 64-byte physical line |
| Output | `io_inv_ready` | Acknowledge only when stale data can no longer be used or installed |
| Output | `io_axi_awatop[5:0]` | Zero for ordinary transfers, `0x20–0x27` for ADD, CLR, XOR, SET, SMAX, SMIN, UMAX, UMIN and `0x30` for SWAP |

Use a write-through data cache. Every store must reach the manager.
Service invalidations while awaiting a memory response, including for the
writer's own transaction. The manager holds valid and address until the
acknowledgment edge. An aligned two-beat 64-bit INCR refill in RAM becomes
one 16-byte Get, with both R beats taken from that snapshot. The CPU must
order fences and drain older data traffic as required by its ISA.

Atomic accesses use one naturally aligned 32- or 64-bit transfer in
tracked RAM with all operand bytes enabled. An ATOP write gets both B
and an R containing the old value. CVA6 inverts the AND operand for CLR.
The manager keeps the line locked from the read through the masked write.
Locked AR and AW select LR and SC, respectively. A successful access returns
EXOKAY. A failed SC returns OKAY without a store. Each hart has one
reservation keyed by exact address and size. An SC consumes it. Any
participating write, dirty writeback or grant of exclusive ownership to
the same 64-byte line invalidates matching reservations. The scope is
traffic through this manager. Unsnooped external RAM writers are unsupported.

[The preset builder](cva6.py) checks each edit against the pinned RTL,
bypasses the per-core atomic converter and exposes the write-through
D-cache invalidation port. A snoop invalidates all ways at the four
16-byte set indices, conservatively evicting aliases. Misses that race
a snoop cannot install an old refill. The public preset retains private
cache regions in SMP builds. Software must synchronize instruction
caches with FENCE.I on executing harts. Plain AXI4 descriptors have
neither the invalidation channel nor the atomic extension.

## Blocking word master

This legacy profile uses `"protocol":"word"`. Add the following CPU pins.

| CPU direction | Ports | Meaning |
| --- | --- | --- |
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

## Evidence and limits

- `make verify-protocol-adapters` exercises the queues, grant sinks,
  dirty probes, snoops, atomic lanes, independent AXI stalls, interleaved
  reads and reverse-order B responses. With firtool available, the fabric
  and RAM tests repeat on RTL re-exported through CIRCT HW. The private
  runner uses public fixtures.
- `make boot-protocol-adapters` runs Verilator 5 including a two-CVA6 program
  with all nine AMOs at both widths, contended increments, successful SC
  and conflicting stores. Replay varied timing with
  `python3 tests/smp_boot.py build/products/cva6_smp --seed 42`.
  Add `--round-trip` to re-export the specialized AXI bridges, fabric,
  response arbiter and RAM engine through CIRCT and firtool in a temporary
  simulation directory. The generated product stays intact.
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
  address bounds, probe routing, queue and ID geometry, fresh ring slots,
  lane and sector arithmetic, cache geometry, reset handoffs
  and PLIC context ordering. Each shared product also checks memory IDs,
  grant capacity and snoop routing. The [Lean model](../../formal/Nonblocking.lean)
  proves preservation of unique A-side locks and writeback capacity,
  SC consumption, reservation invalidation and masked updates. CVA6 adds
  sector coverage and collision suppression for a pending miss. See
  `Platform.lean` alongside `manifest.json`.
- Shared products also check [RTL transition proofs](../../formal/Fabric.md).
  The composed theorems cover the previous owner's probe, exclusion of
  same-line traffic during an AMO, AXI beat contents and unsuccessful SC
  suppression through arbitrary stalls. The read proof connects A to D
  through the generated shared cache, including the memory response mux.
  The progress proof covers the selected manager and AXI schedulers.
  Clients must complete probes, invalidations, multibeat transfers and
  acknowledgements. External memory must respond fairly and implement the
  specified byte writes. `Bridge.lean` checks AXI adapter arbitration with
  stable queue heads and recurring credit opportunities. Private cache
  compliance and core execution remain client obligations. The source
  parser, extraction and link checks remain trusted. The pinned Ibex wrapper leaves unused integrity pins open
  and CIRCT reports them during import.
