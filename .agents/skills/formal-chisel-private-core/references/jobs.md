# Local private jobs

Use Python 3.11+ on macOS or Linux with a trusted Formal Chisel checkout. Pre-provision the checkout's native tools and Lean 4 with public inputs before private work. The `fc` binary binds the driver path at build time, so rebuild locally if the checkout moved. The runner invokes installed tools only.

## Location

`FC_PRIVATE_ROOT` names an absolute, existing owner-only directory (typically mode 0700) outside the checkout. Use approved storage with appropriate ACLs, backup and sync settings. Keep this variable in the local environment. All input paths in `job.json` are relative to that directory. Absolute paths, parent traversal and symlinks in the input paths are rejected. Use one job object per invocation. The following filenames and parameters are examples based on public fixtures.

### Chisel source

```json
{
  "top": "RotatingXor",
  "sources": ["src/RotatingXor.scala", "src/Lane.scala"],
  "specs": ["small.yaml", "wide.json"]
}
```

Copy only authorized inputs into the workspace or use files already staged there. List individual Scala files to avoid recursively capturing unrelated modules. Specs follow `cold/chipyard/GENERATORS.md` in the checkout. Example contents of `small.yaml` follow.

```yaml
module:
  parameters:
    n: 3
    width: 12
  portWidths:
    io_out: 12
```

Omit `specs` for compilation and inspection alone. A successful compile alone establishes no product properties.

### Reuse a private archive

```json
{"generator": "run-abcdefgh/generator.fcgen", "specs": ["wide.json"]}
```

Substitute the local run directory or another approved archive. This mode requires at least one specification. A separate invocation creates fresh products with the installed compatible runtime.

### Native Rocket and BOOM system

```json
{
  "upstream": "@pinned",
  "specs": ["board.yaml"],
  "peripheral": "device.fcgen"
}
```

`@pinned` uses the already installed public `.tools/upstream` tree. For a compatible local fork, give a relative path to a dedicated reviewed upstream directory instead. It must have the layout described in `cold/native/LIBRARY.md`. Review the full selected trees because the compiler recursively archives Scala files. Internal links such as HardFloat test headers must resolve within that tree. Special files are rejected. Missing Chisel utilities can be taken from the installed public tree. Review the actual fork against its approved reference, since specialized helpers can miss changes.

Both `peripheral` and `fabric` are optional. The former accepts a compiled Chisel device with the documented 4 KiB MMIO interface. The latter accepts a relative Scala fabric file compatible with the native crossbar. Use a `system` spec such as `examples/products/peripheral.yaml` or `mixed.yaml`. The platform supports 1–64 pinned harts. Do not label a private CPU as Rocket to bypass configuration checks.

### Local CPU families

An upstream job can register private CPU masters with the native CDE
and Diplomacy evaluators. Give local descriptor paths in `cpuAdapters`.
Do not pass a downloader preset. An example job is

```json
{"upstream":"@pinned","cpuAdapters":["cpu.json"],"specs":["pair.yaml","mixed.yaml"]}
```

For a compiled Chisel CPU, a matching `cpu.json` could contain

```json
{"name":"LocalHart","top":"WordTile","isa":"rv32i","generator":"run-abcdefgh/generator.fcgen"}
```

For local Verilog replace `generator` with `"rtl":["Core.sv","WordTile.sv"]`.
Keep descriptor inputs relative to its own directory. Select the word,
TileLink-C or AXI4 master interface and optional pin mapping in the checkout's
`cold/chipyard/CPU_ADAPTERS.md`. Select `LocalHart` alongside `BigRocket`
or `LargeBoom` in `system.cores`. The system job checks the CPU's linked
interface with CIRCT and Lean. A later generator job can consume the
system archive without the original files.

For a coherent CPU descriptor use `"protocol":"tilelink-c"`, `"endSourceId":8`
and `"probeSource":2` for an example three-bit source interface. For a
64-bit AXI4 CPU use `"protocol":"axi4"`, `"idBits":4` and `"depth":4`.
Use `"protocol":"axi4wt"` only if the wrapper also implements the documented
invalidation handshake, AWATOP and exclusive access contract. Keep the
four-bit IDs on all external RAM responses. A product spec can select
4, 8 or 16 shared slots with `"interconnect":{"transactions":8}`.
Set these fields from the approved interface. A second system spec can
override queue capacity with `"axiDepths":{"LocalHart":8}`. Use local
descriptor paths only. The public presets may download dependencies
and are excluded from private jobs. The archive contains the CPU delivery.

### RTL import

```json
{"top": "Board", "rtl": ["rtl/Package.sv", "rtl/Core.sv", "rtl/Board.sv"]}
```

The ordered files go to `.tools/cold/check-sv` as one compilation unit with `SYNTHESIS` defined. Use trusted self-contained inputs. The helper cannot confine transitive includes or file reads. Vendor options, encrypted files, simulation libraries and licensed tools require a separately approved local flow. RTL-only mode produces no generator, new RTL or Lean proof.

## Results and diagnostics

The helper uses a fresh `run-*` directory per invocation, umask 077, private temporary storage and a minimal child environment. It drops inherited tool overrides, redirects tool output to `private.log` and emits only an opaque run ID with a status and check category. It never evaluates commands from the job file. It cannot sandbox a compiler or prevent observation by other host processes.

Source jobs produce `generator.fcgen`. Elaborations produce `product-1/`, `product-2/` and so on in spec order. Each requires successful CIRCT import, Lean checks and a manifest digest and file-order check. The job returns 0 for success, 1 for a failed run, 2 for setup failure. Inspect failures only in an authorized local setting. A failed run may retain earlier products, diagnostics or an archive. Handle them under the same restrictions as the input.
