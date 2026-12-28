# Native system builds

Run from the repository root after `make bootstrap`. The native targets use
the existing native Chisel compiler, C++20, Python, CIRCT and Lean 4. They
require no JDK, sbt, GraalVM, pre-elaborated FIRRTL or generated CPU RTL.

```sh
make chipyard-native-systems
make chipyard-native-boom64
make chipyard-native-systems CY_CORES="ibex cva6 sodor3-single"
make chipyard-native-systems CY_CORES=mixed CY_HARTS=2
```

The first command builds 12 configurations into
`build/chipyard/native-systems/<name>-<count>/`. The top is `NativeSystem`.
Use `filelist.f` relative to its directory. Each system is a separate design.
Use `-DSYNTHESIS` for the synthesizable Rocket plusarg reader.

| CPU | Native configurations | Memory interface |
| --- | --- | --- |
| Big Rocket and Large BOOM v4 | `rocket-1`, `boom-1`, `boom-64`, `mixed-2` | Coherent TileLink-C to shared cache and AXI4 |
| Ibex and CVA6 | `ibex-1`, `cva6-1` | CPU adapters to shared platform and AXI4 |
| Sodor | `sodor1-1`, `sodor2-1`, `sodor3-1`, `sodor3-single-1`, `sodor5-1`, `sodor-ucode-1` | 256 KiB scratchpad with preload port |

The Rocket and BOOM integrations accept 1–64 harts. Mixed systems require
at least two and have Rocket at the low IDs. Other integrations are
single-hart. The native path rejects `boom3`, `shuttle`, `shuttle3` and
`vexii`. Those CPU generators still require Scala or SpinalHDL. The explicit
[Scala system reference](README.md) remains available for all 16 configurations.

## Hardware scope

This is a separate implementation of the system around the selected CPUs.
The upstream ChipyardSystem uses a different interconnect, inclusive LLC,
clock domains, debug module and peripheral set. Whole-system equivalence
has not been established. The native systems use a single clock, active-high
reset, a single external interrupt, and a 100 MHz timebase assumption.
They omit the debug module, external MMIO port, pads and harness.

* The native CDE evaluator checks the requested Rocket and BOOM constructor
  arguments. The compiler specializes one tile of each type per build.
  [Fabric.scala](Fabric.scala) binds the client nodes to a TLXbar. The
  native Diplomacy solver computes the port order, widths, ID allocation
  and address ranges in `fabric.json`. The linker binds tile inputs and
  outputs to those ports. Each instance gets its own hart ID.
* [NativeCoherence.sv](NativeCoherence.sv) serializes TileLink operations
  and grants exclusive ownership. A last-owner table reduces probes.
  Collisions trigger probes of potential owners. Dirty data is written
  back before a conflicting read. The controller retains the physical
  client and its local source ID while servicing a request. It does not
  put the negotiated global source ID on the external bus. Coherent RAM
  must accept writebacks. Monitor the sticky `fault` output for writeback
  and protocol failures. Uncached TileLink arithmetic and logical AMOs are
  unsupported.
* [NativePlatform.scala](NativePlatform.scala) elaborates the negotiated
  address decoder, boot image and a direct-mapped 16 KiB write-through
  cache with 16-byte sectors. [NativeAXI.scala](NativeAXI.scala) emits
  aligned two-beat bursts on the 64-bit `mem_axi4_0_*` port. Use private
  backing memory. External writers cannot invalidate cached sectors.
* The Ibex and CVA6 adapters wrap the pinned upstream SystemVerilog
  cores. Sodor uses the [standalone adaptations](README.md#hardware-boundaries)
  and elaborates the CPU, boot ROM, scratchpad and MMIO routing together
  in [SodorSystem.scala](SodorSystem.scala).

Preload code at `0x80000000` before releasing reset. Main memory is 256 MiB.
On Sodor, use physical `preload_address`, `preload_data` and byte strobes
`preload_mask` while in reset. The ROM at `0x10000` passes the hart ID in
`a0` and DTB address in `a1`, then jumps to the payload. Ibex starts at
offset `0x80`. CLINT is at `0x02000000` and the one-source PLIC is at
`0x0c000000`. The source and binary device trees are emitted alongside
`bootrom.bin`.

## Checks

```sh
make check-jvm-free                # rebuild compilers and the 64-hart system in isolation
make check-chipyard-native-systems # requires Icarus and vvp
make boot-chipyard-native          # requires Verilator 5
make verify-direct                 # includes Scala oracle checks
```

Each normal native system build runs CIRCT's SystemVerilog importer and
Lean. `Platform.lean` specializes the hart ID theorem to extracted tile
bindings and verifies capacity and pairwise separation of source ranges
and address windows. Ibex, CVA6 and Sodor also retain their scoped CPU
proofs. The source extraction, hardware linker and RTL matching are trusted.
The proofs do not cover ISA execution or protocol correctness.

The native system regression blocks Java launch and lowers all 12 systems
through CIRCT HW. It checks all six Sodor programs and the CVA6 bridge,
exercises the manager at 1, 2, 3 and 64 ports, and runs dirty-line handoff
programs on two Rocket tiles, two BOOM tiles and a mixed pair. The optional
Verilator target checks AXI stalls, cache hits, writes and error responses.
It boots the four one-hart AXI systems and the two-hart mixed system,
reads the DTB magic through the reset argument and sets each hart's software
interrupt. A 64-hart boot is outside this simulation suite.

## Matched 64-hart cold benchmark

`make bench-chipyard-native` runs three alternating pairs in fresh
processes. Both sides use the same native platform and direct CIRCT
pipeline. Only the Large BOOM tile frontend changes. The Scala side
recompiles the pinned generator sources with `prepare.py --force`. The
native side extracts fresh source trees and runs the installed native
compiler with JVM launch blocked. Both include generation, lowering,
linking, RTL import and Lean. Installed compilers, SDKs and downloaded
archives are prerequisites. The timings exclude building the compiler
executables, network downloads, synthesis and simulation. The benchmark
checks the SHA-256 identity of the complete RTL file list and contents,
fabric graph, ROM, DTS, DTB and proof before reporting any ratio.

| Local wall time in seconds | Run 1 | Run 2 | Run 3 | Median |
| --- | ---: | ---: | ---: | ---: |
| Native | 5.168 | 4.399 | 4.432 | 4.432 |
| Scala Chisel | 33.013 | 32.612 | 33.065 | 33.013 |

The measured ratio was **7.45×**. This measures the same integrated native
system with two tile frontends. It cannot be used to infer a speedup for
upstream ChipyardSystem. The 100× target would require about 0.330 s at
this Scala median. On this machine the optimized CIRCT backend alone
took about 2.14 s in a separate six-pair comparison with 2.73 s before
the change. The fast pipeline pre-interns aggregate field names and skips
structurally unique candidates in deduplication. All 220 BOOM files matched
the earlier backend byte-for-byte.
