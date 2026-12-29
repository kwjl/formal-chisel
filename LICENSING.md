# Licensing Formal Chisel

The [Apache License 2.0](LICENSE) applies to original Formal Chisel contributions
that their authors have authority to license, including original compiler,
generator, verification, test and documentation code. The Cargo license field
describes the original Rust project. Existing notices, upstream portions of
mixed files, hardware ports, third-party files and privately supplied IP retain
their respective terms. Translating code or changing its representation does
not establish new ownership. Keep [NOTICE](NOTICE) with the project.

## Source inventory

The [license index](third_party/licenses/index.tsv) maps upstream paths to
byte-preserved copies by SHA-256. Identical files share a copy. It includes
optional tools and test dependencies even when they are absent from a product.
The audit checked the source archives against [the generator lock](cold/sources.lock)
and [the SoC lock](cold/chipyard/system.lock) and searched those and additional
cached Chipyard archives for standalone license, copying, notice, copyright
and attribution files. A dash means no matching document was found. Archive
names can differ for the same revision. This inventory does not certify every
source header, transitive dependency or generated artifact.

| Material | Terms and attribution |
| --- | --- |
| BOOM, Rocket Chip, Berkeley HardFloat, Chisel, CDE and Diplomacy | Keep the [revision and notice map](cold/boom-licenses/README.md), its license files and grouped headers, plus [BOOM v3 notices](cold/chipyard/boom3/BOOM-notices.txt). Both BOOM pins share license texts. Native module descriptions, embedded templates and modified generators in cold/boom, cold/meta and cold/chipyard can contain upstream material. Diplomacy declares Apache-2.0 in its build. |
| CIRCT adaptations | The direct pipeline adaptations in cold/direct/dce.h and width_slice.h retain [Apache-2.0 with LLVM exceptions](cold/direct/LICENSE.circt). |
| VexiiRiscv | Keep the [CPU](cold/chipyard/vexii_native/LICENSE.vexii) and [SpinalHDL library](cold/chipyard/vexii_native/LICENSE.spinal-lib) MIT notices for the native port. The Chipyard wrapper and SpinalHDL core have separate entries in the index. |
| Chipyard, Rocket Chip blocks, inclusive cache, TestChipIP, Sodor, Ibex and CVA6 | Use each revision's indexed texts and individual headers. Distinguish wrappers from CPU RTL and submodules. For instance, CVA6 register_interface headers specify [Solderpad 0.51](third_party/licenses/cva6-axi-3f5d5b54/LICENSE). |
| Sail and build dependencies | The index includes the Sail RISC-V 0.17.1 simulator's packaged notices. Review the separately fetched [Lean model and runtime](cold/sail/setup.sh) independently. For binary or tool bundles also inventory linked libraries, Rust dependencies in Cargo.lock, Scala/Maven artifacts, Lean, CIRCT/LLVM and any other shipped tools at their actual versions. |

### Unresolved permissions

* Shuttle cb9313d has no standalone license in the pinned archive. DCache.scala,
  Bundles.scala and TLB.scala reference a missing LICENSE.Berkeley. This affects
  review of both Shuttle variants, including cold/chipyard/shuttle and
  cold/meta/shuttle.*.
* CVA6 wrapper 187ed3c references LICENSE and LICENSE.SiFive in Scala headers
  but neither file is in that archive. The CVA6 CPU license alone does not
  resolve the wrapper's terms.

Obtain confirmation of the applicable grants and notices before redistributing
these portions, including embedded or translated copies. Exclude unresolved
material from public releases until cleared. A build selecting another core
can still embed these templates in its generator binary.

## Releasing a generator or hardware product

1. Record the specification, revisions and exact content shipped. Inspect
   compiled generators, embedded templates, black boxes, imported RTL, memory
   models, firmware, verification models and linked libraries separately.
2. The compiler license alone does not determine the license of emitted
   SystemVerilog. Choose terms for your original output only to the extent you
   control it. Trace copied or adapted content back to each input. Repeat this
   review for netlists, FPGA images and manufactured designs, including any
   fabrication, patent and deployment rights needed.
3. Keep required source headers, mark modified files and ship applicable
   license texts, copyright notices, disclaimers and attributions alongside
   the deliverable. Check any source delivery obligations. If lowering strips
   comments, retain provenance through a per-module mapping and ensure all
   required notices survive in the required form. Verify the actual package.
   The index is a reference, not an automatic packaging step.
4. For proprietary cores, check the contract separately for use, modification,
   translation, verification, third-party access, redistribution and tape-out.
   Keep restricted inputs, cached generators, traces, logs, proofs exposing
   implementation details and derived outputs in approved storage. Publish
   only independently distributable adapters and authorized interface details.
   A public adapter grants no rights to the attached IP.

When updating pins, compare new headers and license files, preserve their
original bytes, refresh the index and revisit unresolved permissions.
