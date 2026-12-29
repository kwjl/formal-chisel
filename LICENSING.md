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

### Automated product packaging

Keep `FC-LICENSES.txt` with the RTL. The file contains original license texts,
project notices and a conservative set of upstream attributions. Inclusion does
not establish that every dependency is in a particular product. The file is
collateral, never a synthesis input.

* `fc compile-generator` embeds the bundle as a checksummed member in format 2
  archives. `fc inspect-generator` checks its digest. Nested module and peripheral
  bundles travel with the outer archive. Older readers need an update.
* `fc elaborate` copies that bundle verbatim. All generator configurations
  receive the full inventory, including unused adapters. Keep private and public
  inputs in separate generators. Version 1 archives remain readable and get
  a local fallback inventory on emission. Recompile to capture source-specific
  notices and embed them in the archive itself.
* Chipyard standalone, native and reference builds include the bundle in
  the RTL directory and hash it in manifest.json. The common inventory covers
  BOOM and Rocket. Built-in CPU selections add the corresponding indexed
  documents. Existing discrete credits and licenses remain in place.
* The Rust CLI emits the common BOOM/Rocket and compiler inventory for
  `module`, `cold`, `build`, `boom` and `lower`. Split RTL cache keys include
  the notice bytes. Use a separate output directory for each deliverable.

For external inputs, assemble an approved plain-text file of additional
notices and set `FC_EXTRA_NOTICES` to its absolute path **at compilation**.
For example, from the repository root with an existing attribution file,

```sh
FC_EXTRA_NOTICES="$PWD/approved.txt" fc compile-generator   --sources examples/ProductRegister.scala --top ProductRegister --output build/device.fcgen
unzip -p build/device.fcgen FC-LICENSES.txt
```

The same variable applies to direct RTL builds. Version 2 elaboration uses the
embedded bytes, independent of the environment. Keep the combined bundle within
4 MiB. Supply only notices cleared for every recipient. Arbitrary input licenses
are not inferred. Review black boxes, private adapters and custom source trees
separately. Checksums detect corruption but do not authenticate a publisher.
Run `python3 tests/license_bundles.py` for offline checks.

## Public source release

Run `make release-source` to check **committed HEAD** and produce
`build/formal-chisel-public.tar.gz`. The target builds a temporary Git archive,
checks its contents and replaces the output only on success. Uncommitted
changes are excluded. Use `make check-release` to run the checks without
writing a release. Use Python 3.12 or later.

**Keep the existing Git history private.** Earlier commits contain the
removed Shuttle ports. Publish the checked archive or initialize a fresh
repository from its extracted contents. Do not publish this checkout, its
ancestors, tags, forks, tool caches or a previously built compiler. Rebuild
tools from the public snapshot. This process does not rewrite history or
retract previously distributed copies.

The source checks verify indexed license hashes, lock coverage and required
notices. They reject known external input hashes, excluded paths, binary and
archive files and recognizable Shuttle or CVA6 wrapper definitions. The
[external fingerprints](third_party/licenses/external.sha256) cover files
over 64 bytes in the two pinned source archives. Update these and the
[port hashes](cold/chipyard/shuttle/ports.lock) after any approved pin change.
The public tree retains original integration code, tests and configuration
examples. The CVA6 CPU and its separately licensed dependencies are distinct
from the excluded Chipyard wrapper.

Check generator and Chipyard RTL packages individually before release.

```sh
python3 scripts/release_licenses.py --product build/generators/chipyard.fcgen
python3 scripts/release_licenses.py --product build/products/boom64
```

These checks reject review warnings, stale or missing inventories, checksum
failures and known restricted hardware. They cannot identify all modified or
renamed derivatives or establish rights to arbitrary input files. Review
unrecognized and proprietary components separately. Do not ship a directory
of mixed public and private products.

## Optional external cores

The default public matrix includes 11 standalone CPUs and 13 configurations
per system mode with BOOM-64. Shuttle, Shuttle3 and CVA6 require explicit
selection. No automatic download or ordinary cache fallback is allowed for
the two unresolved archives. See the [upstream investigation](third_party/licenses/UNRESOLVED.md).

Set `FC_EXTERNAL_CORES` to an absolute private directory containing only the
authorized inputs you need. Use the exact archive hashes in
[cold/chipyard/system.lock](cold/chipyard/system.lock).

* `cva6-wrapper-187ed3cd126c68659f446c963599525c2bf58420.tgz` enables CVA6,
  including the CVA6 generator preset and protocol-product examples.
* `shuttle-cb9313d03637ca52d0ccf27ac8e986a0d454befb.tgz` enables the Scala
  Shuttle reference. Native Shuttle also requires the separately authorized
  C++ integration and Chisel ports at the relative paths in
  [ports.lock](cold/chipyard/shuttle/ports.lock). The upstream tarball alone
  does not provide these ports.

```sh
export FC_EXTERNAL_CORES=/absolute/private/core-inputs
make hybrid-tools
cold/native/build.sh --with-shuttle
python3 cold/chipyard/build.py --cores shuttle shuttle3
python3 cold/chipyard/build.py --cores cva6
```

The optional compiler lives under `.tools/private/shuttle`. The public
compiler excludes that entry point. Keep optional products private, including
archives containing an unused CVA6 preset. The checksums protect integrity
and do not confer distribution rights.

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
   Compare the resulting package with the index and your actual inputs.
4. For proprietary cores, check the contract separately for use, modification,
   translation, verification, third-party access, redistribution and tape-out.
   Keep restricted inputs, cached generators, traces, logs, proofs exposing
   implementation details and derived outputs in approved storage. Publish
   only independently distributable adapters and authorized interface details.
   A public adapter grants no rights to the attached IP.

When updating pins, compare new headers and license files, preserve their
original bytes, refresh the index and revisit unresolved permissions.
