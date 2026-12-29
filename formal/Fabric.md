# Lean 4 checks for the nonblocking Chipyard fabric

A shared `NativeFabric` product has **nine** checked Lean source files.
`Platform.lean` covers the linked system and its negotiated parameters.
The other eight cover the selected fabric RTL, including the transaction
depth and number of clients. These are safety proofs over two-state logic.
For example, a store-conditional without a matching reservation cannot
reach the memory issue state, regardless of the number of stalled cycles.

## Generate and inspect a product

With the native tools and public archives provisioned, run from the repo root.

```sh
make protocol-products
cd build/products/cva6_smp
cat fabric.json
cat Composition.lean
```

The target compiles one archive, then uses different CDE specs to build
five systems. The CVA6 pair uses two write-through invalidation ports.
The mixed systems exercise those ports alongside TileLink-C clients. See
[generator usage](../cold/chipyard/GENERATORS.md) and the
[CPU contract](../cold/chipyard/CPU_ADAPTERS.md).

To replay just the eight fabric modules in a delivered product with
Lean 4.19.0 on PATH, use a fresh module directory. This rechecks the
published math. Re-elaborate the spec to also re-extract RTL, verify links
and check the platform.

```sh
python3 - <<'PYTHON'
import os
import subprocess
import tempfile
from pathlib import Path

with tempfile.TemporaryDirectory() as work:
    modules = "Slot Directory Monitor Atomic Memory Fabric Transaction Composition"
    for name in modules.split():
        subprocess.run(
            ["lean", "-DwarningAsError=true", "-o", Path(work) / (name + ".olean"), name + ".lean"],
            env=dict(os.environ, LEAN_PATH=work), check=True,
        )
PYTHON
```

## What is proved

| Generated module | Principal claim |
| --- | --- |
| [Slot](Slot.lean.in) | Defines the projected register transition and the scheduler conditions used by both manager proofs. The generator supplies the concrete register types, port map and CIRCT logic. |
| [Directory](Directory.lean.in) | The winning A mask is one-hot at the encoded source. After a grant, any lookup of that line includes the previous owner until another grant for the same line. Arbitrarily many intervening table collisions are allowed. |
| [Fabric](Fabric.lean.in) | `line_exclusion` proves a pair invariant from reset over arbitrary-length traces. Two live A transactions cannot own one line. A C writeback may overlap A only during collection or snoop. Snoop cannot finish until C drains. `rules` covers probe and invalidation clearing, installation on grant, D acceptance and waiting for E. |
| [Monitor](Monitor.lean.in) | `sc_history` equates the actual pass comparator with an unbroken successful LR since reset at the exact address and size. A new LR or SC consumes the issuer's old reservation. A peer grant, dirty C, store, AMO or successful SC kills same-line reservations. The history records simultaneous inputs and the RTL's LR-response priority. |
| [Transaction](Transaction.lean.in) | Legal aligned W/D atomics capture one sector. Each step preserves address, opcode and mask until completion. A successful AMO read causes a write issue. A failed read goes to denied completion. The write response leaves the saved data intact. The D datapath suppresses EXOKAY on denial. |
| [Atomic](Atomic.lean) | The extracted ALU implements ADD, CLR, XOR, OR, signed and unsigned MIN/MAX and SWAP in the addressed lane, preserving bytes outside the write mask. CLR uses CVA6's inverted operand for AND. Where `NativeAXI4TL` is linked, the proof also covers first-beat authorization, size, alignment, operand, strobes, both result statuses and the selected half of the old sector. |
| [Memory](AXI.lean.in) | From reset, AXI ID ownership, ring order and capacity are invariant under interleavings, wraparound and stalls. A live ID retains its payload and tag. A successful two-beat read assembles the original low and high halves. W beats select the right bytes. Response arbitration and refill address checks cover simultaneous local and RAM replies. |
| [Composition](Composition.lean.in) | Imports the other proofs. `owner_probed` connects the directory to the installed bit. `captured_read` carries two AXI read beats and their tag through the response mux to the saved result. `atomicity`, `write_once` and `atomic_beats` link line exclusion, the ALU and AXI write data over an unbounded write window. `sc_from_history` and `no_store` connect the monitor to the selected slot and rule out memory issue on a miss through retirement. |

A 64-byte line contains four 128-bit sectors. The atomic theorems concern
a single naturally aligned 32- or 64-bit operation in tracked RAM. The
read-modify-write window starts at a successful tagged read, covers any
number of issue and response stalls, and ends at the matching write
response. The lock lasts through D or GrantAck. A successful masked write
is the observable memory update under the RAM contract. A denied response
reports a fault. The proofs make no rollback claim about a failing device.

### Why the C admission rule matters

The earlier manager admitted a fresh ReleaseData whenever there was a free
slot. A late same-line writeback could therefore enter after an AMO read.
The current conflict equation blocks that case, allows dirty writebacks
to drain while A is snooping and keeps clean ProbeAck independent of free
slots. The [directed regression](../tests/fabric_nb.sv) offers the conflicting release
after the AMO read response and through the final D handshake. Removing the gate
also gives a Lean counterexample to `preserve`.

## From SystemVerilog to the checked transitions

1. Native CDE and Diplomacy resolve the ordered clients, memory credits,
   adapter choices and edge widths. The driver copies the selected
   primitives to a private directory. It starts the proofs alongside tile
   elaboration and CIRCT lowering. Before publication it checks that the
   exact primitive bytes, tile list and depth agree with the linked system
   and that each required file occurs once. The linked top and the
   platform parameters are checked separately.
2. [Manager extraction](../cold/chipyard/fabric_proof.py) projects a
   context, one snoop target bit, one reservation, and one result sector.
   It translates ordered nonblocking assignments with old-state reads
   and last-assignment priority. [Directory extraction](../cold/chipyard/directory_proof.py)
   projects a watched row and the actual client vector.
   [Atomic extraction](../cold/chipyard/atomic_proof.py) selects the ALU
   and optional AXI command and reply logic. The generated combinational
   modules go through native `circt-verilog --ir-hw`. The
   [HW/comb importer](../cold/chipyard/comb_proof.py) checks port types
   and translates supported SSA operations to fixed-width Lean bit vectors.
3. The [AXI extractor](../cold/chipyard/axi_proof.py) parses the restricted
   clocked RTL in `NativeMemory.sv` and `NativeResponses.sv` directly. It
   checks the interface and sizes, models indexed register arrays, and
   derives the ordered next-state assignments. Unsupported constructs
   stop generation. These paths use the emitted primitives and require
   neither a JVM nor pre-elaborated FIRRTL.
4. Lean checks the transition properties with `bv_decide` and applies
   induction to histories, slot pairs, the directory and the AXI rings.
   The proofs run in a fresh module directory. Only source certificates
   and their manifest hashes are published. No prior product, compiled
   proof or solver response is an input to a cold build or archive reuse.

## Assumptions and limits

* `Legal`, `Shared` and `Against` state the manager cuts. A fresh operation
  selects one free context, continuations select the matching collecting
  context, and the selected request is eligible. The two projections see
  the same winning bus. Memory and D selections belong to the appropriate
  phase. A set mask bit implies a nonempty reduction. The trace proof
  does not derive every cut from the full crossbar or scheduler.
* The result and monitor cuts use the addressed element, the matching
  reply and the initiator's current reservation. Local target bits come
  from the directory vector. The connection hypotheses in
  `Composition.lean` identify these samples explicitly. AXI payload,
  tag and lane conclusions concern the same accepted command and ID
  until release, with the specified handshakes and response channels.
* Clients must honor TL-C permission, probe, beat ordering and GrantAck
  rules. A write-through client must finish invalidating stale data before
  acknowledgement. Memory must honor AXI IDs and byte strobes and return
  successful writes consistently. All writers must participate in the
  same coherence domain. A reset starts a new history.
* The trusted base includes the SV projection, restricted parsers, CIRCT,
  wrapper checks and Lean's native certificate checking used by
  `bv_decide`. A digest pins the reviewed manager wiring outside the
  extracted cones. A wiring mismatch requires review of the projection.
  The digest is a compatibility guard, with no semantic proof of the
  omitted wiring. Internal caches, arbitrary vendor RTL, four-state
  behavior, liveness, fairness, RVWMO, ISA execution and whole-SoC
  equivalence are outside the theorems.

Run `make verify-fabric-proofs` for translation, mutation, scheduling
and digest checks. `make verify-protocol-adapters` also builds actual
products, runs the RTL protocol regressions and checks linked interfaces.
`make boot-protocol-adapters` runs dirty handoffs and contended SMP tests.
