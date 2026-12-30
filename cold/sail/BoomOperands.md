# BOOM integer operand provenance

The Sail runner calls `tests/sail_boom_operands.py` on the mixed product's
`BoomTile.sv`. Python declares typed observation points. The native
CIRCT translator follows the wires and register next-state expressions,
emitting `BoomOperandViews.lean`. It checks equal expressions before
sharing a definition across lanes or ports. The runner also crosses two
source tags in one rename lane and two read responses in one ALU lane
in separate in-memory copies. Both must fail replica comparison.

## What the Lean proof checks

* `Operands.lookup` reads both physical tags from 32 packed speculative
  rename rows at the instruction's logical register indices.
* `scheduled` and `read_ok` cover all six integer ALU reads, with all
  ten bank requests symbolic. Each enabled ALU request selects one of
  six RAM ports with the requested address. The registered return mask,
  RAM address, read enable and bank selection determine the response.
  `store_ok` checks a single write through the shared logic of each of
  five channels to the correct bank and row.
* `forwarded` relates the data entering execution to the physical file
  updated by the registered bypass input and the three ALU responses.
  At most one writer may match each requested tag. `fetched` combines
  lookup, issue requests, return and forwarding. `zero` specializes the
  result to an architectural zero source given `m.reg 0 = 0`.
* `Attempt.fromBoomOperands` supplies these values to the existing
  execution and retirement proof for any ALU lane and retirement lane.
  `start_ok`, `idle_ok` and `edge_ok` check all committed map rows on
  reset, a disabled write and a single enabled lane-zero write.
  `preserved` proves the architectural register relation survives a
  write with a fresh legal tag and nonzero logical destination.

## Scope

The RAM model is a function at the pins of two 50-row memories. Legal
tags are below 100. Simultaneous conflicting writes and macro timing
need separate justification. The selected instruction requests two
integer reads without bypass hints. Its source map must reach arbitration
and represent the architectural register file after forwarding. The
proof keeps speculative and committed maps distinct. It does not derive
this relation for arbitrary speculation, squash, same-cycle rename
dependencies or free-list reuse. Retirement still needs the selected
ROB identity, integer destination and survival through intervening
writes. The result covers the existing integer instruction fragment.

## From a single read to a history

[BoomReach](BoomReach.lean) builds a schedule starting with the reset
rename maps. An arbitrary architectural file initializes the physical
storage at the mapped tags. This initialization is a choice of starting
relation, independent of the reset behavior of a particular SRAM macro.
Every tag is below 100 and distinct from every other live tag. Tag 32
starts out free. An instruction writes the free tag and releases its
old destination when committing. A write to x0 leaves the map unchanged
and returns the unused tag. This schedule needs only one free tag and
works for arbitrarily long lists of supported instructions.

[SpecMap](SpecMap.lean) applies the translated transition to 32 speculative
rows, 32 committed rows and 16 snapshots of 32 rows. On a clean issue
edge, only the speculative map changes. On the commit edge, the
speculative bank holds and the committed map catches up. `pairedMaps`
checks both banks on those edges. `rollback` and `mispredict` verify
restoration from the committed map and the indexed branch checkpoint,
respectively, with the latter taking priority. The restoration results
are local control properties. They leave checkpoint creation and
whether a recovery was required as separate obligations.

`step` constructs the ROB observation at bank zero, supplies the old
and new physical tags, checks the destination and write data and
feeds the resulting file into the next instruction. `refines` proves
the register correspondence and event ranks for a finite image prefix.
The premise `programAt` checks word identity and legality at consecutive
PCs. It mentions neither expected values nor a reference retirement trace.

## Younger writeback first

[BoomReorder](BoomReorder.lean) treats a separate two-instruction window.
The second tag must be free, in range and different from the first tag.
The older destination must differ from both source fields of the younger
word. This conservative check includes unused immediate bits. The two
destinations may name the same architectural register.

The younger operation sees the new speculative map and the old physical
file. `sameReads` proves that it can read before the older producer has
written. `issuedEarly` relates the actual younger write port to its result
with the older instruction already complete. `commute` proves the two
physical writes can be reversed. `reversed` checks both retirement
observations using the file **after both writes** and relates all final
mapped registers to two generated Sail executions. `twoWriters` exercises
the same destination twice, writing p33 before p32 and retiring p32
before p33.

These witnesses choose the issued instructions, free tags, transfer
conditions and ready ROB head at the observation boundaries. They do
not prove the actual allocator and issue queue always produce those
choices, that the full ROB can reach those observations, or that every
out-of-order interleaving is safe.
