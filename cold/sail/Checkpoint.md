# BOOM branch checkpoints

Run `make verify-sail` to translate the mixed product's `BoomTile.sv`
and check the proofs. The [bindings](../../tests/sail_checkpoint.py)
select the next values of all 512 physical-tag registers in
`RenameMapTable`, the allocation masks and the three decoder-to-rename
paths in `BoomCore`. The generic CIRCT translator emits the logic into
`build/rvfi/CheckpointViews.lean`. It rejects disagreeing lane replicas.

## Which map is saved

[CheckpointHW](CheckpointHW.lean) treats the three branch tags,
checkpoint enables and destination remaps as separate inputs.
A checkpoint at lane zero sees the incoming speculative map updated
through lane zero. Lane one sees the updates through lane one, and
lane two sees all three updates. A bank without a matching checkpoint
keeps its old contents. For duplicate tags the last matching lane wins.

`capture_ok` covers every four-bit tag. One symbolic proof checks the
rows of bank zero for arbitrary remaps, maps and tags shifted by a
symbolic offset. Subtracting the offset modulo 16 converts a comparison
with the offset to a comparison with zero. Lean then reduces each
other bank's own generated function against the shifted result. The
proof therefore still depends on the individual wires of all 16 banks.

## What can reach recovery

[Checkpoint](Checkpoint.lean) checks a sequence of lane-zero edges.
For every edge `emitted` relates the updated speculative map, committed
map and every checkpoint bank to the generated next-state pins.
`recover` saves a map and proves that misprediction recovers exactly
that map after any finite sequence with no overwrites of the selected
tag. `restore` checks rollback against the current committed map.
The [map equations](SpecMap.lean) give misprediction priority over
rollback. These transitions model register updates rather than all the
ways a full processor might produce their input signals.

[CheckpointTags](CheckpointTags.lean) supplies the tag preservation
argument for a stream of younger requests.

* `allocated` checks all three decode lanes. Every accepted branch must
  be requested and have space. The chosen tags are pairwise distinct
  and absent from the incoming mask. `tracked` computes membership
  in the updated mask from those allocations and the resolution mask.
* `protectedTag` starts with an available slot. It uses the allocator
  for lane-zero requests and stalls a branch on a full mask. Other
  tags may be resolved. The selected branch remains unresolved until
  the final misprediction, so its bank cannot be overwritten.
* `cold` starts at arbitrary flops. Joint reset clears the allocator and
  initializes both active maps. The banks can still contain arbitrary
  bits. The first branch overwrites its bank. In this instance no
  younger resolution signals are asserted.
* `transfer` checks the tag, type, short-forward-branch flag and valid
  register, plus the checkpoint tag and enable on dispatch.
  `delivered` uses the actual arriving bits to save the selected
  checkpoint, including any number of held rename cycles with changing
  decode data.

The allocation stream excludes intervening pipeline flushes and
mispredictions. The first checkpoint uses a branch without a destination
remap. Decode acceptance, dispatch and hold conditions are supplied
at the cuts. Younger requests use the lane-zero allocation-to-rename
connection by construction. The proofs do not derive the whole issue
schedule, prove that the branch prediction was wrong, or exclude a stale
resolution from another generation of the same tag. They concern tag
and map state. Correct data after recovery also requires physical write
isolation and correct retirement.
