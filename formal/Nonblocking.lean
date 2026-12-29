import Std

/- Abstract admission and reservation rules at the shared coherence point.
   A line stays locked through both memory phases of an AMO. Dirty C
   responses service the holder and do not count as new A-side locks. -/
namespace Nonblocking

def line (address : Nat) := address / 64

def admit (depth : Nat) (live : List Nat) (address : Nat) : List Nat :=
  if live.length < depth - 1 ∧ line address ∉ live then line address :: live else live

theorem admit_safe {depth : Nat} {live : List Nat} (address : Nat)
    (distinct : live.Nodup) (credit : live.length < depth) :
    (admit depth live address).Nodup ∧ (admit depth live address).length < depth := by
  unfold admit
  split
  · rename_i h
    exact ⟨List.nodup_cons.mpr ⟨h.2, distinct⟩, by simp only [List.length_cons]; omega⟩
  · exact ⟨distinct, credit⟩

theorem locked {live : List Nat} {address : Nat} (depth other : Nat)
    (h : line address ∈ live) (same : line other = line address) :
    admit depth live other = live := by
  simp [admit, same, h]

abbrev Reservation := Option (Nat × Nat)

def invalidate (store : Nat) (r : Reservation) : Reservation :=
  r.filter fun p => decide (line p.1 ≠ line store)

def sc (address size : Nat) (r : Reservation) : Bool × Reservation :=
  (decide (r = some (address, size)), none)

theorem store_kills_lr {address store : Nat} (size : Nat)
    (same : line store = line address) :
    sc address size (invalidate store (some (address, size))) = (false, none) := by
  simp [sc, invalidate, same]

theorem unrelated_preserves {address size : Nat} (stores : List Nat)
    (different : ∀ s ∈ stores, line address ≠ line s) :
    sc address size (stores.foldl (fun r s => invalidate s r) (some (address, size))) =
      (true, none) := by
  induction stores with
  | nil => simp [sc]
  | cons s rest ih =>
    have ne := different s (by simp)
    simp only [List.foldl_cons]
    rw [show invalidate s (some (address, size)) = some (address, size) by
      simp [invalidate, ne]]
    exact ih (fun a ha => different a (List.mem_cons_of_mem _ ha))

theorem sc_consumes (r : Reservation) (address size next width : Nat) :
    sc next width (sc address size r).2 = (false, none) := by simp [sc]

theorem exact_match (a b s t : Nat) :
    (sc a s (some (b, t))).1 = true ↔ b = a ∧ t = s := by simp [sc]

-- Byte strobes expand to a bit mask at the memory boundary.
theorem masked_update (old operand mask : BitVec 128) :
    let updated := (old &&& ~~~mask) ||| (operand &&& mask)
    (updated &&& ~~~mask) = (old &&& ~~~mask) ∧
    (updated &&& mask) = (operand &&& mask) := by
  dsimp
  bv_decide

end Nonblocking
