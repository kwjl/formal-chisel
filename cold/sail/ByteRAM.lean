import MemoryImage

/-! General byte effects of naturally aligned RV64 scalar memory instructions.
The byte map can be partial outside the accessed words. -/
noncomputable section
namespace SailBridge.Memory.Scalar
open RVFI Sequence LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

abbrev Size := BitVec 2
def off (a : Word) := (a.extractLsb' 0 3).toNat

theorem sizes (n : Size) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by bv_decide -enums

theorem split (a : Word) : a.toNat = baseOf (index a) + off a := by
  simp [index,baseOf,off,Nat.shiftRight_eq_div_pow]
  have small := a.isLt
  omega

theorem fits (a : Word) (n : Size) (ok : aligned a n = true) :
    off a + width n ≤ 8 := by
  have h : (a.extractLsb' 0 3).zeroExtend 4 ≤
      (if n = 0 then 7 else if n = 1 then 6 else if n = 2 then 4 else 0) := by
    unfold aligned at ok
    bv_decide -enums
  rcases sizes n with rfl|rfl|rfl|rfl <;> simp [BitVec.le_def,width,off] at * <;> omega

def putN {w : Nat} (s : State) (a : Nat) (d : BitVec w) : Nat → State
  | 0 => s
  | n+1 => let t := putN s a d n
           {t with mem := t.mem.insert (a+n) (d.extractLsb' (8*n) 8)}

theorem write (s : State) (a d : Word) (n : Size) :
    write_ram .Write_plain (.Physaddr a) (width n) (payload d n) () s =
      .ok true (putN s a.toNat (payload d n) (width n)) := by
  rcases sizes n with rfl|rfl|rfl|rfl <;> rfl

theorem regs {w} (s : State) (a : Nat) (d : BitVec w) (n : Nat) :
    (putN s a d n).regs = s.regs := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem contents {w} (s : State) (a : Nat) (d : BitVec w) (n x : Nat) :
    (putN s a d n).mem[x]? =
      if a ≤ x ∧ x < a+n then some (d.extractLsb' (8*(x-a)) 8) else s.mem[x]? := by
  induction n with
  | zero => simp [putN]; omega
  | succ n ih =>
    simp only [putN,Std.ExtHashMap.getElem?_insert,beq_iff_eq,ih]
    by_cases h : x = a+n
    · subst x; simp
    · rw [if_neg (by omega)]
      have iff : (a ≤ x ∧ x < a+n) ↔ (a ≤ x ∧ x < a+(n+1)) := by omega
      simp only [iff]

theorem readN (s : State) (a : Nat) (v : Word) (n : Size)
    (h : ∀ i : Nat, i < width n → s.mem[a + i]? = some (byte v i)) :
    (PreSail.readBytes (width n) a : SailM _) s = .ok (payload v n,none) s := by
  rcases sizes n with rfl|rfl|rfl|rfl
  · change (PreSail.readBytes 1 a : SailM _) s = _
    simp only [PreSail.readBytes]
    erw [bind_ok (read_byte _ _ _ (h 0 (by decide)))]
    rfl
  · change (PreSail.readBytes 2 a : SailM _) s = _
    simp only [PreSail.readBytes,bind_assoc]
    erw [bind_ok (read_byte _ _ _ (h 0 (by decide)))]
    erw [bind_ok (read_byte _ _ _ (h 1 (by decide)))]
    let x := byte v 1 ++ byte v 0
    have eq : x = v.extractLsb' 0 16 := by unfold x byte; bv_decide -enums
    change EStateM.Result.ok (x,none) s = _
    rw [eq]; rfl
  · change (PreSail.readBytes 4 a : SailM _) s = _
    simp only [PreSail.readBytes,bind_assoc]
    erw [bind_ok (read_byte _ _ _ (h 0 (by decide)))]
    erw [bind_ok (read_byte _ _ _ (h 1 (by decide)))]
    erw [bind_ok (read_byte _ _ _ (h 2 (by decide)))]
    erw [bind_ok (read_byte _ _ _ (h 3 (by decide)))]
    let x := byte v 3 ++ byte v 2 ++ byte v 1 ++ byte v 0
    have eq : x = v.extractLsb' 0 32 := by unfold x byte; bv_decide -enums
    change EStateM.Result.ok (x,none) s = _
    rw [eq]; rfl
  · rw [payload_full]
    exact read_bytes s a v h

theorem ram (s : State) (a v : Word) (n : Size)
    (h : ∀ i : Nat, i < width n → s.mem[a.toNat + i]? = some (byte v i)) :
    read_ram .Read_plain (.Physaddr a) (width n) false s = .ok (payload v n,()) s := by
  simp only [read_ram,pure_bind,PreSail.sail_mem_read,bind_assoc]
  erw [bind_ok (readN s a.toNat v n h)]
  rfl

end SailBridge.Memory.Scalar
