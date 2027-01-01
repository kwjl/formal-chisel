import CIRCTNext
import NativeRewrite

/- Checked bridge from next-state SSA wire values to the bit-vector
   operations used by the symbolic BOOM register banks. -/
namespace CIRCTSSA.Private.Ports
open Design BitVec
set_option maxHeartbeats 3000000

variable {d : Design} {f : Nat → Nat} {w a b c : Nat} {ws v : Array Nat}

theorem saved {x : BitVec w} (h : Holds d f a x)
    (ok : a < d.limit) (j : Nat) (hj : j < d.regs) (pin : Next.slot d j = a) :
    BitVec.ofNat w (run d.graph (regs d f) (pins d f)).2[j]! = x := by
  rw [Next.successor _ _ _ _ hj, pin]
  have eq : pins d f ++ regs d f = start d f := by
    unfold pins regs
    rw [Array.extract_append_extract]
    simp [base, start]
  have last := h d.count (Nat.le_refl _) ok
  unfold stage at last
  rw [List.take_of_length_le (by simp [graph])] at last
  unfold Next.wires
  rw [eq, last]
  simp

theorem addWord (x y : BitVec w) (hx : v[a]! = x.toNat) (hy : v[b]! = y.toNat) :
    denote ws v ⟨.add,w,a,b,0⟩ = (x + y).toNat := by simp [denote, hx, hy]

theorem shiftLeftWord (x y : BitVec w) (hx : v[a]! = x.toNat) (hy : v[b]! = y.toNat) :
    denote ws v ⟨.shl,w,a,b,0⟩ = (x <<< y).toNat := by
  simp only [denote, hx, hy]
  exact NativeRewrite.ssaLeft x y

theorem wordAnd (x y : BitVec w) (hx : v[a]! = x.toNat) (hy : v[b]! = y.toNat) :
    denote ws v ⟨.and,w,a,b,0⟩ = (x &&& y).toNat := by simp only [denote, hx, hy]; rfl

theorem wordOr (x y : BitVec w) (hx : v[a]! = x.toNat) (hy : v[b]! = y.toNat) :
    denote ws v ⟨.or,w,a,b,0⟩ = (x ||| y).toNat := by simp only [denote, hx, hy]; rfl

theorem wordXor (x y : BitVec w) (hx : v[a]! = x.toNat) (hy : v[b]! = y.toNat) :
    denote ws v ⟨.xor,w,a,b,0⟩ = (x ^^^ y).toNat := by simp only [denote, hx, hy]; rfl

theorem unequal (x y : BitVec w) (hx : v[a]! = x.toNat) (hy : v[b]! = y.toNat) :
    denote ws v ⟨.ne,1,a,b,w⟩ = (ofBool (x != y)).toNat := by
  simp only [denote, hx, hy, toNat_ofBool]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp [BitVec.toNat_eq])

theorem unsignedLt (x y : BitVec w) (hx : v[a]! = x.toNat) (hy : v[b]! = y.toNat) :
    denote ws v ⟨.ult,1,a,b,w⟩ = (ofBool (BitVec.ult x y)).toNat := by
  simp only [denote, hx, hy, toNat_ofBool]
  rfl

theorem selectBit (s x y : Bool) (hs : v[a]! = (ofBool s).toNat)
    (hx : v[b]! = (ofBool x).toNat) (hy : v[c]! = (ofBool y).toNat) :
    denote ws v ⟨.mux,1,a,b,c⟩ = (ofBool (bif s then x else y)).toNat := by
  simp only [denote, hs, hx, hy]; cases s <;> rfl
end CIRCTSSA.Private.Ports
