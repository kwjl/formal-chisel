import CIRCTCommands
import CIRCTFrames
import CIRCTMap

/- The row map must be the restriction of the actual bundled state
   projection on every physical row. Bounds below concern the row being
   observed; no assumption about the write address is necessary. -/
namespace CIRCTSSA.Private.Projected
open BoomSRAM
variable {r m k : Nat}

structure Layout (r m k : Nat) (p : BitVec m → BitVec k)
    (P : BitVec (r*m) → BitVec (r*k)) : Prop where
  wide : 0 < m
  narrow : 0 < k
  clear : P 0 = 0
  atRow : ∀ (x : BitVec (r*m)) (j : Nat), j < r →
    (P x).extractLsb' (j*k) k = p (x.extractLsb' (j*m) m)

theorem rows {x y : BitVec (r*k)} (pos : 0 < k)
    (h : ∀ j, j < r → x.extractLsb' (j*k) k = y.extractLsb' (j*k) k) : x = y := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  intro i hi
  have hr := h (i/k) ((Nat.div_lt_iff_lt_mul pos).mpr hi)
  have eq := congrArg (fun z => z.getLsbD (i%k)) hr
  simpa only [BitVec.getLsbD_extractLsb', Nat.mod_lt i pos, decide_true, Bool.true_and,
    Nat.div_add_mod' i k] using eq

theorem observe (pos : 0 < m) (q a : Nat) (x : BitVec m) (j : Nat) (lo : j < r) :
    (BitVec.ofNat (r*m) (Memory.inject (r*m) m q a x.toNat)).extractLsb' (j*m) m =
      if j = a then x else (BitVec.ofNat (r*m) q).extractLsb' (j*m) m := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  intro i hi
  have bound : j*m+i < r*m := by
    have t := Nat.mul_le_mul_right m lo
    rw [Nat.succ_mul] at t
    omega
  have div : (j*m+i)/m = j := by
    rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt hi, Nat.add_zero]
  have rem : (j*m+i)%m = i := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
  split
  · next eq =>
    subst a
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, bound, decide_true,
      Bool.true_and, Memory.inject_row _ _ _ _ _ _ pos x.isLt, lo, div, rem,
      and_self, if_true]
    rfl
  · next neq =>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, bound, decide_true,
      Bool.true_and, Memory.inject_row _ _ _ _ _ _ pos x.isLt, div, neq, and_false, if_false]

variable {p : BitVec m → BitVec k} {P : BitVec (r*m) → BitVec (r*k)}

theorem commute (L : Layout r m k p P) (q a : Nat) (x : BitVec m) :
    P (BitVec.ofNat (r*m) (Memory.inject (r*m) m q a x.toNat)) =
    BitVec.ofNat (r*k) (Memory.inject (r*k) k (P (BitVec.ofNat (r*m) q)).toNat a (p x).toNat) := by
  apply rows L.narrow
  intro j lo
  rw [L.atRow _ _ lo, observe L.wide _ _ _ _ lo, observe L.narrow _ _ _ _ lo,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, L.atRow _ _ lo]
  split <;> rfl

def shape (r a m : Nat) (o : List Nat) : Shape := ⟨r,a,1,m,o⟩

theorem whole (r m a : Nat) (o : List Nat) (q b x : Nat) (pos : 0 < m) :
    Row.put (shape r a m o) q ⟨true,b,x,0⟩ =
      Memory.inject (r*m) m q (Memory.index (shape r a m o) b) x := by
  simp only [Row.put, shape, Memory.edit, Nat.one_mul, Nat.zero_mul, Nat.zero_add,
    Nat.sub_self, Memory.joinParts, if_true, Nat.ne_of_gt pos, if_false]
  unfold Memory.insertRow Shape.width
  simp only [Nat.mul_one, Nat.one_mul]
  rfl

theorem step (L : Layout r m k p P) (a : Nat) (o : List Nat) (q : Nat)
    (e : Bool) (b : Nat) (x : BitVec m) :
    P (BitVec.ofNat (r*m) (Row.step (shape r a m o) q ⟨e,b,x.toNat,0⟩)) =
    BitVec.ofNat (r*k) (Row.step (shape r a k o) (P (BitVec.ofNat (r*m) q)).toNat
      ⟨e,b,(p x).toNat,0⟩) := by
  cases e
  · simp [Row.step]
  · simp only [Row.step, if_true, whole _ _ _ _ _ _ _ L.wide, whole _ _ _ _ _ _ _ L.narrow]
    exact commute L _ _ _

theorem carry (L : Layout r m k p P) (a : Nat) (o : List Nat) (q u : Nat)
    (e : Bool) (b : Nat) (x : BitVec m)
    (prior : P (BitVec.ofNat (r*m) q) = BitVec.ofNat (r*k) u) :
    P (BitVec.ofNat (r*m) (Row.step (shape r a m o) q ⟨e,b,x.toNat,0⟩)) =
    BitVec.ofNat (r*k) (Row.step (shape r a k o) u ⟨e,b,(p x).toNat,0⟩) := by
  rw [step L a o q e b x, prior]
  cases e
  · simp only [Row.step, Bool.false_eq_true, if_false, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [Row.step, if_true, whole _ _ _ _ _ _ _ L.narrow]
    apply rows L.narrow
    intro j lo
    rw [observe L.narrow _ _ _ _ lo, observe L.narrow u _ _ _ lo, BitVec.ofNat_toNat, BitVec.setWidth_eq]

-- Enumerate only the static shape, never a sampled address.
theorem cover {n : Nat} {f : Nat → Prop} (z : f 0) (s : ∀ j, j < n → f (j+1)) :
    ∀ j, j < n+1 → f j := by
  intro j h
  cases j
  · exact z
  · exact s _ (Nat.lt_of_succ_lt_succ h)

theorem glue {n b : Nat} {x : BitVec r} {y : BitVec m} {z : BitVec n}
    (hi : x.extractLsb' (b+n) m = y) (lo : x.extractLsb' b n = z) :
    x.extractLsb' b (m+n) = y ++ z := by
  rw [← hi, ← lo, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl]

theorem inner {n a b : Nat} (x : BitVec r) (h : a+n ≤ b) (i : Nat) :
    (x.extractLsb' i b).extractLsb' a n = x.extractLsb' (i+a) n := by
  ext j hj
  simp only [BitVec.getElem_extractLsb', Nat.add_assoc, dite_eq_ite]
  simp [show a+j < b by omega]

theorem one (L : Layout r m k p P) (a q : Nat) (z e : Bool) (b : BitVec a) (x : BitVec m)
    (wide : m+a+1 ≤ r*1*m) (narrow : k+a+1 ≤ r*1*k) :
    let old := (P (BitVec.ofNat (r*m) q)).toNat
    let cmd := bif z then BitVec.ofNat (r*1*m) 0 else
      (Logic.frame a m e b (Logic.identityWord m x)).setWidth (r*1*m)
    P (BitVec.ofNat (r*m) ((Memory.packet (shape r a m [0]) q z cmd.toNat).apply q)) =
      BitVec.ofNat (r*k) ((Memory.packet (shape r a k [0]) old z
        (Commands.one p a (r*1*k) cmd).toNat).apply old) := by
  intro old cmd
  have d₁ := Row.decode1 (shape r a m [0]) z q e b x 0
    (by simpa [shape, Shape.width] using wide) rfl
  have d₂ := Row.decode1 (shape r a k [0]) z old e b (p x) 0
    (by simpa [shape, Shape.width] using narrow) rfl
  have h := Commands.one_eq p (r*1*k) z e b x wide
  change Commands.one p a (r*1*k) cmd = _ at h
  rw [h]
  refine (congrArg (fun v => P (BitVec.ofNat (r*m) v)) d₁.symm).trans ?_
  refine Eq.trans ?_ (congrArg (BitVec.ofNat (r*k)) d₂)
  cases z
  · exact step L a [0] q e b.toNat x
  · exact L.clear

theorem three (L : Layout r m k p P) (a q : Nat) (z : Bool)
    (e₀ : Bool) (b₀ : BitVec a) (x₀ : BitVec m)
    (e₁ : Bool) (b₁ : BitVec a) (x₁ : BitVec m)
    (e₂ : Bool) (b₂ : BitVec a) (x₂ : BitVec m)
    (wide : (m+a+1)+(m+a+1)+(m+a+1) ≤ r*1*m)
    (narrow : (k+a+1)+(k+a+1)+(k+a+1) ≤ r*1*k) :
    let old := (P (BitVec.ofNat (r*m) q)).toNat
    let cmd := bif z then BitVec.ofNat (r*1*m) 0 else
      (Logic.frame a m e₂ b₂ (Logic.identityWord m x₂) ++
       Logic.frame a m e₁ b₁ (Logic.identityWord m x₁) ++
       Logic.frame a m e₀ b₀ (Logic.identityWord m x₀)).setWidth (r*1*m)
    P (BitVec.ofNat (r*m) ((Memory.packet (shape r a m [0,0,0]) q z cmd.toNat).apply q)) =
      BitVec.ofNat (r*k) ((Memory.packet (shape r a k [0,0,0]) old z
        (Commands.three p a (r*1*k) cmd).toNat).apply old) := by
  intro old cmd
  have d₁ := Row.decode3 (shape r a m [0,0,0]) z q e₀ b₀ x₀ 0 e₁ b₁ x₁ 0 e₂ b₂ x₂ 0
    (by simpa [shape, Shape.width] using wide) rfl
  have d₂ := Row.decode3 (shape r a k [0,0,0]) z old e₀ b₀ (p x₀) 0 e₁ b₁ (p x₁) 0 e₂ b₂ (p x₂) 0
    (by simpa [shape, Shape.width] using narrow) rfl
  have h := Commands.three_eq p (r*1*k) z e₀ b₀ x₀ e₁ b₁ x₁ e₂ b₂ x₂ wide
  change Commands.three p a (r*1*k) cmd = _ at h
  rw [h]
  refine (congrArg (fun v => P (BitVec.ofNat (r*m) v)) d₁.symm).trans ?_
  refine Eq.trans ?_ (congrArg (BitVec.ofNat (r*k)) d₂)
  cases z
  · simp only [Row.run, Bool.false_eq_true, if_false, Row.hold, List.foldl_cons, List.foldl_nil]
    exact carry L a [0,0,0] _ _ e₂ b₂.toNat x₂
      (carry L a [0,0,0] _ _ e₁ b₁.toNat x₁ (step L a [0,0,0] q e₀ b₀.toNat x₀))
  · exact L.clear

end CIRCTSSA.Private.Projected
