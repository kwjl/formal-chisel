import Std.Tactic.BVDecide
import Init.Data.Nat.Div.Lemmas
import Init.Data.Nat.Mod
meta import Lean.Elab.Tactic.Basic
meta import Lean.Meta.AppBuilder
meta import Lean.Meta.Closure
meta import Init.Data.String

/-! Prove a straight-line circuit miter in the kernel. The only interface
to the SAT solver is DIMACS in and LRAT hints out. The metaprogram builds
ordinary proof terms. No evaluator, solver result or checked flag occurs
as an axiom. Unsupported subterms remain universally quantified atoms. -/
namespace GateProof

theorem forceTrue (v : Bool) (h : (v = true) → False) : v = false := by cases v <;> simp_all
theorem forceFalse (v : Bool) (h : (v = false) → False) : v = true := by cases v <;> simp_all
theorem close {w : Nat} (x y : BitVec w) (h : ((x == y) = true → False) → False) : x = y := by
  apply Classical.byContradiction
  intro ne
  exact h (fun v => ne (beq_iff_eq.mp v))
theorem posT : true = false → False := by decide
theorem negF : false = true → False := by decide

theorem andL (x y : Bool) : (x && y) = true → x = false → False := by cases x <;> cases y <;> decide
theorem andR (x y : Bool) : (x && y) = true → y = false → False := by cases x <;> cases y <;> decide
theorem andB (x y : Bool) : (x && y) = false → x = true → y = true → False := by cases x <;> cases y <;> decide
theorem orL (x y : Bool) : (x || y) = false → x = true → False := by cases x <;> cases y <;> decide
theorem orR (x y : Bool) : (x || y) = false → y = true → False := by cases x <;> cases y <;> decide
theorem orB (x y : Bool) : (x || y) = true → x = false → y = false → False := by cases x <;> cases y <;> decide
theorem xorTT (x y : Bool) : (x ^^ y) = true → x = true → y = true → False := by cases x <;> cases y <;> decide
theorem xorFF (x y : Bool) : (x ^^ y) = true → x = false → y = false → False := by cases x <;> cases y <;> decide
theorem xorTF (x y : Bool) : (x ^^ y) = false → x = true → y = false → False := by cases x <;> cases y <;> decide
theorem xorFT (x y : Bool) : (x ^^ y) = false → x = false → y = true → False := by cases x <;> cases y <;> decide
theorem muxTT (x y z : Bool) : (bif x then y else z) = true → x = true → y = false → False := by cases x <;> decide +revert
theorem muxTF (x y z : Bool) : (bif x then y else z) = false → x = true → y = true → False := by cases x <;> decide +revert
theorem muxFT (x y z : Bool) : (bif x then y else z) = true → x = false → z = false → False := by cases x <;> decide +revert
theorem muxFF (x y z : Bool) : (bif x then y else z) = false → x = false → z = true → False := by cases x <;> decide +revert

open BitVec
theorem join (n m : Nat) (x u : BitVec n) (y v : BitVec m) :
    (x ++ y == u ++ v) = ((x == u) && (y == v)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true]
  constructor
  · intro e
    have a := congrArg (extractLsb' m n) e
    have b := congrArg (extractLsb' 0 m) e
    simp only [extractLsb'_append_eq_left] at a
    simp only [extractLsb'_append_eq_right] at b
    exact ⟨a,b⟩
  · rintro ⟨rfl,rfl⟩; rfl
theorem bit (x y : Bool) : (ofBool x == ofBool y) = ((x ^^ y) ^^ true) := by cases x <;> cases y <;> decide
theorem reflB (w : Nat) (x : BitVec w) : (x == x) = true := by simp

def same (w : Nat) (x y : BitVec w) : Nat → Bool
  | 0 => true
  | n + 1 => same w x y n && ((x.getLsbD n ^^ y.getLsbD n) ^^ true)
theorem same_spec (w : Nat) (x y : BitVec w) (n : Nat) :
    same w x y n = true ↔ ∀ j, j < n → x.getLsbD j = y.getLsbD j := by
  induction n with
  | zero => simp [same]
  | succ n ih =>
    have xorEq (a b : Bool) : ((a ^^ b) ^^ true) = true ↔ a = b := by cases a <;> cases b <;> decide
    rw [same, Bool.and_eq_true, ih, xorEq]
    exact ⟨fun ⟨p,q⟩ j h => by rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with l|rfl; exact p _ l; exact q,
      fun h => ⟨fun i k => h i (Nat.lt_succ_of_lt k), h _ (Nat.lt_succ_self _)⟩⟩
theorem sameWord (w : Nat) (x y : BitVec w) : (x == y) = same w x y w := by
  apply Bool.eq_iff_iff.mpr
  rw [same_spec, beq_iff_eq]
  exact ⟨by rintro rfl; simp, eq_of_getLsbD_eq⟩
theorem negate (w : Nat) (x y : BitVec w) : (x != y) = ((x == y) ^^ true) := by simp [bne]
theorem mux (w : Nat) (x : Bool) (y z : BitVec w) (i : Nat) :
    (bif x then y else z).getLsbD i = (bif x then y.getLsbD i else z.getLsbD i) := by cases x <;> rfl
theorem bb (x : Bool) : (ofBool x).getLsbD 0 = x := by simp

theorem right (P A : Prop) : (P ∧ A) → A := And.right
theorem push (P A B : Prop) (f : P → A) : (P ∧ B) → A := fun x => f x.1
theorem ap (P A B : Prop) (f : P → A → B) (x : P → A) : P → B := fun p => f p (x p)
theorem lift (P A : Prop) (a : A) : P → A := fun _ => a
theorem unc (P A B : Prop) (f : (P ∧ A) → B) : P → A → B := fun p a => f ⟨p,a⟩
theorem up (P : Prop) (v : Bool) (h : (P ∧ v = false) → False) : P → v = true :=
  fun p => forceFalse v fun a => h ⟨p,a⟩
theorem down (P : Prop) (v : Bool) (h : (P ∧ v = true) → False) : P → v = false :=
  fun p => forceTrue v fun a => h ⟨p,a⟩

theorem splitMux (w : Nat) (c : Bool) (x u y v : BitVec w) :
    ((bif c then x else y) == (bif c then u else v)) = (bif c then (x == u) else (y == v)) := by
  cases c <;> rfl

def matchesB (w : Nat) (x y : BitVec w) := x == y
theorem via (x y z : Bool) (a : x = y) (b : y = z) : x = z := a.trans b
theorem binary (f : Bool → Bool → Bool) (x y u v : Bool) (a : x = u) (b : y = v) :
    f x y = f u v := by rw [a,b]
theorem branch (x y z u v w : Bool) (a : x = u) (b : y = v) (c : z = w) :
    (bif x then y else z) = (bif u then v else w) := by rw [a,b,c]
theorem ref (x : Bool) : x = x := rfl
theorem sameXor (x : Bool) : (x ^^ x) = false := by cases x <;> rfl
theorem inv (x : Bool) : ((x ^^ true) ^^ true) = x := by cases x <;> rfl
theorem sameGate (x : Bool) : (x && x) = x := by cases x <;> rfl
theorem sameOr (x : Bool) : (x || x) = x := by cases x <;> rfl
theorem falseRight (x : Bool) : (x && false) = false := by cases x <;> rfl
theorem trueRight (x : Bool) : (x && true) = x := by cases x <;> rfl
theorem orFalse (x : Bool) : (x || false) = x := by cases x <;> rfl
theorem orTrue (x : Bool) : (x || true) = true := by cases x <;> rfl
theorem xorFalse (x : Bool) : (x ^^ false) = x := by cases x <;> rfl
theorem flipXor (x : Bool) : (true ^^ x) = (x ^^ true) := by cases x <;> rfl
theorem condSelf (c x : Bool) : (bif c then x else x) = x := by cases c <;> rfl
theorem condBit (c : Bool) : (bif c then true else false) = c := by cases c <;> rfl
theorem done (w : Nat) (x y : BitVec w) (v : Bool) (p : (x == y) = v)
    (h : (v = true → False) → False) : x = y :=
  close x y fun no => h fun r => no (p.trans r)
def ripple (w : Nat) (x y : BitVec w) (neg : Bool) (i : Nat) :=
  carry i x (bif neg then ~~~y else y) neg

theorem carry0 (w : Nat) (x y : BitVec w) (neg : Bool) : ripple w x y neg 0 = neg := by
  simp [ripple]

theorem rippleStep (w : Nat) (x y : BitVec w) (neg : Bool) (i : Nat) :
    ripple w x y neg (i+1) = (if i < w then
      Bool.atLeastTwo (x.getLsbD i) (y.getLsbD i ^^ neg) (ripple w x y neg i)
      else ripple w x y neg (i+1)) := by
  split
  · rename_i h
    cases neg <;> simp [ripple,carry_succ,h]
  · rfl

theorem sumBit (w : Nat) (x y : BitVec w) (neg : Bool) (i : Nat) :
    (bif neg then x - y else x + y).getLsbD i =
      (if i < w then (x.getLsbD i ^^ ((y.getLsbD i ^^ neg) ^^ ripple w x y neg i)) else false) := by
  split
  · rename_i h
    cases neg
    · simp [ripple, getLsbD_add h]
    · have eq : x - y = x + ~~~y + setWidth w (ofBool true) := by
        rw [sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
        have h1 : setWidth w (ofBool true) = 1#w := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
        rw [h1]
      simp only [Bool.cond_true, eq, getLsbD_add_add_bool h]
      simp [ripple,h]
  · exact getLsbD_of_ge _ _ (by omega)

theorem cmpL (w : Nat) (x y : BitVec w) : x.ult y = (ripple w x y true w ^^ true) := by
  simp [ripple,ult_eq_not_carry]

theorem cmpLE (w : Nat) (x y : BitVec w) : x.ule y = ripple w y x true w := by
  simp [ripple,ule_eq_carry]


theorem both (x y : Bool) (a : (x = true → False) → False) (b : (y = true → False) → False) :
    ((x && y) = true → False) → False :=
  fun no => a fun p => b fun q => no (by rw [p,q]; rfl)

-- A barrel stage observes exactly the low k bits of the shift distance.
-- Explicit indices allow normalize to share stages across output bits.
def shiftStage (w m : Nat) (x : BitVec w) (s : BitVec m)
    (left arith : Bool) (k i : Nat) : Bool :=
  let d := s.toNat % 2^k
  (bif left then x <<< d else bif arith then x.sshiftRight d else x >>> d).getLsbD i

theorem shiftStart (w m : Nat) (x : BitVec w) (s : BitVec m) (left arith : Bool) (i : Nat) :
    (bif left then x <<< s else bif arith then x.sshiftRight' s else x >>> s).getLsbD i =
      shiftStage w m x s left arith m i := by
  unfold shiftStage
  rw [toNat_mod_cancel]
  rfl

theorem shiftZero (w m : Nat) (x : BitVec w) (s : BitVec m) (left arith : Bool) (i : Nat) :
    shiftStage w m x s left arith 0 i = x.getLsbD i := by
  simp [shiftStage, Nat.mod_one, Bool.cond_self]

theorem shiftTrim (w p m : Nat) (x : BitVec w) (s : BitVec m) (left arith : Bool) (i : Nat) :
    shiftStage w (p+m) x (0#p ++ s) left arith (p+m) i =
      shiftStage w m x s left arith m i := by
  unfold shiftStage
  rw [toNat_mod_cancel, toNat_mod_cancel]
  simp [toNat_append]

theorem shiftResize (w m n : Nat) (x : BitVec w) (s : BitVec m) (left arith : Bool) (i : Nat) :
    shiftStage w n x (s.setWidth n) left arith n i =
      shiftStage w m x s left arith (min m n) i := by
  unfold shiftStage
  rw [toNat_mod_cancel]
  by_cases h : m ≤ n
  · rw [toNat_setWidth_of_le h, Nat.min_eq_left h, toNat_mod_cancel]
  · rw [toNat_setWidth, Nat.min_eq_right (by omega)]

theorem shiftStep (w m : Nat) (x : BitVec w) (s : BitVec m)
    (left arith : Bool) (k i : Nat) :
    shiftStage w m x s left arith (k+1) i =
      (bif s.getLsbD k then
        (if i < w then
          bif left then
            (if i < 2^k then false else shiftStage w m x s left arith k (i-2^k))
          else if 2^k + i < w then shiftStage w m x s left arith k (2^k+i)
          else (bif arith then x.getLsbD (w-1) else false)
        else false)
      else shiftStage w m x s left arith k i) := by
  have dist : s.toNat % 2^(k+1) =
      s.toNat % 2^k + (bif s.getLsbD k then 2^k else 0) := by
    rw [Nat.mod_pow_succ, ← testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (s.toNat / 2^k) with h | h <;> simp [h]
  unfold shiftStage
  rw [dist]
  cases hs : s.getLsbD k
  · simp
  simp only [Bool.cond_true]
  cases left
  · simp only [Bool.cond_false]
    cases arith
    · simp only [Bool.cond_false, getLsbD_ushiftRight, Nat.add_assoc]
      split
      · split
        · rfl
        · exact getLsbD_of_ge _ _ (by omega)
      · exact getLsbD_of_ge _ _ (by omega)
    · simp only [Bool.cond_true]
      rw [sshiftRight_add, getLsbD_sshiftRight, msb_sshiftRight, msb_eq_getLsbD_last]
      by_cases hi : i < w
      · simp only [if_pos hi, Nat.not_le_of_lt hi, decide_false, Bool.not_false, Bool.true_and]
      · simp only [if_neg hi, Nat.le_of_not_gt hi, decide_true, Bool.not_true, Bool.false_and]
  · simp only [Bool.cond_true, shiftLeft_add, getLsbD_shiftLeft]
    split <;> rename_i hi
    · by_cases h : i < 2^k <;> simp [hi, h]
    · simp [hi]

-- Specialize the branch at a barrel stage using arithmetic facts about
-- indices alone. Definitional equality on an unspecialized conditional
-- may unfold an entire signed floating-point datapath in the kernel.
theorem shiftRightIn (w m : Nat) (x : BitVec w) (s : BitVec m) (ar : Bool)
    (k i u : Nat) (eq : 2^k + i = u) (ok : decide (u < w) = true) :
    shiftStage w m x s false ar (k+1) i =
      (bif s.getLsbD k then shiftStage w m x s false ar k u else shiftStage w m x s false ar k i) := by
  have hu := of_decide_eq_true ok
  have hi : i < w := Nat.lt_of_le_of_lt (Nat.le_add_left i (2^k)) (eq.symm ▸ hu)
  rw [shiftStep, if_pos hi, Bool.cond_false, eq, if_pos hu]

theorem shiftRightOut (w m : Nat) (x : BitVec w) (s : BitVec m) (ar : Bool)
    (k i : Nat) (hi : decide (i < w) = true) (bad : decide (2^k + i < w) = false) :
    shiftStage w m x s false ar (k+1) i =
      (bif s.getLsbD k then (bif ar then x.getLsbD (w-1) else false)
       else shiftStage w m x s false ar k i) := by
  rw [shiftStep, if_pos (of_decide_eq_true hi), Bool.cond_false, if_neg (of_decide_eq_false bad)]

theorem shiftLeftIn (w m : Nat) (x : BitVec w) (s : BitVec m)
    (k i u : Nat) (eq : u + 2^k = i) (ok : decide (i < w) = true) :
    shiftStage w m x s true false (k+1) i =
      (bif s.getLsbD k then shiftStage w m x s true false k u else shiftStage w m x s true false k i) := by
  rw [shiftStep, if_pos (of_decide_eq_true ok), Bool.cond_true, if_neg (show ¬i < 2^k by omega),
      show i-2^k=u by omega]

theorem shiftLeftOut (w m : Nat) (x : BitVec w) (s : BitVec m)
    (k i : Nat) (hi : decide (i < w) = true) (bad : decide (i < 2^k) = true) :
    shiftStage w m x s true false (k+1) i =
      (bif s.getLsbD k then false else shiftStage w m x s true false k i) := by
  rw [shiftStep, if_pos (of_decide_eq_true hi), Bool.cond_true, if_pos (of_decide_eq_true bad)]

-- Padded shifts are common in the imported RTL. A single shared zero
-- test on the high bits replaces one saturating mux per bit per stage.
theorem shiftHigh (w m : Nat) (x : BitVec w) (s : BitVec m)
    (left arith : Bool) (k i : Nat) :
    shiftStage w m x s left arith m i =
      (if i < w ∧ k ≤ m ∧ w ≤ 2^k then
         bif s.extractLsb' k (m-k) == 0#(m-k) then shiftStage w m x s left arith k i
         else bif left then false else bif arith then x.getLsbD (w-1) else false
       else shiftStage w m x s left arith m i) := by
  split
  · rename_i h
    obtain ⟨hi, hk, hw⟩ := h
    have test : (s.extractLsb' k (m-k) == 0#(m-k)) = true ↔ s.toNat < 2^k := by
      rw [beq_iff_eq, ← setWidth_ushiftRight_eq_extractLsb, toNat_eq, toNat_setWidth,
        Nat.mod_eq_of_lt (toNat_ushiftRight_lt s k hk), toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, toNat_ofNat, Nat.zero_mod, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)]
    unfold shiftStage
    rw [toNat_mod_cancel]
    by_cases lt : s.toNat < 2^k
    · rw [test.mpr lt, Nat.mod_eq_of_lt lt]; rfl
    have fail := Bool.eq_false_iff.mpr (mt test.mp lt)
    have big : w ≤ s.toNat := by omega
    rw [fail, Bool.cond_false]
    cases left
    · cases arith
      · simp [ushiftRight_eq_zero big]
      · simp only [Bool.cond_true, Bool.cond_false, getLsbD_sshiftRight, Nat.not_le_of_lt hi,
          decide_false, Bool.not_false, Bool.true_and, if_neg (show ¬s.toNat + i < w by omega),
          msb_eq_getLsbD_last]
    · simp [shiftLeft_eq_zero big]
  · rfl

-- CIRCT indexes packed lookup tables by a small constant stride.
def times (w : Nat) (x : BitVec w) : Nat → BitVec w
  | 0 => 0#w
  | k+1 => times w x k + x

theorem stride (w : Nat) (x : BitVec w) (k i : Nat) :
    (x * BitVec.ofNat w k).getLsbD i = (times w x k).getLsbD i := by
  suffices x * BitVec.ofNat w k = times w x k by rw [this]
  induction k with
  | zero => simp [times]
  | succ k ih => rw [times, ← ih, BitVec.ofNat_add, BitVec.mul_add, BitVec.mul_one]

theorem signedLt (w : Nat) (x y : BitVec w) :
    x.slt y = ((x.getLsbD (w-1) ^^ y.getLsbD (w-1)) ^^ x.ult y) := by
  rw [BitVec.slt_eq_ult, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]

-- A packed table indexed at a fixed stride only needs a mux for each
-- address bit. Require that the product fits the widened shift distance.
def indexed (w m : Nat) (x : BitVec w) (s : BitVec m) (k d i : Nat) : Bool :=
  x.getLsbD ((s.toNat % 2^d) * k + i)

theorem indexStart (w m n : Nat) (x : BitVec w) (s : BitVec m) (k i : Nat)
    (wide : m ≤ n) (fits : (2^m-1)*k < 2^n) :
    (x >>> (s.setWidth n * BitVec.ofNat n k)).getLsbD i = indexed w m x s k m i := by
  change (x >>> (s.setWidth n * BitVec.ofNat n k).toNat).getLsbD i = _
  unfold indexed
  rw [getLsbD_ushiftRight, toNat_mul, toNat_setWidth_of_le wide, toNat_ofNat,
      Nat.mul_mod_mod, toNat_mod_cancel, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k (Nat.le_sub_one_of_lt s.isLt)) fits

theorem indexZero (w m : Nat) (x : BitVec w) (s : BitVec m) (k i : Nat) :
    indexed w m x s k 0 i = x.getLsbD i := by simp [indexed,Nat.mod_one]

theorem indexStep (w m : Nat) (x : BitVec w) (s : BitVec m) (k d i : Nat) :
    indexed w m x s k (d+1) i =
      (bif s.getLsbD d then indexed w m x s k d (2^d*k+i) else indexed w m x s k d i) := by
  have dist : s.toNat % 2^(d+1) =
      s.toNat % 2^d + (bif s.getLsbD d then 2^d else 0) := by
    rw [Nat.mod_pow_succ, ← testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (s.toNat / 2^d) with h | h <;> simp [h]
  unfold indexed
  rw [dist]
  cases s.getLsbD d <;> simp [Nat.add_mul, Nat.add_assoc]

-- Expose a bit with its final index. Keeping conditions about constant
-- widths separate prevents kernel reduction of a data-dependent shift.
theorem sliceBit (w start len : Nat) (x : BitVec w) (i u : Nat)
    (hi : decide (i < len) = true) (hu : start + i = u) :
    (x.extractLsb' start len).getLsbD i = x.getLsbD u := by
  rw [getLsbD_extractLsb', hi, Bool.true_and, hu]

theorem resizeBit (w len : Nat) (x : BitVec w) (i : Nat) (hi : decide (i < len) = true) :
    (x.setWidth len).getLsbD i = x.getLsbD i := by
  rw [getLsbD_setWidth, hi, Bool.true_and]

theorem appendLo (w m i : Nat) (x : BitVec w) (y : BitVec m) (hi : decide (i < m) = true) :
    (x ++ y).getLsbD i = y.getLsbD i := by
  rw [getLsbD_append, if_pos (of_decide_eq_true hi)]

theorem appendHi (w m i : Nat) (x : BitVec w) (y : BitVec m) (u : Nat) (hu : u + m = i) :
    (x ++ y).getLsbD i = x.getLsbD u := by
  rw [getLsbD_append, if_neg (show ¬i < m by omega), show i-m=u by omega]

theorem sumAdd (w : Nat) (x y : BitVec w) (i : Nat) (hi : decide (i < w) = true) :
    (x + y).getLsbD i = (x.getLsbD i ^^ ((y.getLsbD i ^^ false) ^^ ripple w x y false i)) := by
  exact (sumBit w x y false i).trans (if_pos (of_decide_eq_true hi))

theorem sumSub (w : Nat) (x y : BitVec w) (i : Nat) (hi : decide (i < w) = true) :
    (x - y).getLsbD i = (x.getLsbD i ^^ ((y.getLsbD i ^^ true) ^^ ripple w x y true i)) := by
  exact (sumBit w x y true i).trans (if_pos (of_decide_eq_true hi))

theorem takeTrue (x y : Bool) : (bif true then x else y) = x := rfl
theorem takeFalse (x y : Bool) : (bif false then x else y) = y := rfl

meta section
open Lean Meta Elab Tactic

structure Clause where
  lits : Array Int
  pf : Expr
  deriving Inhabited

structure Graph where
  idx : Std.HashMap Expr Nat := {}
  vars : Array Expr := #[mkConst ``Bool.false]
  clauses : Array Clause := #[]

abbrev M := StateT Graph MetaM

def emit (ls : Array Int) (proof : Expr) : M Unit :=
  modify fun g => {g with clauses := g.clauses.push ⟨ls,proof⟩}

def assumeType (v : Expr) (lit : Int) :=
  mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) v (mkConst (if lit < 0 then ``Bool.true else ``Bool.false))

-- Each clause is a curried refutation of the assignment that falsifies it.
-- Work under one proposition P packing the assumptions. Applying facts
-- pointwise prevents a previously derived proof from being copied under
-- thousands of different binder depths during abstraction in the kernel.
def derive (vars : Array Expr) (clauses : Std.HashMap Nat Clause)
    (ls : Array Int) (hints : Array Nat) : MetaM Expr := do
  let mut facts : Std.HashMap Int Expr := {}
  let ty (l : Int) := assumeType vars[l.natAbs]! l
  let mut ps := #[mkConst ``True]
  let and (a b : Expr) := mkApp2 (mkConst ``And) a b
  for l in ls do ps := ps.push (and ps.back! (ty l))
  let p := ps.back!
  for i in [:ls.size] do
    let u := ty ls[i]!
    let mut pf := mkApp2 (mkConst ``right) ps[i]! u
    for j in [i+1:ls.size] do
      pf := mkApp4 (mkConst ``push) ps[j]! u (ty ls[j]!) pf
    facts := facts.insert (-ls[i]!) pf
  let arrow (a b : Expr) := mkForall `h .default a b
  for h in hints do
    let some c := clauses[h]? | throwError "missing clause {h}"
    let mut needed : Int := 0
    let mut skip := false
    for l in c.lits do
      if facts.contains l then
        skip := true
        break
      if !facts.contains (-l) then
        if needed != 0 && needed != l then throwError "non-unit LRAT step"
        needed := l
    if skip then continue
    let tp := if needed == 0 then p else and p (ty needed)
    let mut tails := #[mkConst ``False]
    for l in c.lits.reverse do tails := tails.push (arrow (ty l) tails.back!)
    let mut pf := mkApp3 (mkConst ``lift) tp tails.back! c.pf
    for l in c.lits do
      tails := tails.pop
      let arg := if l == needed then mkApp2 (mkConst ``right) p (ty l)
        else if needed == 0 then facts[-l]!
        else mkApp4 (mkConst ``push) p (ty l) (ty needed) facts[-l]!
      pf := mkApp5 (mkConst ``ap) tp (ty l) tails.back! pf arg
    if needed == 0 then
      let mut res := mkConst ``False
      for l in ls.reverse do
        ps := ps.pop
        pf := mkApp4 (mkConst ``unc) ps.back! (ty l) res pf
        res := arrow (ty l) res
      return mkApp pf (mkConst ``True.intro)
    let x := vars[needed.natAbs]!
    let proof := mkApp3 (mkConst (if needed > 0 then ``up else ``down)) p x pf
    facts := facts.insert needed proof
  throwError "no conflict"

-- Trace the empty clause backwards before building any proof objects.
-- Forgetting deletion hints is safe since all referenced proofs are retained.
abbrev RUPStep := Nat × Array Int × Array Nat

-- All replay strategies consume the same unit-propagation fragment.
-- Keep input clauses in order of first use from the final conflict.
def traceSupport (g : Graph) (lrat : String) : MetaM (Array Nat × Array RUPStep) := do
  let mut proof : Array RUPStep := #[]
  for line in lrat.splitOn "\n" do
    if line.isEmpty then continue
    let s :: tail := line.splitOn " " | throwError "invalid LRAT row"
    if tail.head? == some "d" then continue
    let some id := s.toNat? | throwError "invalid LRAT index"
    let lits := tail.takeWhile (· != "0")
    let some ls := lits.mapM String.toInt? | throwError "invalid literal"
    let "0" :: rest := tail.drop lits.length | throwError "unterminated LRAT clause"
    let hints := rest.takeWhile (· != "0")
    let some hs := hints.mapM String.toNat? | throwError "unsupported LRAT hint"
    unless rest[hints.length]? == some "0" do throwError "unterminated LRAT hints"
    if id <= g.clauses.size || hs.any (fun n => n == 0 || n >= id) ||
        ls.any (fun l => l == 0 || l.natAbs >= g.vars.size) then
      throwError "LRAT reference out of bounds"
    proof := proof.push (id,ls.toArray,hs.toArray)
    if ls.isEmpty then break
  if proof.isEmpty || !proof.back!.2.1.isEmpty then throwError "missing final refutation"
  let mut active := ({} : Std.HashSet Nat).insert proof.back!.1
  let mut inputs := #[]
  for (id,_,hs) in proof.reverse do
    if !active.contains id then continue
    for i in hs do
      if active.contains i then continue
      active := active.insert i
      if i <= g.clauses.size then inputs := inputs.push i
  return (inputs,proof.filter fun (id,_,_) => active.contains id)

def replay (g : Graph) (lrat : String) : MetaM Expr := do
  let (inputs,proof) ← traceSupport g lrat
  let mut clauses : Std.HashMap Nat Clause := {}
  for i in inputs do clauses := clauses.insert i g.clauses[i-1]!
  for (id,ls,hints) in proof do
    let pf ← derive g.vars clauses ls hints
    if ls.isEmpty then return pf
    clauses := clauses.insert id ⟨ls, pf⟩
  throwError "missing final clause"

def solve? (g : Graph) (opts : Array String := #[]) : MetaM (Option String) := do
  let solver := (← IO.appPath).parent.get! / "cadical"
  let cert ← IO.FS.withTempFile fun input path => IO.FS.withTempFile fun _ proof => do
    let mut text := s!"p cnf {g.vars.size - 1} {g.clauses.size}\n"
    for c in g.clauses do
      for l in c.lits do text := text ++ toString l ++ " "
      text := text ++ "0\n"
    input.putStr text
    input.flush
    let result ← IO.Process.output {cmd := solver.toString, args := opts ++ #["-q","--lrat","--no-binary",path.toString,proof.toString]}
    if result.exitCode == 10 then return none
    if result.exitCode != 20 then throwError "CaDiCaL failed with exit code {result.exitCode}"
    return some (← IO.FS.readFile proof)
  return cert

def bool (v : Bool) := mkConst (if v then ``Bool.true else ``Bool.false)
def gateAnd (x y : Expr) := mkApp2 (mkConst ``Bool.and) x y
def gateXor (x y : Expr) := mkApp2 (mkConst ``Bool.xor) x y
def gateOr (x y : Expr) := mkApp2 (mkConst ``Bool.or) x y
def cmp (w : Nat) (x y : Expr) := mkApp3 (mkConst ``matchesB) (mkRawNatLit w) x y
def getBit (w : Nat) (x : Expr) (i : Nat) := mkApp3 (mkConst ``BitVec.getLsbD) (mkRawNatLit w) x (mkRawNatLit i)
def muxB (x y z : Expr) := mkApp4 (mkConst ``cond [1]) (mkConst ``Bool) x y z
def n (e : Expr) : MetaM Nat := do
  if let some i := e.rawNatLit? then return i
  if e.isAppOf ``OfNat.ofNat then return e.getAppArgs[1]!.rawNatLit?.get!
  let some i := (← whnf e).rawNatLit? | throwError "not constant {e}"
  return i

def register (e : Expr) : M Int := do
  let k := (← get).vars.size
  modify fun g => {g with vars := g.vars.push e, idx := g.idx.insert e k}
  return k

partial def visit (e : Expr) : M Int := do
  let e := e.consumeMData
  if let some i := (← get).idx[e]? then return i
  let z ← register e
  let k := e.getAppFn.constName?.getD `unknown
  let a := e.getAppArgs
  if k == ``Bool.true then emit #[z] (mkConst ``posT)
  else if k == ``Bool.false then emit #[-z] (mkConst ``negF)
  else if k == ``Bool.and || k == ``Bool.or || k == ``Bool.xor then
    let x ← visit a[0]!
    let y ← visit a[1]!
    let pf (t : Name) := mkAppN (mkConst t) a
    if k == ``Bool.and then
      emit #[-z,x] (pf ``andL)
      emit #[-z,y] (pf ``andR)
      emit #[z,-x,-y] (pf ``andB)
    else if k == ``Bool.or then
      emit #[z,-x] (pf ``orL)
      emit #[z,-y] (pf ``orR)
      emit #[-z,x,y] (pf ``orB)
    else
      emit #[-z,-x,-y] (pf ``xorTT)
      emit #[-z,x,y] (pf ``xorFF)
      emit #[z,-x,y] (pf ``xorTF)
      emit #[z,x,-y] (pf ``xorFT)
  else if k == ``cond then
    let x ← visit a[1]!
    let y ← visit a[2]!
    let u ← visit a[3]!
    let pf (t : Name) := mkApp3 (mkConst t) a[1]! a[2]! a[3]!
    emit #[-z,-x,y] (pf ``muxTT)
    emit #[z,-x,-y] (pf ``muxTF)
    emit #[-z,x,u] (pf ``muxFT)
    emit #[z,x,-u] (pf ``muxFF)
  return z

def yes (x : Expr) := mkApp (mkConst ``ref) x
def combine (x y z p q : Expr) := mkApp5 (mkConst ``via) x y z p q
def simple (k : Name) (x y : Expr) : Option (Expr × Expr) := Id.run do
  let t := bool true; let f := bool false
  if k == ``Bool.and then
    if x == f then return some (f, yes f)
    if x == t then return some (y, mkApp (mkConst ``Bool.true_and) y)
    if y == f then return some (f, mkApp (mkConst ``falseRight) x)
    if y == t then return some (x, mkApp (mkConst ``trueRight) x)
    if x == y then return some (x, mkApp (mkConst ``sameGate) x)
  if k == ``Bool.or then
    if x == t then return some (t, yes t)
    if x == f then return some (y, mkApp (mkConst ``Bool.false_or) y)
    if y == f then return some (x, mkApp (mkConst ``orFalse) x)
    if y == t then return some (t, mkApp (mkConst ``orTrue) x)
    if x == y then return some (x, mkApp (mkConst ``sameOr) x)
  if k == ``Bool.xor then
    if x == y then return some (f, mkApp (mkConst ``sameXor) x)
    if y == f then return some (x, mkApp (mkConst ``xorFalse) x)
    if x == f then return some (y, mkApp (mkConst ``Bool.false_xor) y)
    if y == t && x.isAppOf k && x.appArg! == t then
      let v := x.appFn!.appArg!
      return some (v, mkApp (mkConst ``inv) v)
    if x == t then return some (gateXor y t, mkApp (mkConst ``flipXor) y)
  return none


def rip (w x y m : Expr) (i : Nat) := mkApp5 (mkConst ``ripple) w x y m (mkRawNatLit i)

-- One equation at a time. All index computations made by the tactic must
-- agree by definitional equality with the theorem applied in the proof.
def reduceGate (shifts indexedReads : Bool) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let k := e.getAppFn.constName?.getD `unknown
  let a := e.getAppArgs
  let link (x p : Expr) := some (x,p)
  if k == ``matchesB || ((k == ``BEq.beq || k == ``bne) && a[0]!.isAppOf ``BitVec) then
    let w ← n (if k == ``matchesB then a[0]! else a[0]!.appArg!)
    let x := a[a.size-2]!
    let y := a.back!
    let pf (t : Name) := mkApp3 (mkConst t) (mkRawNatLit w) x y
    if k == ``bne then return link (gateXor (cmp w x y) (bool true)) (pf ``negate)
    else if x == y then return link (bool true) (mkApp2 (mkConst ``reflB) (mkRawNatLit w) x)
    else if x.isAppOf ``cond && y.isAppOf ``cond && x.getAppArgs[1]! == y.getAppArgs[1]! then
      let c := x.getAppArgs[1]!
      let l := x.getAppArgs[2]!; let r := y.getAppArgs[2]!
      return link (muxB c (cmp w l r) (cmp w x.appArg! y.appArg!))
        (mkApp6 (mkConst ``splitMux) (mkRawNatLit w) c l r x.appArg! y.appArg!)
    else if x.isAppOf ``HAppend.hAppend && y.isAppOf ``HAppend.hAppend &&
            x.getAppArgs[1]! == y.getAppArgs[1]! then
      let m ← n x.getAppArgs[1]!.appArg!
      let left := x.getAppArgs[4]!; let right := y.getAppArgs[4]!
      let tail := cmp m x.appArg! y.appArg!
      return link (gateAnd (cmp (w-m) left right) tail)
        (mkApp6 (mkConst ``join) (mkRawNatLit (w-m)) (mkRawNatLit m) left right x.appArg! y.appArg!)
    else if x.isAppOf ``BitVec.ofBool && y.isAppOf ``BitVec.ofBool then
      return link (gateXor (gateXor x.appArg! y.appArg!) (bool true)) (mkApp2 (mkConst ``bit) x.appArg! y.appArg!)
    else
      let mut val := bool true
      for i in [:w] do
        val := gateAnd val (gateXor (gateXor (getBit w x i) (getBit w y i)) (bool true))
      return link val (pf ``sameWord)
  else if k == ``indexed then
    let w ← n a[0]!
    let m ← n a[1]!
    let k ← n a[4]!
    let d ← n a[5]!
    let i ← n a[6]!
    let num := mkRawNatLit
    let args := a.extract 0 5
    if d == 0 then
      return link (getBit w a[2]! i) (mkAppN (mkConst ``indexZero) (args.push (num i)))
    let j := d-1
    let stage (h : Nat) := mkAppN (mkConst ``indexed) (args ++ #[num j, num h])
    return link (muxB (getBit m a[3]! j) (stage (2^j*k+i)) (stage i))
      (mkAppN (mkConst ``indexStep) (args ++ #[num j, num i]))
  else if k == ``shiftStage then
    let w ← n a[0]!
    let m ← n a[1]!
    let x := a[2]!
    let s := a[3]!
    let l := a[4]!
    let ar := a[5]!
    let depth ← n a[6]!
    let i ← n a[7]!
    let num := mkRawNatLit
    let stage (m : Nat) (s : Expr) (d j : Nat) :=
      mkAppN (mkConst ``shiftStage) #[num w, num m, x, s, l, ar, num d, num j]
    let step (th : Name) (j : Nat) :=
      mkAppN (mkConst th) #[num w, num m, x, s, l, ar, num j, num i]
    if depth == 0 then
      return link (getBit w x i) (mkApp7 (mkConst ``shiftZero) (num w) (num m) x s l ar (num i))
    if depth == m && s.isAppOf ``HAppend.hAppend then
      let b := s.getAppArgs
      let hi := b[4]!
      if hi.isAppOf ``BitVec.ofNat then
        if (← n hi.appArg!) == 0 then
          let low ← n b[1]!.appArg!
          return link (stage low b[5]! low i)
            (mkAppN (mkConst ``shiftTrim) #[num w, num (m-low), num low, x, b[5]!, l, ar, num i])
    if depth == m && s.isAppOf ``BitVec.setWidth then
      let old ← n s.getAppArgs[0]!
      return link (stage old s.appArg! (min old m) i)
        (mkAppN (mkConst ``shiftResize) #[num w, num old, num m, x, s.appArg!, l, ar, num i])
    let fill := if ar == bool true then getBit w x (w-1) else bool false
    let low := (w-1).log2 + 1
    if depth == m && m > low + 1 then
      let high := mkApp4 (mkConst ``BitVec.extractLsb') (num m) (num low) (num (m-low)) s
      let zero := mkApp2 (mkConst ``BitVec.ofNat) (num (m-low)) (num 0)
      return link (muxB (cmp (m-low) high zero) (stage m s low i) fill) (step ``shiftHigh low)
    let j := depth-1
    let d := 2^j
    let moved := if l == bool true then
        if i < d then bool false else stage m s j (i-d)
      else if d + i < w then stage m s j (d+i)
      else fill
    let common := #[num w, num m, x, s]
    let eqNat (v : Nat) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (num v)
    let ok := yes (bool true)
    let proof := if l == bool true then
        if i < d then mkAppN (mkConst ``shiftLeftOut) (common ++ #[num j,num i,ok,ok])
        else mkAppN (mkConst ``shiftLeftIn) (common ++ #[num j,num i,num (i-d),eqNat i,ok])
      else if d + i < w then
        mkAppN (mkConst ``shiftRightIn) (common ++ #[ar,num j,num i,num (d+i),eqNat (d+i),ok])
      else mkAppN (mkConst ``shiftRightOut) (common ++ #[ar,num j,num i,ok,yes (bool false)])
    return link (muxB (getBit m s j) moved (stage m s j i)) proof
  else if k == ``ripple then
    let w ← n a[0]!; let i ← n a[4]!
    let x := a[1]!; let y := a[2]!; let b := a[3]!
    if i == 0 then return link b (mkApp4 (mkConst ``carry0) a[0]! x y b)
    let j := i-1
    let u := getBit w x j; let v := gateXor (getBit w y j) b
    let c := rip a[0]! x y b j
    return link (gateOr (gateOr (gateAnd u v) (gateAnd u c)) (gateAnd v c))
      (mkApp5 (mkConst ``rippleStep) a[0]! x y b (mkRawNatLit j))
  else if k == ``BitVec.slt then
    let w ← n a[0]!
    let sign := gateXor (getBit w a[1]! (w-1)) (getBit w a[2]! (w-1))
    return link (gateXor sign (mkAppN (mkConst ``BitVec.ult) a)) (mkAppN (mkConst ``signedLt) a)
  else if k == ``BitVec.ult || k == ``BitVec.ule then
    let w ← n a[0]!
    if k == ``BitVec.ult then
      return link (gateXor (rip a[0]! a[1]! a[2]! (bool true) w) (bool true)) (mkAppN (mkConst ``cmpL) a)
    return link (rip a[0]! a[2]! a[1]! (bool true) w) (mkAppN (mkConst ``cmpLE) a)
  else if k == ``BitVec.getLsbD then
    let w ← n a[0]!
    let x := a[1]!
    let i ← n a[2]!
    let orig := getBit w x i
    let op := x.getAppFn.constName?.getD `unknown
    let b := x.getAppArgs
    let num := mkRawNatLit
    let eqNat (v : Nat) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (num v)
    let ok := yes (bool true)
    if e != orig then return link orig (yes orig)
    else if i >= w then return link (bool false) (mkApp4 (mkConst ``BitVec.getLsbD_of_ge) (num w) x (num i) (← mkDecideProof (← mkAppM ``LE.le #[num w,num i])))
    else if op == ``BitVec.ofBool then return link x.appArg! (mkApp (mkConst ``bb) x.appArg!)
    else if op == ``BitVec.ofNat then
      let t := bool ((← n x.appArg!).testBit i)
      return link t (yes t)
    else if op == ``cond then
      return link (muxB b[1]! (getBit w b[2]! i) (getBit w b[3]! i))
        (mkApp5 (mkConst ``mux) (num w) b[1]! b[2]! b[3]! (num i))
    else if shifts && (op == ``BitVec.sshiftRight' ||
        ((op == ``HShiftLeft.hShiftLeft || op == ``HShiftRight.hShiftRight) && b[1]!.isAppOf ``BitVec)) then
      let signed := op == ``BitVec.sshiftRight'
      let m ← n (if signed then b[1]! else b[1]!.appArg!)
      let data := b[b.size-2]!
      let dist := b.back!
      if indexedReads && op == ``HShiftRight.hShiftRight && dist.isAppOf ``HMul.hMul &&
          dist.appArg!.isAppOf ``OfNat.ofNat && dist.appFn!.appArg!.isAppOf ``BitVec.setWidth then
        let k ← n dist.appArg!
        let addr := dist.appFn!.appArg!
        let r ← n addr.getAppArgs[0]!
        if k > 1 && r ≤ m && r ≤ 12 && (2^r-1)*k < 2^m then
          let args := #[num w, num r, data, addr.appArg!, num k, num r, num i]
          let le ← mkDecideProof (← mkAppM ``LE.le #[num r, num m])
          let fits ← mkDecideProof (← mkAppM ``LT.lt #[num ((2^r-1)*k), num (2^m)])
          return link (mkAppN (mkConst ``indexed) args)
            (mkAppN (mkConst ``indexStart) #[num w,num r,num m,data,addr.appArg!,num k,num i,le,fits])
      let l := bool (op == ``HShiftLeft.hShiftLeft)
      let ar := bool signed
      return link (mkAppN (mkConst ``shiftStage) #[num w, num m, data, dist, l, ar, num m, num i])
        (mkApp7 (mkConst ``shiftStart) (num w) (num m) data dist l ar (num i))
    else if op == ``HAppend.hAppend then
      let m ← n b[1]!.appArg!
      let v := if i < m then getBit m b[5]! i else getBit (w-m) b[4]! (i-m)
      let common := #[num (w-m),num m,num i,b[4]!,b[5]!]
      let pf := if i < m then mkAppN (mkConst ``appendLo) (common.push ok)
        else mkAppN (mkConst ``appendHi) (common ++ #[num (i-m), eqNat i])
      return link v pf
    else if op == ``BitVec.extractLsb' then
      let u := (← n b[1]!) + i
      return link (getBit (← n b[0]!) b[3]! u)
        (mkAppN (mkConst ``sliceBit) (b ++ #[num i, num u, ok, eqNat u]))
    else if op == ``BitVec.setWidth then
      return link (getBit (← n b[0]!) b[2]! i) (mkAppN (mkConst ``resizeBit) (b ++ #[num i,ok]))
    else if op == ``BitVec.replicate then
      let m ← n b[0]!
      return link (getBit m b[2]! (i%m)) (mkApp4 (mkConst ``BitVec.getLsbD_replicate) (num i) b[1]! b[0]! b[2]!)
    else if shifts && op == ``HMul.hMul && b[5]!.isAppOf ``OfNat.ofNat then
      let strideSize ← n b[5]!
      if strideSize > 64 then return none
      let mut z := mkApp2 (mkConst ``BitVec.ofNat) (num w) (num 0)
      for _ in [:strideSize] do z ← mkAppM ``HAdd.hAdd #[z,b[4]!]
      return link (getBit w z i) (mkApp4 (mkConst ``stride) (num w) b[4]! (num strideSize) (num i))
    else if op == ``HAdd.hAdd || op == ``HSub.hSub then
      let neg := bool (op == ``HSub.hSub)
      let u := getBit w b[4]! i
      let v := gateXor (getBit w b[5]! i) neg
      let c := rip (num w) b[4]! b[5]! neg i
      return link (gateXor u (gateXor v c))
        (mkApp5 (mkConst (if op == ``HAdd.hAdd then ``sumAdd else ``sumSub)) (num w) b[4]! b[5]! (num i) ok)
    else if op == ``HAnd.hAnd || op == ``HOr.hOr || op == ``HXor.hXor then
      let (fn,th) := if op == ``HAnd.hAnd then (gateAnd,``BitVec.getLsbD_and)
        else if op == ``HOr.hOr then (gateOr,``BitVec.getLsbD_or)
        else (gateXor,``BitVec.getLsbD_xor)
      return link (fn (getBit w b[4]! i) (getBit w b[5]! i)) (mkApp4 (mkConst th) (num w) (num i) b[4]! b[5]!)
  return none

-- Reuse the proof of each normalized wire. This is particularly important
-- for high fanout selectors feeding many independently addressed lanes.
abbrev N := StateT (Std.HashMap Expr (Expr × Expr)) MetaM
partial def normalizeWith (shifts indexedReads : Bool) (e : Expr) : N (Expr × Expr) := do
  let e := e.consumeMData
  if let some i := (← get)[e]? then return i
  let k := e.getAppFn.constName?.getD `unknown
  let a := e.getAppArgs
  let mut z := e
  let mut p := yes e
  if k == ``Bool.and || k == ``Bool.or || k == ``Bool.xor then
    let (x,l) ← normalizeWith shifts indexedReads a[0]!
    let (y,r) ← normalizeWith shifts indexedReads a[1]!
    z := mkApp2 (mkConst k) x y
    if z != e then
      p := mkApp7 (mkConst ``binary) (mkConst k) a[0]! a[1]! x y l r
    if let some (v,h) := simple k x y then
      p := combine e z v p h
      z := v
  else if k == ``cond then
    let (x,l) ← normalizeWith shifts indexedReads a[1]!
    let (y,r) ← normalizeWith shifts indexedReads a[2]!
    let (v,b) ← normalizeWith shifts indexedReads a[3]!
    z := muxB x y v
    p := mkAppN (mkConst ``branch) #[a[1]!,a[2]!,a[3]!,x,y,v,l,r,b]
    if x == bool false || x == bool true then
      let choice := if x == bool false then v else y
      let rule := if x == bool false then ``takeFalse else ``takeTrue
      p := combine e z choice p (mkApp2 (mkConst rule) y v)
      z := choice
    else if y == v then
      p := combine e z y p (mkApp2 (mkConst ``condSelf) x y)
      z := y
    else if y == bool true && v == bool false then
      p := combine e z x p (mkApp (mkConst ``condBit) x)
      z := x
  else if let some (v,h) ← reduceGate shifts indexedReads e then
    let (y,q) ← normalizeWith shifts indexedReads v
    z := y
    p := combine e v y h q
  modify (·.insert e (z,p))
  return (z,p)

def normalize (shifts : Bool) (e : Expr) := normalizeWith shifts false e

-- Solve independent lanes once, even when the actual BOOM pin names
-- differ. A cut treats common subexpressions as arbitrary Boolean inputs.
-- If that is too strong, deepen the cut or use the complete cone.
structure Pattern where
  cache : Std.HashMap Expr Expr := {}
  args : Array Expr := #[]
  params : Array Expr := #[]

def isBinary (e : Expr) := e.isAppOf ``Bool.and || e.isAppOf ``Bool.or || e.isAppOf ``Bool.xor

abbrev ExprSet := Std.HashSet Expr

partial def gather (e : Expr) (s : ExprSet) : ExprSet := Id.run do
  if s.contains e then return s
  let s := s.insert e
  if isBinary e then return gather e.appArg! (gather e.appFn!.appArg! s)
  if e.isAppOf ``cond then return gather e.appArg! (gather e.appFn!.appArg! (gather e.appFn!.appFn!.appArg! s))
  return s

partial def pattern (e : Expr) (shared : ExprSet) (depth : Nat) : StateM Pattern Expr := do
  if let some v := (← get).cache[e]? then return v
  let cut := shared.contains e
  let d := if cut then depth - 1 else depth
  let mut v := e
  if e == bool false || e == bool true then return e
  if (!cut || depth > 0) && isBinary e then
    v := mkApp2 e.getAppFn (← pattern e.appFn!.appArg! shared d) (← pattern e.appArg! shared d)
  else if (!cut || depth > 0) && e.isAppOf ``cond then
    v := muxB (← pattern e.appFn!.appFn!.appArg! shared d)
      (← pattern e.appFn!.appArg! shared d) (← pattern e.appArg! shared d)
  else
    v := mkFVar ⟨Name.num `GateProof.input (← get).args.size⟩
    modify fun s => {s with args := s.args.push e, params := s.params.push v}
  modify fun s => {s with cache := s.cache.insert e v}
  return v

abbrev Lanes := StateT (Std.HashMap Expr (Option Expr)) MetaM

def lane (goal : Expr) (s : Pattern) (opts : Array String := #[]) : Lanes (Option Expr) := do
  if let some p := (← get)[goal]? then return p
  let (v,g) ← (visit goal).run {}
  let id ← mkFreshFVarId
  let h := mkFVar id
  let g := { g with clauses := g.clauses.push ⟨#[-v], h⟩ }
  let some cert ← solve? g opts | do
    modify (·.insert goal none)
    return none
  let proof ← replay g cert
  let hyp := mkForall `h .default (assumeType goal (-v)) (mkConst ``False)
  let mut ty := (mkForall `h .default hyp (mkConst ``False)).abstract s.params
  let mut pf := (mkLambda `h .default hyp (proof.abstract #[h])).abstract s.params
  for _ in s.params do
    ty := mkForall `x .default (mkConst ``Bool) ty
    pf := mkLambda `x .default (mkConst ``Bool) pf
  let p ← mkAuxTheorem ty pf
  modify (·.insert goal (some p))
  return some p

partial def lanes (goal : Expr) : Lanes Expr := do
  if goal.isAppOf ``Bool.and then
    let x := goal.appFn!.appArg!
    let y := goal.appArg!
    return mkApp4 (mkConst ``both) x y (← lanes x) (← lanes y)
  let eq := if goal.isAppOf ``Bool.xor && goal.appArg! == bool true then goal.appFn!.appArg! else goal
  let mut shared : ExprSet := {}
  if eq.isAppOf ``Bool.xor then
    let l := gather eq.appFn!.appArg! {}
    let r := gather eq.appArg! {}
    shared := l.filter (r.contains ·)
  for d in [0,1,3,100000] do
    let (v,s) := (pattern goal shared d).run {}
    if let some pf ← lane v s then return mkAppN pf s.args
    if shared.isEmpty then break
  throwError "could not prove lane"

def check (e : Expr) (split : Bool := false) (shifts : Bool := false) : MetaM Expr := do
  let some (ty, x, y) := e.eq? | throwError "expected an equality"
  unless ty.isAppOf ``BitVec do throwError "expected BitVec equality"
  let w ← n ty.appArg!
  let ((goal,q),_) ← (normalize shifts (cmp w x y)).run {}
  if split then
    let (pf,_) ← (lanes goal).run {}
    return mkApp6 (mkConst ``done) (mkRawNatLit w) x y goal q pf
  let (v,g) ← (visit goal).run {}
  let id ← mkFreshFVarId
  let h := mkFVar id
  let g := { g with clauses := g.clauses.push ⟨#[-v], h⟩ }
  let some cert ← solve? g | throwError "gate problem unsolved"
  let proof ← replay g cert
  let hyp := mkForall `h .default (assumeType goal (-v)) (mkConst ``False)
  let pf := mkLambda `h .default hyp (proof.abstract #[h])
  return mkApp6 (mkConst ``done) (mkRawNatLit w) x y goal q pf

elab "gate_check" : tactic => withMainContext do
  let pf ← check (← getMainTarget)
  (← getMainGoal).assign pf
  replaceMainGoal []
elab "gate_lanes" : tactic => withMainContext do
  let pf ← check (← getMainTarget) true
  (← getMainGoal).assign pf
  replaceMainGoal []
elab "gate_shift" : tactic => withMainContext do
  let pf ← check (← getMainTarget) true true
  (← getMainGoal).assign pf
  replaceMainGoal []
end
end GateProof
