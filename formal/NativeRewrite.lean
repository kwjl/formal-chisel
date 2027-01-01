import CIRCTSSA

/- Two-state word equations for cold/direct/boom_ops.h and the scalar
   paths of LowerGraph::compute in boom_hw.h. Widths and signedness are
   resolved before these rules apply. The theorems concern values at
   the rewrite sites, assuming the emitted operations and operand bindings
   match the indicated expressions. They do not verify the C++ frontend. -/
namespace NativeRewrite
open BitVec

-- extract combines the two starting offsets only for an in-bounds slice.
theorem nestedExtract {w base len lo n : Nat} (x : BitVec w) (fits : lo + n ≤ len) :
    (x.extractLsb' base len).extractLsb' lo n = x.extractLsb' (base + lo) n := by
  ext i hi
  simp [show lo + i < len by omega, Nat.add_assoc]

def signPad {w : Nat} (n : Nat) (x : BitVec w) : BitVec n :=
  ((x.extractLsb' (w - 1) 1).replicate n).cast (Nat.one_mul n)

theorem signPad_eq {w : Nat} (n : Nat) (x : BitVec w) :
    signPad n x = if x.msb then allOnes n else 0#n := by
  ext i hi
  cases h : x.msb <;> rw [msb_eq_getLsbD_last] at h <;>
    simp [signPad, getElem_replicate, Nat.mod_one, h]

-- Empty sources have a zero sign bit. A one-bit replication is the bit
-- itself, so this expression covers the no-replicate fast path as well.
def resize {w : Nat} (signed : Bool) (n : Nat) (x : BitVec w) : BitVec n :=
  if h : n ≤ w then x.extractLsb' 0 n
  else
    let pad := if signed then signPad (n - w) x else 0#(n - w)
    (pad ++ x).cast (by omega)

theorem resize_ok {w : Nat} (signed : Bool) (n : Nat) (x : BitVec w) :
    resize signed n x = if signed then x.signExtend n else x.setWidth n := by
  unfold resize
  split
  · next h =>
    rw [signExtend_eq_setWidth_of_le x h, setWidth_eq_extractLsb' h, ite_self]
  · next h =>
    have grow := Nat.le_of_not_ge h
    cases signed
    · exact (setWidth_eq_append grow).symm
    · simp only [↓reduceIte, signPad_eq, signExtend_eq_append_of_le grow]

-- LowerGraph::compute can find either shared operand on either side of
-- the outer AND. The wire walk must preserve each width along the path.
theorem andFold {w : Nat} (arg x y : BitVec w) (same : arg = x &&& y ∨ arg = y &&& x) :
    arg &&& x = arg ∧ x &&& arg = arg := by
  have h : arg = x &&& y := same.elim id (fun e => e.trans (and_comm y x))
  rw [h, and_comm (x &&& y), ← BitVec.and_assoc]
  simp

-- A Seq write enable already gates the lane mask on the same edge.
theorem laneMask {w : Nat} (en mask : BitVec 1) (data old : BitVec w) :
    (if en &&& (en &&& mask) = 1#1 then data else old) =
    (if en &&& mask = 1#1 then data else old) := by
  rw [← BitVec.and_assoc, BitVec.and_self]

theorem staticLeft {w : Nat} (signed : Bool) (x : BitVec w) (k : Nat) :
    x ++ 0#k = resize signed (w + k) x <<< k := by
  ext i hi
  by_cases h : i < k
  · simp [getElem_append, h]
  · have lo : i - k < w := by omega
    cases signed <;> simp [resize_ok, getElem_append, getElem_signExtend, h, lo]

def lowerShr {w : Nat} (signed : Bool) (x : BitVec w) (k : Nat) :
    BitVec (max 1 (w - k)) :=
  if h : k < w then (x.extractLsb' k (w - k)).cast (by omega)
  else (if signed then x.extractLsb' (w - 1) 1 else 0#1).cast (by omega)

theorem staticRight {w : Nat} (signed : Bool) (x : BitVec w) (k : Nat) :
    lowerShr signed x k =
      (if signed then x.sshiftRight k else x >>> k).setWidth (max 1 (w - k)) := by
  ext i hi
  by_cases h : k < w
  · have lt : k + i < w := by omega
    cases signed <;> simp [lowerShr, h, lt, show i < w by omega, getElem_sshiftRight]
  · have : i = 0 := by omega
    subst i
    cases signed
    · simp [lowerShr, h, getLsbD_of_ge x k (by omega)]
    · by_cases hw : w = 0
      · subst w
        simp [lowerShr]
      · simp [lowerShr, h, hw, getLsbD_sshiftRight, msb_eq_getLsbD_last]

-- The emitted count is unsigned and fitted to the full operation width.
-- This preserves every count bit, including when the count is wider than x.
theorem dynamicRight {w k : Nat} (signed : Bool) (x : BitVec w) (count : BitVec k) :
    let n := max w k
    let a := resize signed n x
    let b := (resize false n count).toNat
    (if signed then a.sshiftRight b else a >>> b).extractLsb' 0 w =
      if signed then x.sshiftRight count.toNat else x >>> count.toNat := by
  dsimp only
  have cnt : (resize false (max w k) count).toNat = count.toNat := by
    rw [resize_ok]
    exact toNat_setWidth_of_le (Nat.le_max_right ..)
  rw [cnt]
  ext i hi
  have hi' : i < max w k := by omega
  cases signed
  · by_cases h : count.toNat + i < max w k
    · simp [resize_ok, h, hi']
    · simp [resize_ok, h, hi', getLsbD_of_ge x (count.toNat + i) (by omega)]
  · have top : (x.signExtend (max w k)).msb = x.msb := by
      by_cases h : k ≤ w
      · rw [Nat.max_eq_left h, signExtend_eq]
      · simp [msb_signExtend, show 0 < max w k by omega, show ¬ w ≥ max w k by omega]
    simp only [resize_ok, ↓reduceIte]
    rw [← getLsbD_eq_getElem (x := x.sshiftRight count.toNat) hi]
    simp only [getElem_extractLsb', Nat.zero_add,
      getLsbD_sshiftRight, getLsbD_signExtend, top, show ¬ max w k ≤ i by omega,
      show ¬ w ≤ i by omega, decide_false, Bool.not_false, Bool.true_and]
    by_cases h : count.toNat + i < max w k
    · simp [h]
    · simp [h, show ¬ count.toNat + i < w by omega]

-- dshl uses the largest possible shift to choose its result width. Its
-- value is the actual static shift followed by extension to that width.
theorem dynamicLeft {w k : Nat} (signed : Bool) (x : BitVec w) (count : BitVec k) :
    let n := w + 2^k - 1
    resize signed n x <<< (resize false n count).toNat =
      resize signed n (x ++ 0#count.toNat) := by
  dsimp only
  have fit : k ≤ w + 2^k - 1 := by have := Nat.lt_two_pow_self (n := k); omega
  have cnt : (resize false (w + 2^k - 1) count).toNat = count.toNat := by
    rw [resize_ok]
    exact toNat_setWidth_of_le fit
  have top : (x ++ 0#count.toNat).msb = x.msb := by
    by_cases h : w = 0
    · subst w
      simp [msb_zero_length]
    · simp [msb_append, h]
  rw [cnt]
  ext i hi
  by_cases h : i < count.toNat
  · cases signed <;> simp [resize_ok, getElem_signExtend, getElem_append,
      h, show i < w + count.toNat by omega]
  · cases signed
    · simp [resize_ok, getLsbD_append, h]
    · simp only [resize_ok, ↓reduceIte, getElem_shiftLeft, h, decide_false, Bool.not_false,
        Bool.true_and, getElem_signExtend, top, getElem_append]
      by_cases hi' : i - count.toNat < w
      · simp [hi', show i < w + count.toNat by omega]
      · simp [hi', show ¬ i < w + count.toNat by omega]

-- Sharing a cat operand permits a replicate and flattening an existing
-- replication doubles its repeat count without changing any bit.
theorem doubleRepeat {w : Nat} (x : BitVec w) (n : Nat) :
    x.replicate n ++ x.replicate n =
      (x.replicate (n + n)).cast (Nat.mul_add w n n) := by
  ext i hi
  rw [← getLsbD_eq_getElem hi, ← getLsbD_eq_getElem hi]
  simp only [getLsbD_append, getLsbD_cast, getLsbD_replicate, Nat.mul_add, hi,
    decide_true, Bool.true_and]
  by_cases h : i < w * n
  · simp [h]
  · have mod : (i - w * n) % w = i % w := by
      conv => rhs; rw [← Nat.sub_add_cancel (Nat.le_of_not_lt h)]
      rw [Nat.add_mul_mod_self_left]
    simp [h, mod, show i - w * n < w * n by omega]

-- The native mux first fits both operands to the common output width.
-- Equal SSA operands may bypass the mux. Equality of values suffices.
def lowerMux {w : Nat} (sel : Bool) (yes no : BitVec w) : Nat :=
  if yes = no then yes.toNat
  else CIRCTSSA.denote #[] #[sel.toNat, yes.toNat, no.toNat] ⟨.mux, w, 0, 1, 2⟩

theorem select {w v : Nat} (signed sel : Bool) (x : BitVec w) (y : BitVec v) :
    let n := max w v
    lowerMux sel (resize signed n x) (resize signed n y) =
      (if sel then (if signed then x.signExtend n else x.setWidth n)
       else (if signed then y.signExtend n else y.setWidth n)).toNat := by
  have mux (a b : BitVec (max w v)) :
      lowerMux sel a b = (if sel then a else b).toNat := by
    unfold lowerMux
    split
    · next h => rw [h, ite_self]
    · cases sel <;> simp [CIRCTSSA.denote]
  simp only [mux, resize_ok]

-- Index is already fitted to the address width. ArrayCreate lists the
-- highest row first and ArrayGet numbers from the low end. A padding
-- slot selects row zero. The physical row count must fit the address.
theorem index {w bits : Nat} (first : BitVec w) (rest : List (BitVec w))
    (idx : BitVec bits) (fits : (first :: rest).length ≤ 2^bits) :
    let rows := first :: rest
    let highFirst := (rows ++ List.replicate (2^bits - rows.length) first).reverse
    highFirst[2^bits - 1 - idx.toNat]? = some (rows[idx.toNat]?.getD first) := by
  let rows := first :: rest
  let padded := rows ++ List.replicate (2^bits - rows.length) first
  have len : padded.length = 2^bits := by
    simp only [padded, rows, List.length_append, List.length_replicate, Nat.add_sub_of_le fits]
  have bound := idx.isLt
  change padded.reverse[2^bits - 1 - idx.toNat]? = some (rows[idx.toNat]?.getD first)
  rw [List.getElem?_reverse (by omega), len, show 2^bits - 1 - (2^bits - 1 - idx.toNat) =
    idx.toNat by omega]
  unfold padded
  rw [List.getElem?_append]
  split
  · next h => simp [h]
  · next h => simp [h, show idx.toNat - rows.length <
      2^bits - rows.length by omega]

/- Evaluate concrete normalized instructions. A unary node has a literal
   parameter in b. A binary node has a literal parameter in c. These ops
   read no width-table entries. -/
def eval1 (op : CIRCTSSA.Kind) (width x param : Nat) :=
  CIRCTSSA.denote #[] #[x] ⟨op, width, 0, param, 0⟩

def eval2 (op : CIRCTSSA.Kind) (width x y param : Nat) :=
  CIRCTSSA.denote #[] #[x, y] ⟨op, width, 0, 1, param⟩

theorem ssaExtract {w : Nat} (x : BitVec w) (lo n : Nat) :
    eval1 .extract n x.toNat lo = (x.extractLsb' lo n).toNat := by
  simp [eval1, CIRCTSSA.denote, CIRCTSSA.slice, Nat.shiftRight_eq_div_pow]

theorem ssaConcat {w v : Nat} (x : BitVec w) (y : BitVec v) :
    eval2 .concat (w + v) x.toNat y.toNat v = (x ++ y).toNat := by
  simp [eval2, CIRCTSSA.denote, Nat.shiftLeft_eq]

theorem ssaSignPad {w : Nat} (n : Nat) (x : BitVec w) :
    eval1 .replicate n (eval1 .extract 1 x.toNat (w - 1)) 1 = (signPad n x).toNat := by
  have bit : x.extractLsb' (w - 1) 1 = ofBool x.msb := by
    ext i hi
    have : i = 0 := by omega
    subst i
    simp [msb_eq_getLsbD_last]
  rw [ssaExtract, bit, signPad_eq]
  cases x.msb <;> simp [eval1, CIRCTSSA.denote]

def lowerResize (signed : Bool) (w n x : Nat) : Nat :=
  if n ≤ w then eval1 .extract n x 0
  else
    let pad := if signed then eval1 .replicate (n - w) (eval1 .extract 1 x (w - 1)) 1 else 0
    eval2 .concat n pad x w

theorem ssaResize {w : Nat} (signed : Bool) (n : Nat) (x : BitVec w) :
    lowerResize signed w n x.toNat = (resize signed n x).toNat := by
  unfold lowerResize resize
  by_cases h : n ≤ w
  · simp only [h, ↓reduceIte, ↓reduceDIte, ssaExtract]
  · have len : n - w + w = n := by omega
    cases signed <;> simp only [h, ↓reduceIte, ↓reduceDIte, ssaSignPad, toNat_cast,
      ← ssaConcat, len, Bool.false_eq_true, toNat_zero]

theorem ssaLeft {w : Nat} (x y : BitVec w) :
    eval2 .shl w x.toNat y.toNat 0 = (x <<< y.toNat).toNat := by
  by_cases h : y.toNat < w
  · simp [eval2, CIRCTSSA.denote, h, Nat.shiftLeft_eq]
  · rw [shiftLeft_eq_zero (Nat.le_of_not_lt h)]
    simp [eval2, CIRCTSSA.denote, h]

theorem ssaUnsignedRight {w : Nat} (x y : BitVec w) :
    eval2 .shru w x.toNat y.toNat 0 = (x >>> y.toNat).toNat := by
  by_cases h : y.toNat < w
  · simp [eval2, CIRCTSSA.denote, h, Nat.shiftRight_eq_div_pow]
  · rw [ushiftRight_eq_zero (Nat.le_of_not_lt h)]
    simp [eval2, CIRCTSSA.denote, h]

private theorem highMask (w n i : Nat) (h : n ≤ w) :
    (2^w - 2^(w - n)).testBit i = decide (w ≤ n + i ∧ i < w) := by
  have mask : 2^w - 2^(w - n) = (2^n - 1) <<< (w - n) := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_sub_of_le h]
  rw [mask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq]
  omega

theorem ssaSignedRight {w : Nat} (x y : BitVec w) :
    eval2 .shrs w x.toNat y.toNat 0 = (x.sshiftRight y.toNat).toNat := by
  let n := min w y.toNat
  change (if x.getLsbD (w - 1) then (x.toNat / 2^n) ||| (2^w - 2^(w - n))
    else x.toNat / 2^n) = _
  rw [← msb_eq_getLsbD_last]
  apply Nat.eq_of_testBit_eq
  intro i
  have data : (x.toNat / 2^n).testBit i =
      if y.toNat + i < w then x.getLsbD (y.toNat + i) else false := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    change x.getLsbD (n + i) = _
    split
    · next h => rw [show n = y.toNat by omega]
    · exact getLsbD_of_ge x _ (by omega)
  change _ = (x.sshiftRight y.toNat).getLsbD i
  rw [getLsbD_sshiftRight]
  by_cases hi : i < w
  · by_cases lt : y.toNat + i < w
    · cases x.msb <;> simp [data, lt, Nat.not_le_of_lt hi, highMask w n i (Nat.min_le_left ..),
        show ¬ w ≤ n + i by omega]
    · cases x.msb <;> simp [data, lt, hi, Nat.not_le_of_lt hi, highMask w n i (Nat.min_le_left ..),
        show w ≤ n + i by omega]
  · cases x.msb <;> simp [data, hi, Nat.le_of_not_lt hi, highMask w n i (Nat.min_le_left ..),
      show ¬ y.toNat + i < w by omega]

-- Compose the instruction equations through both resizing operations and
-- the final truncation. The dshr answer always has the data input width.
theorem ssaDynamicRight {w k : Nat} (signed : Bool) (x : BitVec w) (count : BitVec k) :
    let n := max w k
    let a := lowerResize signed w n x.toNat
    let b := lowerResize false k n count.toNat
    eval1 .extract w (eval2 (if signed then .shrs else .shru) n a b 0) 0 =
      (if signed then x.sshiftRight count.toNat else x >>> count.toNat).toNat := by
  have word := congrArg BitVec.toNat (dynamicRight signed x count)
  cases signed <;> simpa only [ssaResize, Bool.false_eq_true, ↓reduceIte, ssaUnsignedRight,
    ssaSignedRight, ssaExtract] using word

theorem ssaDynamicLeft {w k : Nat} (signed : Bool) (x : BitVec w) (count : BitVec k) :
    let n := w + 2^k - 1
    let a := lowerResize signed w n x.toNat
    let b := lowerResize false k n count.toNat
    eval2 .shl n a b 0 = (resize signed n (x ++ 0#count.toNat)).toNat := by
  simp only [ssaResize, ssaLeft, dynamicLeft]

theorem ssaBitwise {w : Nat} (x y : BitVec w) :
    eval2 .and w x.toNat y.toNat 0 = (x &&& y).toNat ∧
    eval2 .or w x.toNat y.toNat 0 = (x ||| y).toNat ∧
    eval2 .xor w x.toNat y.toNat 0 = (x ^^^ y).toNat ∧
    eval2 .xor w x.toNat (allOnes w).toNat 0 = (~~~x).toNat := by
  rw [← xor_allOnes]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem subWord {w : Nat} (x y : BitVec w) :
    eval2 .sub w x.toNat y.toNat 0 = (x - y).toNat := by
  change (if x.toNat < y.toNat then 2^w + x.toNat - y.toNat else x.toNat - y.toNat) = _
  split
  · next h =>
    rw [toNat_sub_of_lt (BitVec.lt_def.mpr h)]
    omega
  · next h => exact (toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_not_lt h))).symm

def value {w : Nat} (signed : Bool) (x : BitVec w) : Int :=
  if signed then x.toInt else x.toNat

theorem resize_value {w : Nat} (signed : Bool) (n : Nat) (x : BitVec w) :
    resize signed n x = BitVec.ofInt n (value signed x) := by
  cases signed
  · simp [resize_ok, value, ofInt_natCast, ofNat_toNat]
  · rw [resize_ok]
    rfl

-- Arithmetic results wrap at the inferred widths. The source values are
-- interpreted before resizing, including mixed-width negative operands.
theorem arithmetic {w v : Nat} (signed : Bool) (x : BitVec w) (y : BitVec v) :
    let n := max w v + 1
    let a := lowerResize signed w n x.toNat
    let b := lowerResize signed v n y.toNat
    let m := w + v
    let p := value signed x
    let q := value signed y
    eval2 .add n a b 0 = (BitVec.ofInt n (p + q)).toNat ∧
    eval2 .sub n a b 0 = (BitVec.ofInt n (p - q)).toNat ∧
    eval2 .mul m (lowerResize signed w m x.toNat) (lowerResize signed v m y.toNat) 0 =
      (BitVec.ofInt m (p * q)).toNat ∧
    eval2 .sub (w + 1) 0 (lowerResize signed w (w + 1) x.toNat) 0 =
      (BitVec.ofInt (w + 1) (-p)).toNat := by
  have neg (a : BitVec (w + 1)) : eval2 .sub (w + 1) 0 a.toNat 0 = (-a).toNat := by
    rw [← BitVec.zero_sub]
    exact subWord 0 a
  simp only [ssaResize, subWord, neg, resize_value, Int.sub_eq_add_neg, ofInt_add, ofInt_mul,
    ofInt_neg, BitVec.sub_eq_add_neg]
  exact ⟨rfl, trivial, rfl, trivial⟩

private theorem signedOrder {w : Nat} (x y : BitVec w) :
    eval2 .slt 1 x.toNat y.toNat w = (decide (x.toInt < y.toInt)).toNat ∧
    eval2 .sle 1 x.toNat y.toNat w = (decide (x.toInt ≤ y.toInt)).toNat := by
  have sx : x.toNat.testBit (w - 1) = x.msb := (msb_eq_getLsbD_last x).symm
  have sy : y.toNat.testBit (w - 1) = y.msb := (msb_eq_getLsbD_last y).symm
  simp [eval2, CIRCTSSA.denote, CIRCTSSA.signedLT, sx, sy]
  cases hx : x.msb <;> cases hy : y.msb
  · simp [toInt_eq_msb_cond, hx, hy]
  · have h := Int.lt_of_lt_of_le (toInt_neg_of_msb_true hy) (toInt_nonneg_of_msb_false hx)
    simp [Int.not_le.mpr h, Int.not_lt.mpr (Int.le_of_lt h)]
  · have h := Int.lt_of_lt_of_le (toInt_neg_of_msb_true hx) (toInt_nonneg_of_msb_false hy)
    simp [h, Int.le_of_lt h]
  · simp [toInt_eq_msb_cond, hx, hy]

-- emit chooses n = max 1 (max w v) for comparisons. Any common width
-- preserving both operands gives the same six comparison results.
theorem comparison {w v n : Nat} (signed : Bool) (x : BitVec w) (y : BitVec v)
    (wx : w ≤ n) (wy : v ≤ n) :
    let a := lowerResize signed w n x.toNat
    let b := lowerResize signed v n y.toNat
    let p := value signed x
    let q := value signed y
    eval2 (if signed then .slt else .ult) 1 a b n = (decide (p < q)).toNat ∧
    eval2 (if signed then .sle else .ule) 1 a b n = (decide (p ≤ q)).toNat ∧
    eval2 (if signed then .sgt else .ugt) 1 a b n = (decide (p > q)).toNat ∧
    eval2 (if signed then .sge else .uge) 1 a b n = (decide (p ≥ q)).toNat ∧
    eval2 .eq 1 a b 0 = (decide (p = q)).toNat ∧
    eval2 .ne 1 a b 0 = (decide (p ≠ q)).toNat := by
  cases signed
  · simp only [ssaResize, resize_ok, value, Bool.false_eq_true, ↓reduceIte,
      toNat_setWidth_of_le wx, toNat_setWidth_of_le wy]
    have heq : (x.toNat == y.toNat) = decide ((x.toNat : Int) = (y.toNat : Int)) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Int.ofNat_inj]
    simp [eval2, CIRCTSSA.denote, bne, heq]
  · have le := signedOrder (x.signExtend n) (y.signExtend n)
    have ge := signedOrder (y.signExtend n) (x.signExtend n)
    simp only [ssaResize, resize_ok, value, ↓reduceIte, toInt_signExtend_of_le wx,
      toInt_signExtend_of_le wy] at le ge ⊢
    refine ⟨le.1, le.2, ge.1, ge.2, ?_⟩
    have eq : ((x.signExtend n).toNat = (y.signExtend n).toNat) ↔ x.toInt = y.toInt := by
      rw [toNat_inj, ← toInt_inj, toInt_signExtend_of_le wx, toInt_signExtend_of_le wy]
    have heq : ((x.signExtend n).toNat == (y.signExtend n).toNat) =
        decide (x.toInt = y.toInt) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, eq]
    simp [eval2, CIRCTSSA.denote, bne, heq]

-- Division and remainder are outside the current CIRCTSSA dialect.
-- These are BitVec identities for the widened data path, with quotient
-- width w (+ 1 if signed) and remainder width min w v. The identities
-- use Lean's total operations. Apply them to hardware only for nonzero
-- divisors. No behavior is asserted for undefined hardware results.
theorem signedDivRem {w v n : Nat} (x : BitVec w) (y : BitVec v)
    (wx : w + 1 ≤ n) (wy : v ≤ n) :
    let a := resize true n x
    let b := resize true n y
    (a.sdiv b).extractLsb' 0 (w + 1) = BitVec.ofInt (w + 1) (x.toInt.tdiv y.toInt) ∧
    (a.srem b).extractLsb' 0 (min w v) = BitVec.ofInt (min w v) (x.toInt.tmod y.toInt) := by
  have hx : w ≤ n := by omega
  have rem : min w v ≤ n := by omega
  dsimp only
  constructor
  · apply eq_of_toInt_eq
    rw [← setWidth_eq_extractLsb' wx, ← signExtend_eq_setWidth_of_le _ wx,
      toInt_signExtend_eq_toInt_bmod_of_le _ wx, toInt_sdiv, toInt_ofInt,
      Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 wx)]
    simp only [resize_ok, ↓reduceIte, toInt_signExtend_of_le hx, toInt_signExtend_of_le wy]
  · rw [← setWidth_eq_extractLsb' rem, ← signExtend_eq_setWidth_of_le _ rem,
      signExtend, toInt_srem]
    simp only [resize_ok, ↓reduceIte, toInt_signExtend_of_le hx, toInt_signExtend_of_le wy]

theorem unsignedDivRem {w v n : Nat} (x : BitVec w) (y : BitVec v)
    (wx : w ≤ n) (wy : v ≤ n) :
    let a := resize false n x
    let b := resize false n y
    (a / b).extractLsb' 0 w = BitVec.ofNat w (x.toNat / y.toNat) ∧
    (a % b).extractLsb' 0 (min w v) = BitVec.ofNat (min w v) (x.toNat % y.toNat) := by
  have rem : min w v ≤ n := by omega
  have trunc (r : Nat) (a : BitVec n) : a.setWidth r = BitVec.ofNat r a.toNat :=
    (ofNat_toNat r a).symm
  simp only [resize_ok, Bool.false_eq_true, ↓reduceIte, ← setWidth_eq_extractLsb' wx,
    ← setWidth_eq_extractLsb' rem, trunc, toNat_udiv, toNat_umod,
    toNat_setWidth_of_le wx, toNat_setWidth_of_le wy, _root_.and_self]

-- Pack low row first, using radix 2^w. The input to ArrayCreate itself
-- is high row first, so its packed value is packRows highFirst.reverse.
def packRows {w : Nat} (rows : List (BitVec w)) : Nat :=
  rows.foldr (fun x tail => x.toNat + tail * 2^w) 0

private theorem rowSlice {w : Nat} (rows : List (BitVec w)) (i : Nat) :
    CIRCTSSA.slice (packRows rows) (i * w) w = (rows[i]?.getD 0#w).toNat := by
  unfold CIRCTSSA.slice
  induction rows generalizing i with
  | nil => simp [packRows]
  | cons x xs ih =>
    change (x.toNat + packRows xs * 2^w) / 2^(i * w) % 2^w = _
    cases i with
    | zero => simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
    | succ i =>
      rw [Nat.succ_mul, Nat.add_comm (i * w), Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt x.isLt,
        Nat.zero_add, List.getElem?_cons_succ]
      exact ih i

theorem ssaIndex {w bits : Nat} (first : BitVec w) (rest : List (BitVec w))
    (idx : BitVec bits) (fits : (first :: rest).length ≤ 2^bits) (hw : 0 < w) :
    let rows := first :: rest
    let highFirst := (rows ++ List.replicate (2^bits - rows.length) first).reverse
    CIRCTSSA.denote #[2^bits * w, bits] #[packRows highFirst.reverse, idx.toNat]
      ⟨.arrayGet, w, 0, 1, 0⟩ = (rows[idx.toNat]?.getD first).toNat := by
  let rows := first :: rest
  let highFirst := (rows ++ List.replicate (2^bits - rows.length) first).reverse
  have len : highFirst.length = 2^bits := by
    simp only [highFirst, rows, List.length_reverse, List.length_append, List.length_replicate,
      Nat.add_sub_of_le fits]
  have slot : highFirst.reverse[idx.toNat]? = some (rows[idx.toNat]?.getD first) := by
    rw [List.getElem?_reverse (by rw [len]; exact idx.isLt), len]
    exact index first rest idx fits
  change (if idx.toNat * w < 2^bits * w then
    CIRCTSSA.slice (packRows highFirst.reverse) (idx.toNat * w) w else 0) = _
  rw [if_pos (Nat.mul_lt_mul_of_pos_right idx.isLt hw), rowSlice, slot]
  rfl

end NativeRewrite
