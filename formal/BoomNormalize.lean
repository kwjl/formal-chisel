import Std.Tactic.BVDecide

/- Word-level rules for the two elaborations of the predictor write
   packets. Check only the small masks by enumeration. All index, tag
   and mux rewrites are valid for arbitrary input data and use ordinary
   equality proofs, with no SAT oracle. -/
namespace BoomNormalize
open BitVec

theorem mask (x : BitVec 4) (b : Bool) :
    (x &&& BitVec.replicate 4 (BitVec.ofBool b)) = (bif b then x else 0#4) := by
  revert x b
  decide +kernel

theorem cmp (x : BitVec 4) (b : Bool) :
    ((BitVec.ofBool b ++ x) == 0#5) = ((b || x != 0#4) ^^ true) := by
  revert x b
  decide +kernel

theorem maskR (x : BitVec 4) (b : BitVec 1) :
    (BitVec.replicate 4 b &&& x) = (bif b.getLsbD 0 then x else 0#4) := by
  revert x b
  decide +kernel

theorem foldSlice {w hi lo start : Nat} (x : BitVec w) (v : BitVec lo) :
    x.extractLsb' (start + lo) hi ++ (x.extractLsb' start lo ^^^ v) =
      x.extractLsb' start (hi + lo) ^^^ (0#hi ++ v) := by
  rw [← extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := start + lo) rfl, xor_append, xor_zero]
theorem foldWord {hi lo : Nat} (x : BitVec (hi + lo)) (v : BitVec lo) :
    x.extractLsb' lo hi ++ (x.extractLsb' 0 lo ^^^ v) =
      x ^^^ (0#hi ++ v) := by
  simpa only [extractLsb'_eq_self, Nat.zero_add] using foldSlice (hi := hi) (start := 0) x v
theorem foldBit {hi : Nat} (x : BitVec (hi + 1)) (v : Bool) :
    x.extractLsb' 1 hi ++ BitVec.ofBool (x.getLsbD 0 ^^ v) =
      x ^^^ (0#hi ++ BitVec.ofBool v) := by
  rw [← foldWord, ← ofBool_xor_ofBool]
  have h : BitVec.ofBool (x.getLsbD 0) = x.extractLsb' 0 1 := by
    ext i hi'
    have : i = 0 := by omega
    subst i
    simp [BitVec.getElem_extractLsb']
  rw [h]

theorem join {w hi lo start top : Nat} (x : BitVec w) (v : BitVec lo) (h : top = start + lo) :
    x.extractLsb' top hi ++ (x.extractLsb' start lo ^^^ v) =
      x.extractLsb' start (hi + lo) ^^^ (0#hi ++ v) := h.symm ▸ foldSlice x v

theorem flipped {α : Type} (b : Bool) (x y : α) :
    (bif (b ^^ true) then x else y) = (bif b then y else x) := by cases b <;> rfl

theorem oneEq (b : Bool) : (BitVec.ofBool b == 1#1) = b := by cases b <;> rfl

theorem joinTag {w hi lo start top : Nat} (x : BitVec w) (v : BitVec lo) (b : BitVec 1)
    (h : top = start + lo) :
    b ++ x.extractLsb' top hi ++ (x.extractLsb' start lo ^^^ v) =
      (b ++ (x.extractLsb' start (hi + lo) ^^^ (0#hi ++ v))).cast (Nat.add_assoc ..).symm := by
  rw [← join x v h]
  exact BitVec.append_assoc ..

-- An update is present when either the valid flag or the branch mask is set.
theorem splitTag (x : BitVec 1) (y : BitVec 8) :
    (x ++ y != 0#9) = (x.getLsbD 0 || y != 0#8) := by
  revert x y
  decide +kernel

-- Two implementations of the inclusive eight-slot branch prefix mask.
-- Check all input masks, including non-one-hot values.
def prefix8 (x : BitVec 8) : BitVec 8 :=
  let y7 := x.extractLsb' 0 7 ||| x.extractLsb' 1 7
  let y6 := y7.extractLsb' 0 6 ||| x.extractLsb' 2 6
  let y5 := y6.extractLsb' 0 5 ||| x.extractLsb' 3 5
  let y4 := y5.extractLsb' 0 4 ||| x.extractLsb' 4 4
  let y3 := y4.extractLsb' 0 3 ||| x.extractLsb' 5 3
  let y2 := y3.extractLsb' 0 2 ||| x.extractLsb' 6 2
  ofBool (x.getLsbD 7) ++ ofBool (y7.getLsbD 6) ++ ofBool (y6.getLsbD 5) ++ ofBool (y5.getLsbD 4) ++
    ofBool (y4.getLsbD 3) ++ ofBool (y3.getLsbD 2) ++ ofBool (y2.getLsbD 1) ++
    ofBool (y2.getLsbD 0 || x.getLsbD 7)

theorem prefixMask (m : Bool) (x : BitVec 8) :
    (BitVec.replicate 8 (BitVec.ofBool m) ||| x ||| (BitVec.ofBool false ++ x.extractLsb' 1 7) |||
       (0#2 ++ x.extractLsb' 2 6) ||| (0#3 ++ x.extractLsb' 3 5) |||
       (0#4 ++ x.extractLsb' 4 4) ||| (0#5 ++ x.extractLsb' 5 3) |||
       (0#6 ++ x.extractLsb' 6 2) ||| (0#7 ++ ofBool (x.getLsbD 7))) =
      (BitVec.replicate 8 (BitVec.ofBool m) ||| prefix8 x) := by
  simp only [BitVec.or_assoc]
  congr 1
  revert x
  decide +kernel

theorem bitPick {w : Nat} (p : Bool) (x y : BitVec w) (i : Nat) :
    BitVec.getLsbD (bif p then x else y) i = (bif p then x.getLsbD i else y.getLsbD i) := by
  cases p <;> rfl

theorem read2 (x y b : Bool) :
    ((BitVec.ofBool x ++ BitVec.ofBool y) >>> (BitVec.ofBool false ++ BitVec.ofBool (!b))).getLsbD 0 =
      (bif b then y else x) := by cases x <;> cases y <;> cases b <;> rfl

theorem align40 (x : BitVec 40) :
    (((x ^^^ BitVec.ofNat 40 1099511627775) ||| 7#40) ^^^ BitVec.ofNat 40 1099511627775) =
      x.extractLsb' 3 37 ++ 0#3 := by
  change (((x ^^^ BitVec.allOnes 40) ||| (0#37 ++ BitVec.allOnes 3)) ^^^ BitVec.allOnes 40) = _
  ext i hi
  rw [getElem_xor, getElem_or, getElem_xor, getElem_append, getElem_append, getElem_allOnes]
  split
  · rw [getElem_allOnes]
    simp
  · rw [getElem_zero, getElem_extractLsb', show 3 + (i - 3) = i by omega,
      getLsbD_eq_getElem hi]
    simp

-- A hit updates the selected bypass way. A miss updates the replacement
-- way and advances the replacement bit. Reset overrides either update.
theorem firstWay {α : Type} (r en hit a s : Bool) (q z x : α) :
    (let nr := r ^^ true
     let hold := nr && (en ^^ true)
     let update := en && nr
     let found := hit && update
     let absent := (hit ^^ true) && update
     bif (hold ^^ true) && (bif found then a else ((absent ^^ true) || (s ^^ true))) then
       (bif hold then z else
         (bif found then (bif a then x else z) else (bif (absent ^^ true) || s then z else x)))
     else q) =
    (bif r then z else
      (bif (en && (hit ^^ true) && (s ^^ true)) || ((en && hit) && a) then x else q)) := by
  cases r <;> cases en <;> cases hit <;> cases a <;> cases s <;> rfl

theorem secondWay {α : Type} (r en hit a s : Bool) (q z x : α) :
    (let nr := r ^^ true
     let hold := nr && (en ^^ true)
     let update := en && nr
     let found := hit && update
     let absent := (hit ^^ true) && update
     bif (hold ^^ true) && (bif found then a else ((absent ^^ true) || s)) then
       (bif hold || ((bif found then a else (absent && s)) ^^ true) then z else x)
     else q) =
    (bif r then z else
      (bif (en && (hit ^^ true) && s) || ((en && hit) && a) then x else q)) := by
  cases r <;> cases en <;> cases hit <;> cases a <;> cases s <;> rfl

theorem tagWay {α : Type} (r en hit other : Bool) (q z x : α) :
    (bif r || (((en ^^ true) || hit || other) ^^ true) then
      (bif r || ((en ^^ true) || hit || other) then z else x) else q) =
      (bif r then z else (bif (en && (hit ^^ true) && (other ^^ true)) then x else q)) := by
  cases r <;> cases en <;> cases hit <;> cases other <;> rfl

theorem bitWay (a en hit x q : Bool) :
    (bif a && ((en ^^ true) || hit) then q else
      ((((en ^^ true) || hit) ^^ true) && a && x)) =
      (a && (bif (en && (hit ^^ true)) then x else q)) := by
  cases a <;> cases en <;> cases hit <;> rfl

-- The micro-BTB stores a branch and jump target per entry. Its saturating
-- counter selects between allocation, taken-branch and non-branch updates.
theorem split4 (x : BitVec 1) (y : BitVec 4) :
    (x ++ y != 0#5) = (x.getLsbD 0 || y != 0#4) := by
  revert x y
  decide +kernel

theorem holdWay {α : Type} (nr en : Bool) (q z x : α) :
    (let hold := nr && (en ^^ true)
     bif hold then q else (bif hold || ((en && nr) ^^ true) then z else x)) =
    (bif nr then (bif en then x else q) else z) := by
  cases nr <;> cases en <;> rfl

theorem counterWay {α : Type} (r en hit branch : Bool) (q z x y v : α) :
    (let wr := en && (r ^^ true)
     let matched := hit && wr
     bif r || en then
       (bif wr && (hit ^^ true) then x else (bif matched && branch then y else
         (bif (branch ^^ true) && matched then v else z))) else q) =
    (bif r then z else
      (bif en then (bif hit ^^ true then x else (bif branch then y else v)) else q)) := by
  cases r <;> cases en <;> cases hit <;> cases branch <;> rfl

theorem shiftGate (nr rst x : Bool) :
    ((((nr && rst) ^^ true) && ((rst ^^ true) && nr)) && true && x) =
      ((rst ^^ true) && nr && x) := by
  cases nr <;> cases rst <;> rfl

theorem shiftSeed (r rst x : Bool) :
    (bif rst || r then ((r ^^ true) && rst) else x) =
      (bif (rst ^^ true) && (r ^^ true) then x else ((r ^^ true) && rst)) := by
  cases r <;> cases rst <;> rfl

theorem chooseBranch {w : Nat} (a : Bool) (jal : BitVec 1) (i j : BitVec w) :
    ((a && (jal.getLsbD 0 ^^ true)) && (i == j)) = ((a && (i == j)) && (jal.getLsbD 0 ^^ true)) := by
  cases a <;> simp [Bool.and_comm]

theorem skipFalse (a b : Bool) :
    (bif a then false else b) = (!a && b) := by cases a <;> rfl

theorem chooseJump {w : Nat} (a : Bool) (jal : BitVec 1) (i j : BitVec w) :
    ((a && jal.getLsbD 0) && (i == j)) = ((a && (i == j)) && jal.getLsbD 0) := by
  cases a <;> simp [Bool.and_comm]

-- The four BIM commands occupy the low 44 bits of a 2048-bit array slot.
set_option exponentiation.threshold 2048 in
theorem bimPacket (x : BitVec 44) :
    x.setWidth 2048 = (0#2004 ++ x) := by
  exact setWidth_eq_append (by decide)
end BoomNormalize
