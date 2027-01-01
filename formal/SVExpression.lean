import CIRCTSSA

/-!
Two-state, sized, straight-line SystemVerilog expressions.

An identifier denotes an unsigned packed vector [width-1:0], including [0:0].
The normal form uses explicit casts for signed comparisons, arithmetic right
shift, widened address products and zero-extending a replacement lane. The
only selects are indexed part selects of identifiers. Index zero names the
least significant lane. Out-of-range lanes are guarded *before* selection.

As in CIRCTSSA, evaluation has a total Nat extension off the typed domain.
The SV interpretation applies to width-checked nodes (positive widths,
fitting literals, whole lanes and replications, etc.) and in-range values.
The extension is useful for equational reasoning, not an SV interpretation
of invalid graphs. No four-state, event-scheduling or parser semantics.
-/
namespace CIRCTSSA.SV

inductive Binary where
  | band | bor | bxor | add (w : Nat) | sub (w : Nat) | mul (w : Nat)
  | shl (w : Nat) | shr (w : Nat) | ashr (w : Nat)
  | eq | ne | lt | le | slt (w : Nat) | sle (w : Nat)

inductive Expr where
  | wire (id : Nat)
  | lit (width value : Nat)
  | bin (op : Binary) (x y : Expr)
  | cond (test yes no : Expr)
  | cat (x y : Expr) (lowWidth : Nat)
  | copies (width stride : Nat) (x : Expr)
  | part (id : Nat) (base : Expr) (width : Nat)
  | redXor (width : Nat) (x : Expr)
  -- Widen the unsigned left operand *before* multiplying or shifting.
  -- Only used where the result fits: full products and in-bounds inserts.
  | wideMul (width : Nat) (x y : Expr)
  | wideShl (width : Nat) (x y : Expr)

def mask (w x : Nat) : Nat := x &&& (2^w - 1)

-- Signed order is unsigned order within each sign class, negative first.
def compareSigned (w x y : Nat) (sameSign : Bool) : Bool :=
  let negX := x.testBit (w-1)
  let negY := y.testBit (w-1)
  if negX then !negY || sameSign else !negY && sameSign

def Binary.eval (op : Binary) (x y : Nat) : Nat :=
  match op with
  | .band => x &&& y
  | .bor => x ||| y
  | .bxor => x ^^^ y
  | .add w => mask w (x + y)
  | .sub w => (x + (if x < y then 2^w else 0)) - y
  | .mul w => mask w (x * y)
  | .shl w => if y ≥ w then 0 else mask w (x <<< y)
  | .shr w => if y ≥ w then 0 else x >>> y
  | .ashr w =>
    let k := min w y
    let high := if x.testBit (w-1) then 2^w - 2^(w-k) else 0
    (x >>> k) ||| high
  | .eq => (x == y).toNat
  | .ne => (x != y).toNat
  | .lt => (decide (x < y)).toNat
  | .le => (decide (x ≤ y)).toNat
  | .slt w => (compareSigned w x y (decide (x < y))).toNat
  | .sle w => (compareSigned w x y (decide (x ≤ y))).toNat

-- Reduction XOR via a balanced tree. At stage k, bit i is the parity
-- of the 2^k original bits starting at i, padded with zeroes on the left.
def treeFold (r : Std.Legacy.Range) (x : Nat) : Nat := Id.run do
  let mut word := x
  let mut span := 1
  for _ in r do
    word := word ^^^ (word >>> span)
    span := span + span
  return (word.testBit 0).toNat

def reduction (w x : Nat) := treeFold [:w.log2 + 1] x

def Expr.eval (e : Expr) (v : Array Nat) : Nat :=
  match e with
  | .wire id => v[id]!
  | .lit _ n => n
  | .bin op x y => op.eval (x.eval v) (y.eval v)
  | .cond test yes no => if test.eval v ≠ 0 then yes.eval v else no.eval v
  | .cat x y k => ((x.eval v) <<< k) ||| y.eval v
  | .copies w k x => x.eval v * ((2^w - 1) / (2^k - 1))
  | .part id base w => mask w (v[id]! >>> base.eval v)
  | .redXor w x => reduction w (x.eval v)
  | .wideMul _ x y => x.eval v * y.eval v
  | .wideShl _ x y => x.eval v <<< y.eval v

-- Use a full-width *unsigned* product in both the bounds check and the
-- selected arm. An index with high bits set must not alias an earlier lane.
def offset (indexWidth index stride : Nat) : Expr :=
  let n := stride.log2 + 1
  .wideMul (indexWidth + n) (.wire index) (.lit n stride)

def expr (ws : Array Nat) (o : Node) : Expr :=
  let ⟨k,w,a,b,c⟩ := o
  let x := Expr.wire a
  let y := Expr.wire b
  match k with
  | .constant => .lit w a
  | .and => .bin .band x y
  | .or => .bin .bor x y
  | .xor => .bin .bxor x y
  | .add => .bin (.add w) x y
  | .sub => .bin (.sub w) x y
  | .mul => .bin (.mul w) x y
  | .shl => .bin (.shl w) x y
  | .shru => .bin (.shr w) x y
  | .shrs => .bin (.ashr w) x y
  | .concat => .cat x y c
  | .mux => .cond x y (.wire c)
  | .extract => .part a (.lit (b.log2 + 1) b) w
  | .replicate => .copies w b x
  | .eq => .bin .eq x y
  | .ne => .bin .ne x y
  | .ult => .bin .lt x y
  | .ule => .bin .le x y
  | .ugt => .bin .lt y x
  | .uge => .bin .le y x
  | .slt => .bin (.slt c) x y
  | .sle => .bin (.sle c) x y
  | .sgt => .bin (.slt c) y x
  | .sge => .bin (.sle c) y x
  | .parity => .redXor ws[a]! x
  | .arrayGet =>
    let pos := offset ws[b]! b w
    let size := ws[a]!
    .cond (.bin .lt pos (.lit (size.log2 + 1) size)) (.part a pos w) (.lit w 0)
  | .arrayInject =>
    let bits := ws[c]!
    let pos := offset ws[b]! b bits
    let delta := Expr.bin .bxor (.part a pos bits) (.wire c)
    .cond (.bin .lt pos (.lit (w.log2 + 1) w)) (.bin .bxor x (.wideShl w delta pos)) x
  | .bitcast => x
  | .invalid _ => .lit w 0

-- Independent bit-level descriptions of the reduction, comparison and
-- replication primitives used by the packed evaluator.
def xorTree (x : Nat) : Nat → Nat → Bool
  | 0, i => x.testBit i
  | n+1, i => xorTree x n i ^^ xorTree x n (i + 2^n)

private theorem stages (x : Nat) (n : Nat) :
    let p := (List.range' 0 n).foldl (fun (p : MProd Nat Nat) _ =>
      ⟨p.fst + p.fst, p.snd ^^^ (p.snd >>> p.fst)⟩) ⟨1,x⟩
    p.fst = 2^n ∧ ∀ i, p.snd.testBit i = xorTree x n i := by
  induction n with
  | zero => simp [xorTree]
  | succ n ih =>
    dsimp only at *
    rw [← List.range'_append_1]
    simp [List.foldl_append, xorTree, Nat.pow_succ, Nat.mul_two, Nat.testBit_xor,
      Nat.testBit_shiftRight, ih.1, ih.2, Nat.add_comm]

theorem redTree (w x : Nat) : reduction w x = (xorTree x (w.log2+1) 0).toNat := by
  have h := (stages x (w.log2+1)).2 0
  have fold (r : Std.Legacy.Range) : treeFold r x =
      (((List.range' r.start r.size r.step).foldl (fun (p : MProd Nat Nat) _ =>
        ⟨p.fst + p.fst, p.snd ^^^ (p.snd >>> p.fst)⟩) ⟨1,x⟩).snd.testBit 0).toNat := by
    simp [treeFold, -Nat.testBit_zero]
  rw [reduction, fold, show Std.Legacy.Range.size [:w.log2 + 1] = w.log2 + 1 by
    change (w.log2 + 1 - 0 + 1 - 1) / 1 = _
    omega]
  exact congrArg Bool.toNat h

def signedValue (w x : Nat) : Int :=
  if x.testBit (w-1) then (x:Int) - ((2^w : Nat) : Int) else x

theorem orderInt (w x y : Nat) (hx : x < 2^w) (hy : y < 2^w) :
    compareSigned w x y (decide (x < y)) = decide (signedValue w x < signedValue w y) ∧
    compareSigned w x y (decide (x ≤ y)) = decide (signedValue w x ≤ signedValue w y) := by
  unfold compareSigned signedValue
  cases x.testBit (w-1) <;> cases y.testBit (w-1) <;> simp [-Int.natCast_pow] <;> omega

-- Multiplying by this mask puts a copy at every k-bit boundary.
def lanePattern (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => lanePattern k n * 2^k + 1

private theorem geometric (k n : Nat) : (2^k - 1) * lanePattern k n + 1 = 2^(k*n) := by
  induction n with
  | zero => simp [lanePattern]
  | succ n ih =>
    rw [lanePattern, Nat.mul_succ k n, Nat.pow_add, ← ih, Nat.mul_add, Nat.add_mul,
      ← Nat.mul_assoc, Nat.one_mul, Nat.mul_one]
    have h := Nat.two_pow_pos k
    omega

theorem replicateStep (k n x : Nat) (hk : 0 < k) :
    x * ((2^(k*(n+1)) - 1) / (2^k - 1)) =
      ((x * ((2^(k*n) - 1) / (2^k - 1))) <<< k) + x := by
  have h : 0 < 2^k - 1 := by
    have := Nat.one_lt_two_pow (Nat.ne_of_gt hk)
    omega
  simp only [← geometric, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ h,
    Nat.shiftLeft_eq, Nat.mul_assoc]
  rw [lanePattern, Nat.mul_add, Nat.mul_one]

theorem order (w x y : Nat) (same : Bool) :
    (compareSigned w x y same).toNat = signedLT x y w same := by
  unfold compareSigned signedLT
  cases x.testBit (w-1) <;> cases y.testBit (w-1) <;> simp

theorem lsb (x : Nat) : (x.testBit 0).toNat = x % 2 := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem reduce (w x : Nat) : reduction w x = parity x w := by
  let fold (r : Std.Legacy.Range) := Id.run do
    let mut v := x
    let mut shift := 1
    for _ in r do
      v := v ^^^ (v >>> shift)
      shift := shift * 2
    return v % 2
  have same (r : Std.Legacy.Range) : treeFold r x = fold r := by
    simp [treeFold, fold, Nat.mul_two, -Nat.testBit_zero, lsb]
  exact same [:w.log2 + 1]

theorem primitive (ws v : Array Nat) (o : Node) :
    (expr ws o).eval v = CIRCTSSA.denote ws v o := by
  obtain ⟨k,w,a,b,c⟩ := o
  cases k <;> simp [expr, offset, Expr.eval, Binary.eval, denote, mask, slice,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.not_lt, ← ite_not (v[b]! < w), order, reduce]
  all_goals first | rfl | split <;> simp_all [Nat.add_comm]

def Binary.render (op : Binary) (x y : String) : String :=
  let inf := fun op => "(" ++ x ++ " " ++ op ++ " " ++ y ++ ")"
  let signed := fun op => "($signed(" ++ x ++ ") " ++ op ++ " $signed(" ++ y ++ "))"
  match op with
  | .band => inf "&"
  | .bor => inf "|"
  | .bxor => inf "^"
  | .add _ => inf "+"
  | .sub _ => inf "-"
  | .mul _ => inf "*"
  | .shl _ => inf "<<"
  | .shr _ => inf ">>"
  | .ashr _ => "$unsigned($signed(" ++ x ++ ") >>> " ++ y ++ ")"
  | .eq => inf "=="
  | .ne => inf "!="
  | .lt => inf "<"
  | .le => inf "<="
  | .slt _ => signed "<"
  | .sle _ => signed "<="

-- A large initialized bank can exceed a lexer token limit. Emit its
-- nonzero high chunk first and keep every lower lane exactly 4096 bits.
def literal (w n : Nat) : String := Id.run do
  let chunks := n.log2 / 4096
  if chunks = 0 then return toString w ++ "'d" ++ toString n
  let start := chunks * 4096
  let mut out := "{" ++ toString (w - start) ++ "'d" ++ toString (n >>> start)
  for i in [:chunks] do
    let lane := mask 4096 (n >>> ((chunks-1-i)*4096))
    out := out ++ ", 4096'd" ++ toString lane
  return out ++ "}"

-- All references are unsigned packed identifiers. The assignment width
-- equals the result width. Every decimal value is explicitly sized.
def Expr.render (e : Expr) (ref : Nat → String) : String :=
  match e with
  | .wire id => ref id
  | .lit w n => literal w n
  | .bin op x y => op.render (x.render ref) (y.render ref)
  | .cond test yes no =>
    "(" ++ test.render ref ++ " ? " ++ yes.render ref ++ " : " ++ no.render ref ++ ")"
  | .cat x y _ => "{" ++ x.render ref ++ ", " ++ y.render ref ++ "}"
  | .copies w k x => "{" ++ toString (w/k) ++ "{" ++ x.render ref ++ "}}"
  | .part id base w => ref id ++ "[" ++ base.render ref ++ " +: " ++ toString w ++ "]"
  | .redXor _ x => "(^" ++ x.render ref ++ ")"
  | .wideMul w x y => "(" ++ toString w ++ "'(" ++ x.render ref ++ ") * " ++ y.render ref ++ ")"
  | .wideShl w x y => "(" ++ toString w ++ "'(" ++ x.render ref ++ ") << " ++ y.render ref ++ ")"

end CIRCTSSA.SV
