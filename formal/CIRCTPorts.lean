import CIRCTTrace

/- Bind shallow symbolic output expressions to the actual instruction list.
   A Holds proof is valid at every stage after the defining operation.
   The caller never supplies internal wire values or register equations. -/
namespace CIRCTSSA.Private.Ports
open Design
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {d : Design} {f : Nat → Nat} {i a b c n w : Nat}

def start (d : Design) (f : Nat → Nat) :=
  Array.ofFn (n := d.base) fun i => (BitVec.ofNat (d.named.width i.val) (f i.val)).toNat

def regs (d : Design) (f : Nat → Nat) := (start d f).extract d.inputs.size d.base
def pins (d : Design) (f : Nat → Nat) := (start d f).extract 0 d.inputs.size

def stage (d : Design) (f : Nat → Nat) (n : Nat) :=
  (d.graph.body.take n).foldl (fun v o => v.push (denote d.graph.widths v o)) (start d f)

theorem length_stage (d : Design) (f : Nat → Nat) (n : Nat) (hn : n ≤ d.count) :
    (stage d f n).size = d.base + n := by
  have h (l : List Node) (init : Array Nat) :
      (l.foldl (fun v o => v.push (denote d.graph.widths v o)) init).size =
      init.size + l.length := by
    induction l generalizing init with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons, ih, Array.size_push, List.length_cons]; omega
  simp only [stage, h, start, Array.size_ofFn, List.length_take]
  rw [show d.graph.body.length = d.count by simp [graph], Nat.min_eq_left hn]

theorem push (d : Design) (f : Nat → Nat) (n : Nat) (hn : n < d.count) :
    stage d f (n+1) = (stage d f n).push
        (denote d.graph.widths (stage d f n) (d.named.node (d.base+n))) := by
  have h : n < d.graph.body.length := by simpa [graph] using hn
  simp only [stage, List.take_succ_eq_append_getElem h, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  simp [graph]

def Holds (d : Design) (f : Nat → Nat) (i : Nat) (x : BitVec w) : Prop :=
  ∀ n, n ≤ d.count → i < d.base + n → (stage d f n)[i]! = x.toNat

theorem persist {x : BitVec w} (h : i < d.base + n)
    (eq : (stage d f n)[i]! = x.toNat) (k : Nat) (hk : k ≤ d.count) (lo : n ≤ k) :
    (stage d f k)[i]! = x.toNat := by
  induction lo with
  | refl => exact eq
  | @step k le ih =>
    rw [push d f k hk]
    have ne : i ≠ (stage d f k).size := by rw [length_stage d f k (Nat.le_of_lt hk)]; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.add_le_add_left le _))
    simpa only [getElem!_def, Array.getElem?_push, if_neg ne] using ih (by omega)

theorem initial (d : Design) (f : Nat → Nat) (i w : Nat) (lo : i < d.base)
    (width : d.named.width i = w) : Holds d f i (BitVec.ofNat w (f i)) := by
  apply fun n hn _ => persist (n := 0) (by omega) _ n hn (Nat.zero_le _)
  simp [stage, start, getElem!_def, Array.getElem?_ofFn, lo, width]

theorem gate {x : BitVec w} {o : Node} (lo : d.base ≤ i) (hi : i < d.limit)
    (op : d.named.node i = o)
    (eval : denote d.graph.widths (stage d f (i - d.base)) o = x.toNat) :
    Holds d f i x := by
  have lt : i - d.base < d.count := by unfold limit at hi; omega
  intro k hk hk'
  apply persist (n := i - d.base + 1) (by omega) _ k hk (by omega)
  rw [push _ _ _ lt]
  simp only [getElem!_def, Array.getElem?_push, length_stage _ _ _ (Nat.le_of_lt lt),
    Nat.add_sub_of_le lo, if_true, Option.getD_some, op, eval]

theorem read {x : BitVec w} (h : Holds d f a x) (lo : d.base ≤ i) (hi : i < d.limit)
    (lt : a < i) : (stage d f (i - d.base))[a]! = x.toNat := by
  unfold limit at hi
  exact h _ (by omega) (by omega)

theorem result {x : BitVec w} (h : Holds d f a x)
    (ok : a < d.limit) (n : Nat) (hn : n < d.outputs.size) (pin : d.named.pin n = a) :
    (run d.graph (regs d f) (pins d f)).1[n]! = x.toNat := by
  have rejoin : pins d f ++ regs d f = start d f := by
    unfold pins regs
    rw [Array.extract_append_extract]
    simp [base, start]
  have bound : n < d.graph.yields.length := by simp [graph, total]; omega
  have last := h d.count (Nat.le_refl _) ok
  unfold stage at last
  rw [List.take_of_length_le (by simp [graph])] at last
  have hy : d.graph.yields[n] = a := by simp [graph, pin]
  have short : n < min d.graph.outputs.size d.graph.yields.length := Nat.lt_min.mpr ⟨hn,bound⟩
  simpa only [run, rejoin, getElem!_def, Array.getElem?_extract, List.size_toArray,
    List.length_map, Nat.sub_zero, if_pos short, Nat.zero_add, List.getElem?_toArray,
    List.getElem?_map, getElem?_pos d.graph.yields n bound, hy, Option.map_some, Option.getD_some]
    using last


open BitVec

theorem back (x : BitVec 1) : ofBool (x.getLsbD 0) = x := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i
  cases i with
  | zero => simp
  | succ i => rw [getLsbD_of_ge _ _ (by omega), getLsbD_of_ge _ _ (by omega)]; simp

variable {v ws : Array Nat}

theorem bit (x : BitVec 1) (h : v[a]! = x.toNat) :
    v[a]! = (ofBool (x.getLsbD 0)).toNat := by rw [back, h]

theorem logicalAnd (x y : Bool)
    (hx : v[a]! = (ofBool x).toNat) (hy : v[b]! = (ofBool y).toNat) :
    denote ws v ⟨.and,1,a,b,0⟩ = (ofBool (x && y)).toNat := by
  simp only [denote, hx, hy]; cases x <;> cases y <;> rfl

theorem logicalOr (x y : Bool)
    (hx : v[a]! = (ofBool x).toNat) (hy : v[b]! = (ofBool y).toNat) :
    denote ws v ⟨.or,1,a,b,0⟩ = (ofBool (x || y)).toNat := by
  simp only [denote, hx, hy]; cases x <;> cases y <;> rfl

theorem logicalXor (x y : Bool)
    (hx : v[a]! = (ofBool x).toNat) (hy : v[b]! = (ofBool y).toNat) :
    denote ws v ⟨.xor,1,a,b,0⟩ = (ofBool (x ^^ y)).toNat := by
  simp only [denote, hx, hy]; cases x <;> cases y <;> rfl

theorem equal (x y : BitVec w) (hx : v[a]! = x.toNat) (hy : v[b]! = y.toNat) :
    denote ws v ⟨.eq,1,a,b,w⟩ = (ofBool (x == y)).toNat := by
  simp only [denote, hx, hy, toNat_ofBool]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp [BitVec.toNat_eq])

theorem select (s : Bool) (x y : BitVec w) (hs : v[a]! = (ofBool s).toNat)
    (hx : v[b]! = x.toNat) (hy : v[c]! = y.toNat) :
    denote ws v ⟨.mux,w,a,b,c⟩ = (bif s then x else y).toNat := by
  simp only [denote, hs, hx, hy]; cases s <;> rfl

theorem part (x : BitVec n) (hx : v[a]! = x.toNat) :
    denote ws v ⟨.extract,w,a,b,0⟩ = (x.extractLsb' b w).toNat := by
  simp [denote, hx, slice, extractLsb', Nat.shiftRight_eq_div_pow]

theorem partBit (x : BitVec n) (hx : v[a]! = x.toNat) :
    denote ws v ⟨.extract,1,a,b,0⟩ = (ofBool (x.getLsbD b)).toNat := by
  rw [part x hx, ← back (x.extractLsb' b 1)]
  simp

theorem subtract (x y : BitVec w) (hx : v[a]! = x.toNat) (hy : v[b]! = y.toNat) :
    denote ws v ⟨.sub,w,a,b,0⟩ = (x - y).toNat := by
  simp only [denote, hx, hy, toNat_sub]
  have := x.isLt
  have := y.isLt
  split
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem append (x : BitVec w) (y : BitVec n) (hx : v[a]! = x.toNat) (hy : v[b]! = y.toNat) :
    denote ws v ⟨.concat,w+n,a,b,n⟩ = (x ++ y).toNat := by
  simp [denote, hx, hy, Nat.shiftLeft_eq]

theorem shift (x : BitVec w) (y : BitVec n) (hx : v[a]! = x.toNat) (hy : v[b]! = y.toNat) :
    denote ws v ⟨.shru,w,a,b,0⟩ = (x >>> y).toNat := by
  simp only [denote, hx, hy, ushiftRight_eq']
  split
  · simp [Nat.shiftRight_eq_div_pow]
  · rw [ushiftRight_eq_zero (by omega)]; rfl

theorem rows (x : BitVec (w+w)) (y : BitVec 1) (hx : v[a]! = x.toNat) (hy : v[b]! = y.toNat)
    (pos : 0 < w) (size : ws[a]! = w+w) :
    denote ws v ⟨.arrayGet,w,a,b,0⟩ =
      (bif y == BitVec.ofNat 1 1 then x.extractLsb' w w else x.extractLsb' 0 w).toNat := by
  simp only [denote, hx, hy, size]
  rw [← back y]
  cases y.getLsbD 0 <;>
    simp [BitVec.ofBool, slice, extractLsb', Nat.shiftRight_eq_div_pow, pos, Nat.ne_of_gt pos]

theorem width (d : Design) (i w : Nat) (hi : i < d.limit) (h : d.named.width i = w) :
    d.graph.widths[i]! = w := by simp [graph, getElem!_def, Array.getElem?_ofFn, hi, h]

def observed (d : Design) (f : Nat → Nat) :=
  (run d.graph (regs d f) (pins d f)).1.toList

theorem size (d : Design) (f : Nat → Nat) : (observed d f).length = d.outputs.size := by
  simp [observed, run, graph, total]

theorem first {x : BitVec w} {tail : List Nat} (h : Holds d f a x)
    (ok : a < d.limit) (n : Nat) (hn : n < d.outputs.size) (pin : d.named.pin n = a)
    (rest : (observed d f).drop (n+1) = tail) :
    (observed d f).drop n = x.toNat :: tail := by
  rw [List.drop_eq_getElem_cons (by rw [size]; exact hn), rest]
  have e := result h ok n hn pin
  have len : n < (run d.graph (regs d f) (pins d f)).1.size := by
    simpa [observed] using (show n < (observed d f).length by rwa [size])
  rw [getElem!_pos (run d.graph (regs d f) (pins d f)).1 n len] at e
  exact congrArg (· :: tail) e

theorem last (d : Design) (f : Nat → Nat) :
    (observed d f).drop d.outputs.size = [] :=
  List.drop_eq_nil_of_le (Nat.le_of_eq (size d f))

end CIRCTSSA.Private.Ports
