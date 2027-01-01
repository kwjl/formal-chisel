import RTLReset

/- Prove reset convergence of a closed controller with nonzero arbitration
   masks, CLINT compare registers and AXI attributes. Feedback to reset
   tiles and the cache write packet may vary during reset. The independent
   tile and RAM proofs show why neither can affect the next observation. -/
namespace FabricReset
open RTLReplay RTLReset

def pack (widths : Array Nat) (read : Nat → Nat) : Array Nat :=
  widths.mapIdx fun i width => (BitVec.ofNat width (read i)).toNat

theorem fitsPack (widths : Array Nat) (read : Nat → Nat) :
    Admissible widths (pack widths read) := by
  refine ⟨by simp [pack], ?_⟩
  intro i hi
  simp only [pack, getElem!_def, Array.getElem?_mapIdx, hi, Option.map_some, Option.getD_some]
  have lt := (BitVec.ofNat 1 (read i)).isLt
  omega

def drive (reset : Nat) (pin : BitVec 1) (other : Nat → Nat) (i : Nat) :=
  if i = reset then pin.toNat else other i

def clock (p : Program) (q : Array Nat) (reset : Nat) (pin : BitVec 1) (u : Nat → Nat) :=
  step p (pack p.state (fun j => q.getD j 0)) (pack p.inputs (drive reset pin u))

def visible (ports : Array Nat) (result : Array Nat × Array Nat) :=
  (ports.map (result.1[·]!), result.2)

def settled (v : Array Cell) := (v.map value).all Option.isSome

def check (p : Program) (reset : Nat) (ports : Array Nat) : Bool :=
  let result := analyze p (fresh p.state) ((fresh p.inputs).setIfInBounds reset .one)
  p.inputs[reset]? == some 1 && settled (ports.map (result.1[·]!)) && settled result.2

theorem same {v : Array Cell} {a b : Array Nat} (ha : Related v a) (hb : Related v b)
    (ok : settled v = true) : a = b := by
  have h : v.map value = ((v.map value).map (fun x => x.getD 0)).map some := by
    generalize hv : v.map value = w
    unfold settled at ok
    rw [hv] at ok
    apply Array.ext (by simp)
    intro i hi _
    have e := Array.all_eq_true.mp ok i hi
    simp only [Array.getElem_map]
    cases hx : w[i] <;> simp_all
  exact (unique ha h).trans (unique hb h).symm

theorem converges (p : Program) (reset : Nat) (ports : Array Nat)
    (ok : check p reset ports = true) (a b : Array Nat) (x y : Nat → Nat) :
    visible ports (clock p a reset 1 x) = visible ports (clock p b reset 1 y) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  have witnesses (q : Array Nat) (u : Nat → Nat) :=
    analyze_ok p (fresh_ok (fitsPack p.state (fun j => q.getD j 0)))
      (drive_ok (reset := reset) (fitsPack p.inputs (drive reset 1 u))
        (by simp [pack, Array.getElem?_mapIdx, ok.1.1, drive]))
  exact Prod.ext (same ((witnesses a x).1.read ports) ((witnesses b y).1.read ports) ok.1.2)
    (same (witnesses a x).2 (witnesses b y).2 ok.2)

end FabricReset

namespace FabricReset.Cert
open RTLReplay RTLReset

/- The certificate is random-access. A kernel check of a single operation
   only reduces its fields and its operand fields. In particular, it
   never needs to normalize the entire prefix of the replay before each
   lookup. Use primitive Nat operations here so the kernel can evaluate
   them directly. A page holds 256 rows. Wide constants use sparse pages
   indexed by the original absolute wire number. -/
inductive Pages where
  | leaf (val : Nat)
  | node (split : Nat) (left right : Pages)

-- Direct structural recursion avoids the auxiliary course-of-values
-- tree when the kernel evaluates each lookup. Executable replay uses
-- a structurally equal implementation which evaluates only one child.
noncomputable def Pages.get (index : Nat) (p : Pages) : Nat :=
  Pages.rec (motive := fun _ => Nat) (fun v => v)
    (fun split _ _ l r => bif Nat.ble index split then l else r) p

def Pages.lookup (index : Nat) : Pages → Nat
  | .leaf val => val
  | .node s a b => bif Nat.ble index s then a.lookup index else b.lookup index

@[csimp] theorem Pages.get_eq_lookup : @Pages.get = @Pages.lookup := by
  funext index p
  induction p with
  | leaf v => rfl
  | node s a b ha hb =>
    change (bif Nat.ble index s then a.get index else b.get index) = _
    rw [ha, hb, Pages.lookup]

def Pages.read (p : Pages) (width index : Nat) : Nat :=
  Nat.land (Nat.shiftRight (p.get index) (Nat.mul (Nat.mod index 256) width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

structure Packed where
  ops : Pages
  widths : Pages
  constants : Pages
  cells : Pages
  extras : Pages
  outputs : Pages

def Packed.width (p : Packed) (i : Nat) := p.widths.read 19 i
def Packed.op (p : Packed) (i : Nat) : Op :=
  let row := p.ops.read 56 i
  let a := Nat.land (Nat.shiftRight row 34) 131071
  let k := Nat.shiftRight row 51
  ⟨bif Nat.beq k 31 then 0 else k, p.width i,
   bif Nat.beq k 31 then p.constants.get i else a,
   Nat.land (Nat.shiftRight row 17) 131071, Nat.land row 131071⟩

-- Validate widths and topology against the same op and width lookups
-- used to construct the executable Program. Treat every forward
-- reference as width zero, as in the decimal replay decoder.
def validOp (width : Nat → Nat) (i : Nat) (op : Op) : Bool :=
  let ⟨k,w,a,b,c⟩ := op
  let x := bif Nat.ble (Nat.add a 1) i then width a else 0
  let y := bif Nat.ble (Nat.add b 1) i then width b else 0
  let z := bif Nat.ble (Nat.add c 1) i then width c else 0
  Nat.ble 1 w && match k with
  | 0 => Nat.ble (Nat.add a 1) (Nat.shiftLeft 1 w)
  | 1 | 2 | 3 | 4 | 5 | 6 => Nat.beq x w && Nat.beq y w
  | 7 | 8 | 9 => Nat.beq x w && Nat.ble 1 y
  | 10 => Nat.ble 1 x && Nat.ble 1 y && Nat.beq (Nat.add x y) w && Nat.beq y c
  | 11 => Nat.beq x 1 && Nat.beq y w && Nat.beq z w
  | 12 => Nat.ble (Nat.add b w) x
  | 13 => Nat.beq x b && Nat.ble 1 b && Nat.beq (Nat.mod w b) 0
  | 14 | 15 | 16 | 17 | 18 | 19 => Nat.beq x c && Nat.beq y c && Nat.ble 1 c && Nat.beq w 1
  | 20 => Nat.ble 1 x && Nat.beq w 1
  | 21 => Nat.ble 1 x && Nat.beq (Nat.mod x w) 0 && Nat.ble 1 y
  | 22 => Nat.beq x w && Nat.ble 1 y && Nat.ble 1 z && Nat.beq (Nat.mod w z) 0
  | 23 => Nat.beq x w
  | _ => false

def Packed.valid (p : Packed) (i : Nat) : Bool := validOp p.width i (p.op i)

def allAux (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | size + 1 => f (Nat.add start size) && allAux f start size
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def Packed.cell (p : Packed) (i : Nat) : Cell :=
  match p.cells.read 3 i with
  | 0 => .any
  | 1 => .bit
  | 2 => .zero
  | 3 => .one
  | 4 => .wide (p.op i).a
  | _ => .wide (p.extras.get i)

-- The equation is definitionally the existing transfer function
-- specialized to a lookup function. At.run below verifies that reduction.
def transferAt (v : Nat → Cell) (o : Op) : Cell :=
  match o.kind with
  | 0 => known o.a
  | 1 => conjoin (v o.a) (v o.b)
  | 2 => disjoin (v o.a) (v o.b)
  | 3 => exclusive (v o.a) (v o.b)
  | 10 => if v o.a = Cell.zero ∧ v o.b = Cell.zero then Cell.zero else Cell.any
  | 11 => mux (v o.a) (v o.b) (v o.c)
  | 12 => if o.width = 1 then Cell.bit else Cell.any
  | 13 => if v o.a = Cell.zero then Cell.zero else Cell.any
  | 14 | 15 | 16 | 17 => Cell.bit
  | _ => Cell.any

def Packed.testOp (p : Packed) (i : Nat) : Bool :=
  p.valid i && decide (transferAt (fun j => if j < i then p.cell j else .any) (p.op i) = p.cell i)

-- Each kernel theorem checks a small consecutive block. splice requires
-- exactly matching endpoints, so no gap can hide an unchecked operation.
def Slice (f : Nat → Bool) (a b : Nat) := ∀ j, a ≤ j → j < b → f j = true

theorem slice {f : Nat → Bool} {a n : Nat} (h : allAux f a n = true) : Slice f a (a + n) := by
  induction n with
  | zero => intro i hi hj; omega
  | succ n ih =>
    simp only [allAux, Bool.and_eq_true] at h
    intro i h₁ h₂
    by_cases eq : i = a + n
    · exact eq.symm ▸ h.1
    · exact ih h.2 i h₁ (by omega)

theorem splice {f : Nat → Bool} {a b c : Nat} (x : Slice f a b) (y : Slice f b c) :
    Slice f a c := by
  intro i hi hj
  by_cases h : i < b
  · exact x i hi h
  · exact y i (by omega) hj

theorem allAux_ok {f : Nat → Bool} {a n : Nat} (h : Slice f a (a + n)) : allAux f a n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allAux, Bool.and_eq_true]
    exact ⟨h (a + n) (by omega) (by omega), ih (fun i h₁ h₂ => h i h₁ (by omega))⟩

structure Source where
  table : Packed
  ins : Array Nat
  outs : Array Nat
  regs : Nat
  count : Nat
  reset : Nat
  ports : Array Nat

namespace Source
def base (s : Source) := s.ins.size + s.regs
def limit (s : Source) := s.base + s.count
def result (s : Source) (i : Nat) := s.table.outputs.read 17 i

def replay (s : Source) : Program :=
  ⟨s.ins, s.outs, Array.ofFn (n := s.regs) fun i => s.table.width (s.ins.size + i.val),
   Array.ofFn (n := s.count) fun i => s.table.op (s.base + i.val),
   Array.ofFn (n := s.outs.size + s.regs) fun i => s.result i.val,
   Array.ofFn (n := s.limit) fun i => s.table.width i.val⟩

def initial (s : Source) (i : Nat) : Cell :=
  if i = s.reset then .one else if s.table.width i = 1 then .bit else .any

def inputOK (s : Source) (i : Nat) :=
  let w := s.table.width i
  w != 0 && (if i < s.ins.size then s.ins[i]! == w else true) &&
    decide (s.table.cell i = s.initial i)

def known (s : Source) (i : Nat) := (value (s.table.cell (s.result i))).isSome

def resultOK (s : Source) (i : Nat) :=
  let w := s.table.width (s.result i)
  s.result i < s.limit && w != 0 &&
    (if i < s.outs.size then s.outs[i]! == w else
      w == s.table.width (s.ins.size + (i - s.outs.size)) && s.known i)

def portOK (s : Source) (i : Nat) := s.ports[i]! < s.outs.size && s.known s.ports[i]!

def valid (s : Source) :=
  s.ins[s.reset]? == some 1 &&
  allAux s.inputOK 0 s.base &&
  allAux s.table.testOp s.base s.count &&
  allAux s.resultOK 0 (s.outs.size + s.regs) &&
  allAux s.portOK 0 s.ports.size

def decode (s : Source) : Option Program := if s.valid then some s.replay else none

theorem certify {s : Source}
    (reset : s.ins[s.reset]? = some 1)
    (inp : Slice s.inputOK 0 s.base)
    (chk : Slice s.table.testOp s.base s.limit)
    (out : Slice s.resultOK 0 (s.outs.size + s.regs))
    (port : Slice s.portOK 0 s.ports.size) :
    s.valid = true := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨reset, allAux_ok ?_⟩, allAux_ok chk⟩, allAux_ok ?_⟩, allAux_ok ?_⟩
  · simpa using inp
  · simpa using out
  · simpa using port

-- Pointwise invariant for an actual prefix of the abstract interpreter.
-- The table supplied by the generator is only a witness for this equality.
def At (s : Source) (n : Nat) (v : Array Cell) :=
  v.size = n ∧ ∀ i, i < n → v[i]! = s.table.cell i

theorem At.full {s : Source} {n : Nat} {v : Array Cell} (h : At s n v) :
    (fun j => v[j]!) = (fun j => if j < n then s.table.cell j else .any) := by
  funext j
  split
  · exact h.2 j ‹_›
  · rw [getElem!_def, Array.getElem?_eq_none (by rw [h.1]; omega)]
    rfl

theorem At.push {s : Source} {n : Nat} {v : Array Cell} (h : At s n v)
    {c : Cell} (he : c = s.table.cell n) : At s (n + 1) (v.push c) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i hi
  by_cases eq : i = n
  · simp only [getElem!_def, Array.getElem?_push, h.1, eq, ↓reduceIte, he]
  · simpa only [getElem!_def, Array.getElem?_push, h.1, if_neg eq] using h.2 i (by omega)

theorem At.run {s : Source} {v : Array Cell} (h : At s s.base v)
    (valid : Slice s.table.testOp s.base s.limit) :
    At s s.limit (s.replay.ops.foldl (fun v op => v.push (transfer v op)) v) := by
  have ct : s.replay.ops.size = s.count := by simp [replay]
  unfold limit
  rw [← ct]
  refine Array.foldl_induction (fun i v => At s (s.base + i) v) h ?_
  intro i b ih
  have localOK := valid (s.base + i.val) (by omega) (by unfold limit; omega)
  simp only [Packed.testOp, Bool.and_eq_true, decide_eq_true_eq] at localOK
  rw [← ih.full] at localOK
  have wire : s.replay.ops[i] = s.table.op (s.base + i.val) := by
    change s.replay.ops[i.val] = _
    simp [replay]
  rw [wire]
  exact ih.push localOK.2

theorem init_at {s : Source}
    (pin : s.ins[s.reset]? = some 1) (ok : Slice s.inputOK 0 s.base) :
    At s s.base (((fresh s.replay.inputs).setIfInBounds s.reset .one) ++ fresh s.replay.state) := by
  have hr : s.reset < s.ins.size := (Array.getElem?_eq_some_iff.mp pin).choose
  refine ⟨by simp [fresh, replay, base], ?_⟩
  intro i hi
  have he := ok i (Nat.zero_le _) hi
  simp only [inputOK, Bool.and_eq_true, decide_eq_true_eq] at he
  rw [he.2]
  simp only [replay, initial, fresh, getElem!_def, Array.getElem?_append, Array.size_setIfInBounds,
    Array.size_map, Array.getElem?_setIfInBounds, Array.getElem?_map, Array.getElem?_ofFn]
  by_cases h : i < s.ins.size
  · by_cases r : i = s.reset
    · subst i
      simp [hr]
    · have eq := he.1.2
      simp only [h, ↓reduceIte, beq_iff_eq, getElem!_pos s.ins i h] at eq
      simp [h, r, Ne.symm r, eq]
  · unfold base at hi
    have ok : i - s.ins.size < s.regs := by omega
    have ne : i ≠ s.reset := by omega
    simp [h, ok, ne, show s.ins.size + (i - s.ins.size) = i by omega]

def pins (s : Source) (v : Array Cell) := s.replay.results.map (v[·]!)

theorem pin {s : Source} {v : Array Cell} (state : At s s.limit v)
    (ok : Slice s.resultOK 0 (s.outs.size + s.regs)) (i : Nat)
    (hi : i < s.outs.size + s.regs) :
    (s.pins v)[i]? = some (s.table.cell (s.result i)) := by
  have row := ok i (Nat.zero_le _) hi
  simp only [resultOK, Bool.and_eq_true, decide_eq_true_eq] at row
  simp only [pins, replay, Array.getElem?_map, Array.getElem?_ofFn, hi, ↓reduceDIte, Option.map_some]
  rw [state.2 _ row.1.1]

theorem known_all {a : Array Cell} (h : ∀ i, i < a.size → (value a[i]!).isSome = true) :
    settled a = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have lt : i < a.size := by simpa using hi
  simpa only [Array.getElem_map, getElem!_pos a i lt] using h i lt

-- Lift the full pointwise invariant to the ordinary FabricReset.check
-- used in the two-state step theorem above.
theorem sound {s : Source} (valid : s.valid = true) : check s.replay s.reset s.ports = true := by
  simp only [Source.valid, Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨rst, init⟩, ops⟩, outs⟩, ports⟩ := valid
  have i := slice init
  have o := slice outs
  have p := slice ports
  simp only [Nat.zero_add] at i o p
  have final := (init_at rst i).run (slice ops)
  let v := (Array.foldl (fun v op => v.push (transfer v op))
    (((fresh s.replay.inputs).setIfInBounds s.reset .one) ++ fresh s.replay.state) s.replay.ops)
  have exactAt := pin (v := v) final o
  have sz : (s.pins v).size = s.outs.size + s.regs := by simp [pins, replay]
  rw [check, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨rst, ?_⟩, ?_⟩
  · change settled (s.ports.map (((s.pins v).extract 0 s.outs.size)[·]!)) = true
    apply known_all
    intro i hi
    have lt : i < s.ports.size := by simpa using hi
    have e := p i (Nat.zero_le _) lt
    simp only [portOK, Bool.and_eq_true, decide_eq_true_eq, getElem!_pos s.ports i lt] at e
    rw [getElem!_pos _ i hi, Array.getElem_map, getElem!_def, Array.getElem?_extract, sz]
    simp only [Nat.min_eq_left (Nat.le_add_right _ _), Nat.sub_zero, e.1, ↓reduceIte,
      Nat.zero_add, exactAt _ (Nat.lt_of_lt_of_le e.1 (Nat.le_add_right _ _))]
    exact e.2
  · change settled ((s.pins v).extract s.outs.size (s.pins v).size) = true
    apply known_all
    intro i hi
    simp only [Array.size_extract, Nat.min_self, sz] at hi
    have lt : s.outs.size + i < s.outs.size + s.regs := by omega
    have e := o _ (Nat.zero_le _) lt
    simp only [resultOK, Bool.and_eq_true, if_neg (show ¬s.outs.size + i < s.outs.size by omega)] at e
    rw [getElem!_def, Array.getElem?_extract, sz, Nat.min_self, if_pos hi, exactAt _ lt]
    exact e.2.2

theorem accepted {s : Source} (h : s.valid = true) :
    (s.decode.isSome && (s.decode.getD default).state.size == s.regs &&
    (s.decode.getD default).ops.size == s.count &&
    check (s.decode.getD default) s.reset s.ports) = true := by
  rw [decode, if_pos h]
  have state : s.replay.state.size = s.regs := by simp [replay]
  have count : s.replay.ops.size = s.count := by simp [replay]
  simp only [Option.isSome_some, Option.getD_some, state, count, beq_self_eq_true, Bool.true_and, sound h]

end Source

-- Independent importer regression. Compare the generated literal to
-- the existing decimal decoder at every coordinate. This is run by
-- elaboration, independently of the kernel certificate below.
def sameReplay (s : Source) (registers code : String) : Bool :=
  match RTLReplay.decode s.ins s.outs registers code with
  | none => false
  | some p => Id.run do
    let q := s.replay
    if p.widths != q.widths || p.state != q.state || p.results != q.results ||
       p.ops.size != q.ops.size then return false
    for a in p.ops, b in q.ops do
      if a.kind != b.kind || a.width != b.width || a.a != b.a || a.b != b.b ||
         a.c != b.c then return false
    return true

end FabricReset.Cert
