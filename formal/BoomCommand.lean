import BoomWriters

/- Source operands of the private SRAM write commands. Each constructor
   carries its original SystemVerilog expression and a proof that its
   evaluation agrees with the indicated cone for every valuation of the
   design. Only named parent nets terminate the descent. All occurrences
   in a bank use the same net map, including aliases in replicated rows. -/
namespace CIRCTSSA.Command
open Private Private.Ports
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 20000000

abbrev Names := String → Nat
def nets (d : Design) (f : Nat → Nat) (ρ : Names) : MemorySource.Nets :=
  fun s => Row.word d f (ρ s)

def sized (d : Design) (i n : Nat) := decide (i < d.limit ∧ d.named.width i = n)
-- Check the packed opcode fields directly. Re-decoding its tag guards
-- this shortcut even for noncanonical or unknown node kinds.
def node (d : Design) (i : Nat) (o : Node) :=
  Writers.gate d i (code o.tag) o.width o.a o.b o.c &&
    decide ((Writers.decode ⟨code o.tag,0,0,0,0⟩).tag = o.tag)
abbrev a (d : Design) (i : Nat) := (d.named.node i).a
abbrev b (d : Design) (i : Nat) := (d.named.node i).b
abbrev c (d : Design) (i : Nat) := (d.named.node i).c

theorem bound {d : Design} (ok : d.Checked) (f : Nat → Nat) {i n : Nat}
    (h : sized d i n = true) : Row.word d f i < 2^n :=
  let ⟨lo,w⟩ := of_decide_eq_true h
  Row.size ok f i n lo w

theorem gate {d : Design} (f : Nat → Nat) {i : Nat} {o : Node} (h : node d i o = true) :
    Row.word d f i = denote d.graph.widths (Row.values d f) o :=
  by
    simp only [node,Bool.and_eq_true,decide_eq_true_eq] at h
    have e := Writers.gateSound h.1
    have eq : Writers.decode ⟨code o.tag,o.width,o.a,o.b,o.c⟩ = o := by
      cases o
      exact congrArg (fun k => Node.mk k _ _ _ _) h.2
    rw [eq] at e
    exact PipeLink.value e f

structure Term where
  expr : MemorySource.Expr
  check : Design → Names → Nat → Bool
  sound : ∀ {d : Design}, d.Checked → ∀ (f : Nat → Nat) (ρ : Names) (i : Nat),
    check d ρ i = true → expr.eval (nets d f ρ) = Row.word d f i

def net (s : String) (w : Nat) : Term where
  expr := MemorySource.net s w
  check d ρ i := sized d i w && ρ s == i
  sound := by
    intro d ok f ρ i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    change Row.word d f (ρ s) % 2^w = _
    rw [h.2,Nat.mod_eq_of_lt (bound ok f h.1)]

-- A constant carries a value, not a predecessor index. In particular
-- the 145-bit tie-off in the reference A queue exceeds the graph size.
def lit (w v : Nat) : Term where
  expr := MemorySource.lit w v
  check d _ i := decide (d.base ≤ i ∧ i < d.limit ∧ d.named.node i = ⟨.constant,w,v,0,0⟩)
  sound := by
    intro d _ f _ i h
    obtain ⟨lo,hi,op⟩ := of_decide_eq_true h
    unfold Row.word
    rw [Row.wire _ i lo hi,op]
    rfl

def part (x : Term) (hi lo : Nat) : Term where
  expr := MemorySource.part x.expr hi lo
  check d ρ i := node d i ⟨.extract,hi-lo+1,a d i,lo,0⟩ && x.check d ρ (a d i)
  sound := by
    intro d ok f ρ i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨p,q⟩ := h
    change (x.expr.eval _ >>> lo) % 2^(hi-lo+1) = _
    rw [x.sound ok f ρ _ q,Nat.shiftRight_eq_div_pow]
    exact (gate f p).symm

def bit (x : Term) (j : Nat) : Term where
  expr := MemorySource.bit x.expr j
  check := (part x j j).check
  sound := by
    intro d ok f ρ i h
    have e := (part x j j).sound ok f ρ i h
    simp only [part,MemorySource.part,Nat.sub_self] at e
    exact e

def parens (x : Term) : Term := {x with expr := MemorySource.parens x.expr}

def complement (x : Term) : Term where
  expr := MemorySource.complement x.expr
  check d ρ i :=
    node d i ⟨.xor,x.expr.width,a d i,b d i,0⟩ && x.check d ρ (a d i) &&
    node d (b d i) ⟨.constant,x.expr.width,2^x.expr.width-1,0,0⟩
  sound := by
    intro d ok f ρ i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨p,q⟩,r⟩ := h
    have z : Row.word d f (b d i) = 2^x.expr.width-1 := gate f r
    change (2^x.expr.width-1) ^^^ x.expr.eval _ = _
    rw [x.sound ok f ρ _ q,← z,Nat.xor_comm]
    exact (gate f p).symm

def anyBit (x : Term) : Term where
  expr := MemorySource.anyBit x.expr
  check d ρ i := node d i ⟨.ne,1,a d i,b d i,x.expr.width⟩ &&
    x.check d ρ (a d i) && node d (b d i) ⟨.constant,x.expr.width,0,0,0⟩
  sound := by
    intro d ok f ρ i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨p,q⟩,r⟩ := h
    have z : Row.word d f (b d i) = 0 := gate f r
    have e : Row.word d f i = (Row.word d f (a d i) != Row.word d f (b d i)).toNat := gate f p
    simp only [MemorySource.anyBit]
    rw [x.sound ok f ρ _ q,e,z]
    cases hv : Row.word d f (a d i) <;> simp

def mux (g : Nat) (x y z : Term) : Term where
  expr := MemorySource.mux g x.expr y.expr z.expr
  check d ρ i := node d i ⟨.mux,max y.expr.width z.expr.width,a d i,b d i,c d i⟩ &&
    x.check d ρ (a d i) && y.check d ρ (b d i) && z.check d ρ (c d i)
  sound := by
    intro d ok f ρ i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨p,q⟩,r⟩,s⟩ := h
    have e : Row.word d f i = Row.mux (Row.word d f (a d i)) (Row.word d f (b d i))
        (Row.word d f (c d i)) := gate f p
    simp [MemorySource.mux, x.sound ok f ρ _ q,y.sound ok f ρ _ r,z.sound ok f ρ _ s,e,Row.mux]

def both (op : Kind) (fn : Nat → Nat → Nat) (str : BoomSRAM.Bytes) (x y : Term)
    (spec : ∀ (v : Array Nat) (ws : Array Nat) (j k w : Nat),
      fn v[j]! v[k]! % 2^w = denote ws v ⟨op,w,j,k,0⟩ % 2^w) : Term where
  expr := MemorySource.combine str fn x.expr y.expr
  check d ρ i := let w := max x.expr.width y.expr.width
                 sized d i w && node d i ⟨op,w,a d i,b d i,0⟩ &&
                 x.check d ρ (a d i) && y.check d ρ (b d i)
  sound := by
    intro d ok f ρ i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨p,q⟩,r⟩,s⟩ := h
    change fn (x.expr.eval _) (y.expr.eval _) % _ = _
    rw [x.sound ok f ρ _ r,y.sound ok f ρ _ s]
    exact (spec (Row.values d f) d.graph.widths _ _ _).trans
      (by rw [← gate f q,Nat.mod_eq_of_lt (bound ok f p)])

def disj (g : Nat) (x y : Term) :=
  both .or (· ||| ·) (BoomSRAM.join [MemorySource.blank g,"| "]) x y (by intros; rfl)
def conj (x y : Term) := both .and (· &&& ·) " & " x y (by intros; rfl)
def plus (x y : Term) := both .add (· + ·) " + " x y (by intros; exact (Nat.mod_mod _ _).symm)

-- The PTW supplies the reduction XOR of 44 bits. Expand the six balanced
-- stages at bit zero. The high twenty leaves are zero by the operand bound.
theorem low (n : Nat) : n % 2 = (n.testBit 0).toNat := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl

theorem oneXor (x y : Bool) : x.toNat ^^^ y.toNat = (x ^^ y).toNat := by
  cases x <;> cases y <;> rfl

theorem parity44 (x : Nat) (hx : x < 2^44) :
    (List.range 44).foldl (fun v j => v ^^^ ((x >>> j) % 2)) 0 = CIRCTSSA.parity x 44 := by
  have top (j : Nat) (h : 44 ≤ j) : x.testBit j = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))
  simp only [CIRCTSSA.parity, show Nat.log2 44 = 5 by decide +kernel,
    Std.Legacy.Range.forIn_eq_forIn_range',
    show List.range' 0 (Std.Legacy.Range.size [:5+1]) 1 = [0,1,2,3,4,5] by decide +kernel,
    List.forIn_cons, List.forIn_nil, pure_bind]
  let y := fun z s : Nat => z ^^^ (z >>> s)
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,
      30,31,32,33,34,35,36,37,38,39,40,41,42,43] : List Nat).foldl
        (fun v j => v ^^^ ((x >>> j) % 2)) 0 = y (y (y (y (y (y x 1) 2) 4) 8) 16) 32 % 2
  simp only [List.foldl_cons,List.foldl_nil,Nat.zero_xor,low,y,Nat.testBit_xor,
    Nat.testBit_shiftRight,oneXor,Nat.reduceAdd,Bool.xor_assoc]
  simp (disch := decide) only [top,Bool.xor_false]

def parity (x : Term) : Term where
  expr := MemorySource.parity x.expr
  check d ρ i := node d i ⟨.parity,1,a d i,0,0⟩ && x.check d ρ (a d i) &&
    sized d (a d i) 44 && x.expr.width == 44
  sound := by
    intro d ok f ρ i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨p,q⟩,r⟩,s⟩ := h
    have e : Row.word d f i = CIRCTSSA.parity (Row.word d f (a d i))
        d.graph.widths[a d i]! := gate f p
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true r
    simp only [MemorySource.parity, s, x.sound ok f ρ _ q, e, Ports.width _ _ _ h₁ h₂]
    exact parity44 _ (bound ok f r)

def copyCount (n w : Nat) := (List.range n).foldl (fun v _ => v * 2^w + 1) 0

theorem copies (v w : Nat) (hv : v < 2^w) (xs : List Nat) (k : Nat) :
    xs.foldl (fun x _ => (x <<< w) ||| v) (v*k) =
      v * xs.foldl (fun x _ => x * 2^w + 1) k := by
  induction xs generalizing k with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons,List.foldl_cons,← Nat.shiftLeft_add_eq_or_of_lt hv,Nat.shiftLeft_eq]
    rw [show v*k*2^w + v = v*(k*2^w + 1) by rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]]
    exact ih _

def rep (d : Design) (i n w : Nat) :=
  node d i ⟨.replicate,n*w,a d i,w,0⟩ && sized d (a d i) w &&
  copyCount n w == (2^(n*w)-1)/(2^w-1)

theorem repeated {d : Design} (ok : d.Checked) (f : Nat → Nat) {i n w : Nat}
    (h : rep d i n w = true) :
    (List.range n).foldl (fun x _ => (x <<< w) ||| Row.word d f (a d i)) 0 = Row.word d f i := by
  simp only [rep,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨p,q⟩,r⟩ := h
  have z := copies _ _ (bound ok f q) (List.range n) 0
  rw [Nat.mul_zero] at z
  rw [z,show (List.range n).foldl (fun v _ => v * 2^w + 1) 0 = _ from r]
  exact (gate f p).symm

def repeatBits (n : Nat) (x : Term) : Term where
  expr := MemorySource.repeatBits n x.expr
  check d ρ i := rep d i n x.expr.width && x.check d ρ (a d i)
  sound := by
    intro d ok f ρ i h
    simp only [Bool.and_eq_true] at h
    simp only [MemorySource.repeatBits, x.sound ok f ρ _ h.2]
    exact repeated ok f h.1

-- The printer uses a flat list. Lowering may have formed a left spine
-- of concatenations or a single repeated word shared by many aliases.
def append (x y : Term) : Term where
  expr := ⟨"",x.expr.width+y.expr.width,
    fun f => (x.expr.eval f <<< y.expr.width) ||| y.expr.eval f,""⟩
  check d ρ i := node d i ⟨.concat,x.expr.width+y.expr.width,a d i,b d i,y.expr.width⟩ &&
    x.check d ρ (a d i) && y.check d ρ (b d i)
  sound := by
    intro d ok f ρ i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨p,q⟩,r⟩ := h
    dsimp only
    rw [x.sound ok f ρ _ q,y.sound ok f ρ _ r,Nat.shiftLeft_eq]
    exact (gate f p).symm

theorem spine (xs : List Term) (x : Term) (f : MemorySource.Nets) :
    (xs.foldl append x).expr.eval f =
      xs.foldl (fun z t => (z <<< t.expr.width) ||| t.expr.eval f) (x.expr.eval f) := by
  induction xs generalizing x with
  | nil => rfl
  | cons u us ih => exact ih (append x u)

theorem aliases {d : Design} (ok : d.Checked) (f : Nat → Nat) (ρ : Names) (i w : Nat)
    (xs : List Term) (h : xs.all (fun t => t.expr.width == w && t.check d ρ i) = true)
    (z : Nat) :
    xs.foldl (fun v t => (v <<< t.expr.width) ||| t.expr.eval (nets d f ρ)) z =
    (List.range xs.length).foldl (fun v _ => (v <<< w) ||| Row.word d f i) z := by
  suffices ∀ (js : List Nat), js.length = xs.length →
      xs.foldl (fun v t => (v <<< t.expr.width) ||| t.expr.eval (nets d f ρ)) z =
      js.foldl (fun v _ => (v <<< w) ||| Row.word d f i) z from
    this _ List.length_range
  induction xs generalizing z with
  | nil => intro js eq; cases js <;> simp_all
  | cons x xs ih =>
    intro js eq
    cases js with
    | nil => contradiction
    | cons j js =>
      simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
      rw [List.foldl_cons,List.foldl_cons,h.1.1,x.sound ok f ρ _ h.1.2]
      exact ih h.2 _ _ (Nat.succ.inj eq)

def cat (g : Nat) (xs : List Term) : Term where
  expr := MemorySource.cat g (xs.map Term.expr)
  check d ρ i := match xs with
    | [] => false
    | x::rest => (rest.foldl append x).check d ρ i ||
      (rep d i xs.length x.expr.width &&
        xs.all fun t => t.expr.width == x.expr.width && t.check d ρ (a d i))
  sound := by
    intro d ok f ρ i h
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [Bool.or_eq_true,Bool.and_eq_true] at h
      simp only [MemorySource.cat,List.foldl_map]
      rcases h with h | ⟨hr,hx⟩
      · rw [List.foldl_cons,Nat.zero_shiftLeft,Nat.zero_or,← spine]
        exact (xs.foldl append x).sound ok f ρ i h
      · rw [aliases ok f ρ _ _ _ hx]
        exact repeated ok f hr

end
end CIRCTSSA.Command
