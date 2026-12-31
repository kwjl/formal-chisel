import RTLReplay

/- Two-state semantics of the flat HW/Comb/Seq subset. The serialized
   graph is in definition order, with a register represented by a current
   input and a next result. Variadic operations are binary folds. Every
   array index counts from the low end of its packed representation.
   Parsing, hierarchy expansion and identifying the clock precede this IR. -/

namespace CIRCTSSA
open RTLReplay
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

inductive Kind where
  | constant | and | or | xor | add | sub | mul
  | shl | shru | shrs | concat | mux | extract | replicate
  | eq | ne | ult | ule | slt | sle | parity | arrayGet | arrayInject | bitcast
  | ugt | uge | sgt | sge
  | invalid (n : Nat)

-- Out-of-range tags are kept distinct so round-tripping is a theorem
-- even for malformed input. The controller width checker rejects them.
def code : Kind → Nat
  | .constant => 0 | .and => 1 | .or => 2 | .xor => 3 | .add => 4
  | .sub => 5 | .mul => 6 | .shl => 7 | .shru => 8 | .shrs => 9
  | .concat => 10 | .mux => 11 | .extract => 12 | .replicate => 13
  | .eq => 14 | .ne => 15 | .ult => 16 | .ule => 17 | .slt => 18 | .sle => 19
  | .parity => 20 | .arrayGet => 21 | .arrayInject => 22 | .bitcast => 23
  | .ugt => 16 | .uge => 17 | .sgt => 18 | .sge => 19
  | .invalid n => n + 24

def kind : Nat → Kind
  | 0 => .constant | 1 => .and | 2 => .or | 3 => .xor | 4 => .add
  | 5 => .sub | 6 => .mul | 7 => .shl | 8 => .shru | 9 => .shrs
  | 10 => .concat | 11 => .mux | 12 => .extract | 13 => .replicate
  | 14 => .eq | 15 => .ne | 16 => .ult | 17 => .ule | 18 => .slt | 19 => .sle
  | 20 => .parity | 21 => .arrayGet | 22 => .arrayInject | 23 => .bitcast
  | n + 24 => .invalid n

structure Node where
  tag : Kind
  width : Nat
  a : Nat
  b : Nat
  c : Nat

structure Graph where
  inputs : Array Nat
  outputs : Array Nat
  state : Array Nat
  body : List Node
  yields : List Nat
  widths : Array Nat

def encode (op : Node) : Op :=
  match op.tag with
  | .ugt | .uge | .sgt | .sge => ⟨code op.tag, op.width, op.b, op.a, op.c⟩
  | _ => ⟨code op.tag, op.width, op.a, op.b, op.c⟩

def lower (g : Graph) : Program :=
  ⟨g.inputs, g.outputs, g.state, (g.body.map encode).toArray, g.yields.toArray, g.widths⟩

def read (p : Program) : Graph :=
  ⟨p.inputs, p.outputs, p.state, p.ops.toList.map fun o =>
    ⟨kind o.kind, o.width, o.a, o.b, o.c⟩, p.results.toList, p.widths⟩

theorem tag_roundtrip (k w a b c : Nat) :
    encode ⟨kind k, w, a, b, c⟩ = ⟨k,w,a,b,c⟩ := by
  unfold kind
  split <;> rfl

theorem roundtrip (p : Program) : lower (read p) = p := by
  simp [read, lower, List.map_map, Function.comp_def, tag_roundtrip]

-- Model a hardware slice by division and reduction modulo its range.
def slice (x start len : Nat) := x / 2^start % 2^len

def parity (x w : Nat) : Nat := Id.run do
  let mut v := x
  let mut shift := 1
  for _ in [:w.log2 + 1] do
    v := v ^^^ (v >>> shift)
    shift := shift * 2
  return v % 2

def signedLT (x y width : Nat) (ordinary : Bool) :=
  let sx := x.testBit (width-1)
  let sy := y.testBit (width-1)
  if sx != sy then sx.toNat else ordinary.toNat

def denote (ws v : Array Nat) (op : Node) : Nat :=
  let ⟨k,w,a,b,c⟩ := op
  let x := v[a]!
  let y := v[b]!
  match k with
  | .constant => a
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .add => (x + y) % 2^w
  | .sub => if x < y then 2^w + x - y else x - y
  | .mul => (x * y) % 2^w
  | .shl => if y < w then (x * 2^y) % 2^w else 0
  | .shru => if y < w then x / 2^y else 0
  | .shrs =>
    let n := min w y
    if x.testBit (w-1) then (x / 2^n) ||| (2^w - 2^(w-n)) else x / 2^n
  | .concat => (x * 2^c) ||| y
  | .mux => if x = 0 then v[c]! else y
  | .extract => slice x b w
  | .replicate => x * ((2^w - 1) / (2^b - 1))
  | .eq => (x == y).toNat
  | .ne => (x != y).toNat
  | .ult => (decide (x < y)).toNat
  | .ule => (decide (x ≤ y)).toNat
  | .slt => signedLT x y c (decide (x < y))
  | .sle => signedLT x y c (decide (x ≤ y))
  | .ugt => (decide (x > y)).toNat
  | .uge => (decide (x ≥ y)).toNat
  | .sgt => signedLT y x c (decide (x > y))
  | .sge => signedLT y x c (decide (x ≥ y))
  | .parity => parity x ws[a]!
  | .arrayGet => if y*w < ws[a]! then slice x (y*w) w else 0
  | .arrayInject =>
    let bits := ws[c]!
    let pos := y*bits
    if pos < w then x ^^^ ((slice x pos bits ^^^ v[c]!) * 2^pos) else x
  | .bitcast => x
  | .invalid _ => 0

theorem primitive (ws v : Array Nat) (o : Node) :
    eval ws v (encode o) = denote ws v o := by
  obtain ⟨k,w,a,b,c⟩ := o
  cases k <;> first | rfl | skip
  all_goals
    simp [encode, code, eval, denote, slice, RTLReplay.narrow, RTLReplay.sign, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, Nat.not_lt, ← ite_not (v[a]! < v[b]!),
      ← ite_not (v[b]! < w), ← ite_not (v[b]! * w < ws[a]!),
      ← ite_not (v[b]! * ws[c]! < w)]
  split <;> rfl

def run (g : Graph) (s u : Array Nat) : Array Nat × Array Nat :=
  let wires := g.body.foldl (fun v o => v.push (denote g.widths v o)) (u ++ s)
  let ys := (g.yields.map (fun i => wires[i]!)).toArray
  (ys.extract 0 g.outputs.size, ys.extract g.outputs.size ys.size)

theorem schedule (ws : Array Nat) (xs : List Node) (v : Array Nat) :
    (xs.map encode).foldl (fun a o => a.push (eval ws a o)) v =
      xs.foldl (fun a o => a.push (denote ws a o)) v := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldl_cons, primitive, ih]

theorem compile (g : Graph) (s u : Array Nat) : step (lower g) s u = run g s u := by
  unfold step
  simp [lower, run, ← Array.foldl_toList, schedule]

def Realizes (p : Program) : Prop :=
  lower (read p) = p ∧ ∀ s u, step p s u = run (read p) s u

theorem correct (p : Program) : Realizes p :=
  ⟨roundtrip p, fun s u => (congrArg (fun v => step v s u) (roundtrip p).symm).trans
    (compile (read p) s u)⟩

end CIRCTSSA
