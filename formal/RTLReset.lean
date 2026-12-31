import RTLReplay

/- A reset analyzer for the full replay graph. The one-bit case is useful
   for gate-level enables. Wide datapaths can remain unknown all the way
   to a clearing mux. A transfer without a precision rule takes the top
   element, so it can never justify a constant output. -/
namespace RTLReset
open RTLReplay

inductive Cell where
  | any | bit | zero | one
  deriving Inhabited, DecidableEq, BEq, Repr

open Cell

def Covers : Cell → Nat → Prop
  | .any, _ => True
  | .bit, x => x ≤ 1
  | .zero, x => x = 0
  | .one, x => x = 1

def known : Nat → Cell
  | 0 => zero
  | 1 => one
  | _ => any

def merge : Cell → Cell → Cell
  | .any, _ | _, .any => any
  | .zero, .zero => zero
  | .one, .one => one
  | _, _ => bit

def conjoin : Cell → Cell → Cell
  | .zero, _ | _, .zero => zero
  | .one, .one => one
  | .any, .any => any
  | _, _ => bit

def disjoin : Cell → Cell → Cell
  | .any, _ | _, .any => any
  | .one, _ | _, .one => one
  | .zero, .zero => zero
  | _, _ => bit

def exclusive : Cell → Cell → Cell
  | .any, _ | _, .any => any
  | .one, .one | .zero, .zero => zero
  | .one, .zero | .zero, .one => one
  | _, _ => bit

private theorem known_ok (n : Nat) : Covers (known n) n := by
  unfold known
  split <;> simp [Covers]

private theorem merge_ok {a b : Cell} {x y : Nat} (h : Covers a x) (j : Covers b y) :
    Covers (merge a b) x ∧ Covers (merge a b) y := by
  cases a <;> cases b <;> simp_all [Covers, merge]

private theorem and_ok {a b : Cell} {x y : Nat} (h : Covers a x) (j : Covers b y) :
    Covers (conjoin a b) (x &&& y) := by
  have l := Nat.and_le_left (n := x) (m := y)
  have r := Nat.and_le_right (n := x) (m := y)
  cases a <;> cases b <;> simp_all [Covers, conjoin] <;> omega

private theorem or_xor_ok {a b : Cell} {x y : Nat} (h : Covers a x) (j : Covers b y) :
    Covers (disjoin a b) (x ||| y) ∧ Covers (exclusive a b) (x ^^^ y) := by
  cases a <;> cases b <;> simp_all [Covers, disjoin, exclusive]
  all_goals
    have hx : x = 0 ∨ x = 1 := by omega
    have hy : y = 0 ∨ y = 1 := by omega
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

def mux : Cell → Cell → Cell → Cell
  | .zero, _, b => b
  | .one, a, _ => a
  | _, a, b => merge a b

private theorem mux_ok {c a b : Cell} {z x y : Nat}
    (hc : Covers c z) (h : Covers a x) (j : Covers b y) :
    Covers (mux c a b) (if z == 0 then y else x) := by
  have both := merge_ok h j
  cases c
  · split <;> first | exact both.2 | exact both.1
  · split <;> first | exact both.2 | exact both.1
  · change z = 0 at hc
    simpa [hc, mux] using j
  · change z = 1 at hc
    simpa [hc, mux] using h

def transfer (v : Array Cell) (o : Op) : Cell :=
  match o.kind with
  | 0 => known o.a
  | 1 => conjoin v[o.a]! v[o.b]!
  | 2 => disjoin v[o.a]! v[o.b]!
  | 3 => exclusive v[o.a]! v[o.b]!
  | 10 => if v[o.a]! = zero ∧ v[o.b]! = zero then zero else any
  | 11 => mux v[o.a]! v[o.b]! v[o.c]!
  | 12 => if o.width = 1 then bit else any
  | 13 => if v[o.a]! = zero then zero else any
  | 14 | 15 | 16 | 17 => bit
  | _ => any

def Related (v : Array Cell) (s : Array Nat) : Prop :=
  v.size = s.size ∧ ∀ i : Nat, Covers v[i]! s[i]!

theorem transfer_ok {v : Array Cell} {s : Array Nat} (h : Related v s)
    (ws : Array Nat) (o : Op) : Covers (transfer v o) (eval ws s o) := by
  obtain ⟨k,w,a,b,c⟩ := o
  have ha := h.2 a
  have hb := h.2 b
  unfold transfer
  dsimp only
  split
  · exact known_ok _
  · exact and_ok ha hb
  · exact (or_xor_ok ha hb).1
  · exact (or_xor_ok ha hb).2
  · split
    · rename_i he
      rw [he.1] at ha
      rw [he.2] at hb
      change s[a]! = 0 at ha
      change s[b]! = 0 at hb
      change (s[a]! <<< c ||| s[b]!) = 0
      simp [ha, hb]
    · trivial
  · exact mux_ok ha hb (h.2 c)
  · split
    · subst w
      exact Nat.and_le_right (n := s[a]! >>> b) (m := 1)
    · trivial
  · split
    · rename_i he
      rw [he] at ha
      change s[a]! = 0 at ha
      change s[a]! * ((2^w - 1) / (2^b - 1)) = 0
      rw [ha, Nat.zero_mul]
    · trivial
  · exact Bool.toNat_le (s[a]! == s[b]!)
  · exact Bool.toNat_le (s[a]! != s[b]!)
  · exact Bool.toNat_le (decide (s[a]! < s[b]!))
  · exact Bool.toNat_le (decide (s[a]! ≤ s[b]!))
  · trivial

theorem Related.push {v : Array Cell} {s : Array Nat} (h : Related v s)
    {a : Cell} {x : Nat} (he : Covers a x) : Related (v.push a) (s.push x) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i
  by_cases same : i = s.size
  · simp only [getElem!_def, Array.getElem?_push, h.1, same, ↓reduceIte, he]
  · simpa only [getElem!_def, Array.getElem?_push, h.1, if_neg same] using h.2 i

theorem Related.append {a b : Array Cell} {x y : Array Nat}
    (h : Related a x) (j : Related b y) : Related (a ++ b) (x ++ y) := by
  refine ⟨by simp [h.1, j.1], ?_⟩
  intro i
  by_cases left : i < x.size
  · simpa only [getElem!_def, Array.getElem?_append, h.1, if_pos left] using h.2 i
  · simpa only [getElem!_def, Array.getElem?_append, h.1, if_neg left] using j.2 (i - x.size)

theorem Related.fold {v : Array Cell} {s : Array Nat} (h : Related v s)
    (ws : Array Nat) (ops : Array Op) :
    Related (ops.foldl (fun acc op => acc.push (transfer acc op)) v)
      (ops.foldl (fun acc op => acc.push (eval ws acc op)) s) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  induction ops.toList generalizing v s with
  | nil => exact h
  | cons op ops ih => exact ih (h.push (transfer_ok h ws op))

theorem Related.read {v : Array Cell} {s : Array Nat} (h : Related v s)
    (ids : Array Nat) : Related (ids.map (v[·]!)) (ids.map (s[·]!)) := by
  refine ⟨by simp, ?_⟩
  intro i
  simp only [getElem!_def, Array.getElem?_map]
  cases ids[i]? with
  | none => trivial
  | some j => simpa only [getElem!_def, Option.map_some] using h.2 j

theorem Related.extracted {v : Array Cell} {s : Array Nat} (h : Related v s)
    (start stop : Nat) : Related (v.extract start stop) (s.extract start stop) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i
  simp only [getElem!_def, Array.getElem?_extract, h.1]
  by_cases hi : i < min stop s.size - start
  · simpa only [getElem!_def, if_pos hi] using h.2 (start + i)
  · simp only [if_neg hi]
    trivial

def analyze (p : Program) (s u : Array Cell) : Array Cell × Array Cell :=
  let wires := p.ops.foldl (fun v op => v.push (transfer v op)) (u ++ s)
  let pins := p.results.map (wires[·]!)
  (pins.extract 0 p.outputs.size, pins.extract p.outputs.size pins.size)

theorem analyze_ok {v w : Array Cell} {s u : Array Nat} (p : Program)
    (h : Related v s) (j : Related w u) :
    Related (analyze p v w).1 (step p s u).1 ∧
    Related (analyze p v w).2 (step p s u).2 := by
  have all := (((j.append h).fold p.widths p.ops).read p.results)
  have a := all.extracted 0 p.outputs.size
  have b := all.extracted p.outputs.size p.results.size
  simpa [analyze, step] using And.intro a b

-- Constrain the lengths and one-bit fields only. In particular, all
-- memory words and all wider registers may contain arbitrary naturals.
def Admissible (widths data : Array Nat) : Prop :=
  widths.size = data.size ∧ ∀ i : Nat, widths[i]? = some 1 → data[i]! ≤ 1

def fresh (widths : Array Nat) := widths.map fun w => if w = 1 then bit else any

theorem fresh_ok {widths data : Array Nat} (h : Admissible widths data) :
    Related (fresh widths) data := by
  refine ⟨by simp [fresh, h.1], ?_⟩
  intro i
  rw [getElem!_def, fresh, Array.getElem?_map]
  cases e : widths[i]? with
  | none => trivial
  | some w =>
    by_cases oneBit : w = 1
    · subst w
      exact h.2 i e
    · simp only [Option.map_some, if_neg oneBit]
      trivial

theorem drive_ok {widths data : Array Nat} {reset : Nat} (h : Admissible widths data)
    (pin : data[reset]? = some 1) :
    Related ((fresh widths).setIfInBounds reset one) data := by
  have base := fresh_ok h
  refine ⟨by simp [base.1], ?_⟩
  intro i
  rw [getElem!_def, Array.getElem?_setIfInBounds]
  by_cases hi : reset = i
  · subst i
    have valid : reset < (fresh widths).size := by
      rw [base.1]
      exact (Array.getElem?_eq_some_iff.mp pin).choose
    simp only [valid, ↓reduceIte]
    rw [getElem!_def, pin]
    rfl
  · rw [if_neg hi]
    simpa only [getElem!_def] using base.2 i

def value : Cell → Option Nat
  | zero => some 0
  | one => some 1
  | _ => none

theorem unique {v : Array Cell} {s target : Array Nat}
    (h : Related v s) (precise : v.map value = target.map some) : s = target := by
  have sz : v.size = target.size := by simpa using congrArg Array.size precise
  apply Array.ext (h.1.symm.trans sz)
  intro i hs ht
  have hv : i < v.size := by omega
  have pin := h.2 i
  rw [getElem!_pos v i hv, getElem!_pos s i hs] at pin
  have msg := congrArg (fun a => a[i]?) precise
  simp only [Array.getElem?_map, Array.getElem?_eq_getElem hv,
    Array.getElem?_eq_getElem ht, Option.map_some, Option.some.injEq] at msg
  cases kinds : v[i] <;> simp [kinds, Covers, value] at pin msg <;> omega

def expected (p : Program) (start : Nat) : Array Nat × Array Nat :=
  (Array.replicate p.outputs.size 0, (Array.replicate p.state.size 0).setIfInBounds start 1)

def check (p : Program) (reset start : Nat) : Bool :=
  let result := analyze p (fresh p.state) ((fresh p.inputs).setIfInBounds reset one)
  let target := expected p start
  p.inputs[reset]? == some 1 && p.state[start]? == some 1 &&
  result.1.map value == target.1.map some && result.2.map value == target.2.map some

def Converges (p : Program) (reset start : Nat) : Prop :=
  p.inputs[reset]? = some 1 ∧ p.state[start]? = some 1 ∧
  ∀ s u, Admissible p.state s → Admissible p.inputs u → u[reset]? = some 1 →
    step p s u = expected p start

theorem check_ok (p : Program) (reset start : Nat) (h : check p reset start = true) :
    Converges p reset start := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, ?_⟩
  intro s u hs hu hi
  have both := analyze_ok p (fresh_ok hs) (drive_ok hu hi)
  exact Prod.ext (unique both.1 h.1.2) (unique both.2 h.2)

def certify (code : Option Program) (reset start : Nat) : Bool :=
  match code with
  | none => false
  | some p => check p reset start

theorem certified {code : Option Program} {reset start : Nat}
    (h : certify code reset start = true) :
    ∃ p, code = some p ∧ Converges p reset start := by
  cases code with
  | none => contradiction
  | some p => exact ⟨p, rfl, check_ok p reset start h⟩

-- Keep the final raw register array as well as all pins. This is a
-- deterministic iteration of step, with no projection on feedback.
def run (p : Program) (s : Array Nat) :
    List (Array Nat) → List (Array Nat) × Array Nat
  | [] => ([], s)
  | u :: us =>
    let edge := step p s u
    let suffix := run p edge.2 us
    (edge.1 :: suffix.1, suffix.2)

def ErasesPowerUp (p : Program) (reset : Nat) : Prop :=
  ∀ s t u v, Admissible p.state s → Admissible p.state t →
    Admissible p.inputs u → Admissible p.inputs v →
    u[reset]? = some 1 → v[reset]? = some 1 →
    ∀ us, run p s (u :: us) = run p t (v :: us)

theorem Converges.erases {p : Program} {reset start : Nat} (h : Converges p reset start) :
    ErasesPowerUp p reset := by
  intro s t u v hs ht hu hv iu iv us
  simp only [run, h.2.2 s u hs hu iu, h.2.2 t v ht hv iv]

-- Bind the register named in the exported interface to an in-range, wide
-- field. This makes the scratch CSR claim explicit in the generated theorem.
def shape (code : Option Program) (outputs regs scratch : Nat) : Bool :=
  match code with
  | none => false
  | some p => p.outputs.size == outputs && p.state.size == regs && p.state[scratch]? == some 64

def Scrubbed (p : Program) (reset outputs regs scratch : Nat) : Prop :=
  p.state.size = regs ∧ p.state[scratch]? = some 64 ∧
  ∀ s u, Admissible p.state s → Admissible p.inputs u → u[reset]? = some 1 →
    (step p s u).1 = Array.replicate outputs 0 ∧ (step p s u).2[scratch]? = some 0

theorem scratch_ok {code : Option Program} {p : Program} {reset start outputs regs scratch : Nat}
    (e : code = some p) (h : Converges p reset start)
    (sh : shape code outputs regs scratch = true) :
    Scrubbed p reset outputs regs scratch := by
  rw [e] at sh
  simp only [shape, Bool.and_eq_true, beq_iff_eq] at sh
  have valid := (Array.getElem?_eq_some_iff.mp sh.2).choose
  have ne : start ≠ scratch := by
    intro same
    subst start
    have i := h.2.1
    rw [sh.2] at i
    contradiction
  refine ⟨sh.1.2, sh.2, ?_⟩
  intro s u hs hu hi
  rw [h.2.2 s u hs hu hi]
  simp [expected, sh.1.1, ne, valid]
end RTLReset
