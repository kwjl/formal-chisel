import AtomPair

/-! Two independent, retiring CPU streams from one immutable program.
The order builder uses ranks and loop boundaries, never returned data.
No exact clock counts, poll counts or relative hart speeds are assumed. -/
namespace SailBridge.AtomTrace
open AtomOrder Memory
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def primary : Word := 0x80002000
def flag : Word := 0x80002040
def zero : RVWMO.RAM := fun _ => 0

structure CPU where
  clock : Nat := 0
  rank : Nat := 0
  arch : Sequence.Machine := Sequence.reset
  rev : List Event := []
  done : Bool := false

def insn (e : Event) : BitVec 32 :=
  match e.kind with
  | .lr => 0x1002b62f
  | .sc => 0x18b2b62f
  | .amo _ => 0x00b2b62f
  | .load => if e.addr == primary then 0x0002b603 else 0x00033603
  | .store => 0x00b33023

def memoryOp (w : BitVec 32) : Option Kind :=
  match w with
  | 0x1002b62f => some .lr
  | 0x18b2b62f => some .sc
  | 0x00b2b62f => some (.amo 0)
  | 0x0002b603 | 0x00033603 => some .load
  | 0x00b33023 => some .store
  | _ => none

-- Use the common architectural step for ALU and control instructions.
-- CSRR mhartid and FENCE rw,rw are the only extra non-memory words here.
def tick (image : Sequence.Image) (hart : Nat) (q : CPU) (row : String) : Option CPU := do
  let [t,r,p,w,d,v,ld,st,a,n,x] ← (row.splitOn " ").mapM String.toNat? | none
  guard (q.clock ≤ t && q.rank == r && w < 2^32 && d < 32 && v < 2^64 &&
    a < 2^64 && x < 2^64 && p == q.arch.pc.toNat)
  let u : RVFI.Event := ⟨r,q.arch.pc,BitVec.ofNat 32 w,BitVec.ofNat 5 d,BitVec.ofNat 64 v,
    0,0,0,0,0⟩
  guard (Sequence.lookup image u.pc == some u.insn)
  let next := { q with clock := t, rank := r+1, arch := Sequence.advance q.arch u }
  match memoryOp u.insn with
  | some k =>
    let e : Event := ⟨hart,r,t,BitVec.ofNat 64 a,3,k,BitVec.ofNat 64 x,u.value⟩
    let out := k != .store
    let inData := k != .load && k != .lr
    guard (u.insn == insn e && n == 3 && (e.addr == primary || e.addr == flag) &&
      (if k == .store then e.addr == flag else k == .load || e.addr == primary) &&
      e.addr == Sequence.x q.arch u && ld == out.toNat && st == inData.toNat &&
      (if out then d == 12 else d == 0 && v == 0) &&
      e.operand == (if inData then Sequence.y q.arch u else 0))
    return { next with rev := e :: q.rev }
  | none =>
    guard (ld == 0 && st == 0 && a == 0 && n == 0 && x == 0)
    if w == 0xf1402573 then
      guard (d == 10 && v == hart)
    else if w == 0x0330000f then
      guard (d == 0 && v == 0)
    else
      guard (Sequence.matchesEffect q.arch u (Sequence.effect q.arch u))
    return { next with done := w == 0x0000006f }

def cpu (image : Sequence.Image) (h : Nat) (s : String) :=
  (s.splitOn "\n").foldlM (tick image h) ({} : CPU)

def collect (image : Sequence.Image) (p q : String) : Option (List Event) := do
  let a ← cpu image 0 p
  let b ← cpu image 1 q
  guard (a.done && b.done && a.arch.pc == 0x80000054 && b.arch.pc == 0x8000007c)
  return a.rev.reverse ++ b.rev.reverse

-- Put all but the final poll on each side before the corresponding
-- flag store. Validate this candidate by the generic byte checker.
def poll (e : Event) := e.kind == .load && e.addr == flag

def phase (es : List Event) (e : Event) : Nat :=
  let again := poll e && es.any fun f => poll f && f.hart == e.hart && f.rank > e.rank
  if e.hart == 1 then
    if again then 0 else if poll e then 2 else 4
  else if again then 3
  else if e.rank ≤ 15 then 1 else 5

def cmp (es : List Event) (a b : Event) :=
  if phase es a != phase es b then decide (phase es a < phase es b)
  else decide (a.rank ≤ b.rank)

def global (es : List Event) := es.mergeSort (cmp es)

-- In this workload every SC reports precisely the outcome derived
-- from earlier events. This extra check excludes spurious failures.
def decisions (rev : List Event) : List Event → Bool
  | [] => true
  | e :: post =>
    (e.kind != .sc || e.result == (if held e rev then 0 else 1)) &&
      decisions (e :: rev) post

theorem status {es pre post : List Event} (ok : decisions [] es = true) {e}
    (cut : es = pre ++ e :: post) (sc : e.kind = .sc) :
    e.result = if held e pre.reverse then 0 else 1 := by
  have aux (xs ys : List Event) (h : decisions xs (ys ++ e :: post) = true) :
      e.result = if held e (ys.reverse ++ xs) then 0 else 1 := by
    induction ys generalizing xs with
    | nil => simpa [decisions,sc] using (Bool.and_eq_true_iff.mp h).1
    | cons a ys ih =>
      simpa using ih (a :: xs) (Bool.and_eq_true_iff.mp h).2
  subst es
  simpa using aux [] pre ok

def data (es : List Event) :=
  (es.filter fun e => e.addr == primary).map fun e => (e.hart,e.kind,e.operand,e.result)

def expected : List (Nat × Kind × Word × Word) :=
  [(0,.amo 0,1,0),(0,.lr,0,1),(0,.sc,5,0),(0,.lr,0,5),
    (1,.amo 0,2,5),(0,.sc,9,1),(0,.load,0,7)]

def verify (es : List Event) :=
  check Event.rank zero es && decisions [] es && decide (data es = expected) &&
    es.all fun e => e.size == 3 && (match e.kind with | .amo f => f == 0 | _ => true)

def audit (image : Sequence.Image) (p q : String) :=
  match collect image p q with
  | some es => verify (global es)
  | none => false

-- With rank as the fence epoch every pair is ordered. Consequently the
-- witness covers arbitrary choices of preserved same-hart edges.
theorem strict {es pre post : List Event} (ok : check Event.rank zero es = true) {e f}
    (splitAt : es = pre ++ e :: post) (mem : f ∈ post) (same : e.hart = f.hart) :
    e.rank < f.rank := by
  rcases order ok splitAt mem same with h|h
  · exact h
  · have := h.2.2.2
    exact False.elim (Nat.ne_of_lt h.1 this.symm)

theorem shared {es pre post : List Event} (ok : check Event.rank zero es = true) {e}
    (splitAt : es = pre ++ e :: post) : visible pre e post = pre.map effect := by
  have empty : RVWMO.Buffer.localWrites (sample e) (post.map effect) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
    simp only [effect,sample,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    rintro ⟨same,lt⟩
    exact Nat.lt_asymm lt (strict ok splitAt hf same.symm)
  unfold visible
  rw [empty,List.append_nil]

end SailBridge.AtomTrace
