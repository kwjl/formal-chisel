import ClockReplay

/-! Relate accepted full-line A, C, D transfers to the actual DCache
write port. Histories are per source. Grant beats may be interleaved,
and installation may happen on the D edge or many cycles later. -/
namespace SailBridge.ClockFabric

inductive Kind where
  | acquire | releaseData | grant | install
  deriving DecidableEq, Repr

structure Beat where
  kind : Kind
  time : Nat
  source : Nat
  addr : Nat
  value : Nat := 0
  slot : Nat := 0
  deriving DecidableEq, Repr

abbrev History := List Beat

-- The heads of these lists are the newest observations.
def request (rev : History) (src : Nat) :=
  rev.find? (fun b => b.kind == .acquire && b.source == src)

def count (rev : History) (k : Kind) (a : Beat) :=
  (rev.filter fun b => b.kind == k && b.source == a.source && b.time > a.time).length

def lastWrite (rev : History) (addr : Nat) :=
  rev.find? (fun b => b.kind == .releaseData && b.addr == addr)

def prior (rev : History) (addr : Nat) (k : Kind) :=
  rev.find? (fun b => b.kind == k && b.addr == addr)

def dataLine (a : Nat) : Bool :=
  0x80001000 ≤ a && a < 0x80010000 && a % 64 == 0

def expected (rev : History) (addr : Nat) :=
  match lastWrite rev addr with
  | some w => w.value
  | none => 0

def sameSlot (rev : History) (k : Kind) (a t : Beat) :=
  rev.all fun b => b.kind != k || b.source != t.source || b.time ≤ a.time || b.slot == t.slot

def burst (rev : History) (a t : Beat) :=
  let n := count rev t.kind a
  n < 4 && t.time > a.time && t.addr == a.addr + 16*n && sameSlot rev t.kind a t

-- A source cannot be reallocated until *all* four writes. The unobserved
-- suffix may still contain writes at the last retirement of an interval.
def legal (rev : History) (b : Beat) : Bool :=
  match b.kind with
  | .acquire =>
    dataLine b.addr && (match request rev b.source with
    | none => true
    | some a => count rev .install a == 4)
  | .releaseData => true
  | .grant =>
    match request rev b.source with
    | none => false
    | some a => burst rev a b && b.value == expected rev b.addr
  | .install =>
    match request rev b.source, prior rev b.addr .grant with
    | some a, some g =>
      burst rev a b && g.source == b.source && a.time < g.time && g.time ≤ b.time &&
        g.value == b.value && b.value == expected rev b.addr
    | _, _ => false

-- The release channel has no beat number. A change of source or line
-- in a partial burst is rejected, and a new burst begins at beat zero.
structure Decoder where
  time : Nat := 24
  rev : History := []
  partialC : Option (Nat × Nat × Nat) := none

def parse (boom : Bool) (q : Decoder) (fields : List Nat) : Option Decoder := do
  let c::mask::xs := fields | none
  guard (c == q.time+1 && mask < 16)
  let mut rest := xs
  let mut rev := q.rev
  let mut partialC := q.partialC
  let sources := if boom then 4 else 1
  if mask.testBit 0 then
    let src::size::addr::more := rest | none
    guard (src < sources && size == 6)
    rev := {kind := .acquire, time := c, source := src, addr} :: rev
    rest := more
  if mask.testBit 1 then
    let src::size::addr::error::value::more := rest | none
    guard (src < 16 && size == 6 && dataLine addr && error == 0 && value < 2^128)
    let (id,line,n) := partialC.getD (src,addr,0)
    guard (id == src && line == addr)
    rev := {kind := .releaseData, time := c, source := src, addr := addr + 16*n, value} :: rev
    partialC := if n == 3 then none else some (id,line,n+1)
    rest := more
  if mask.testBit 2 then
    let src::sink::size::error::value::more := rest | none
    guard (src < sources && sink < 16 && size == 6 && error == 0 && value < 2^128)
    let a ← request rev src
    rev := {kind := .grant, time := c, source := src, addr := a.addr + 16*count rev .grant a,
            value, slot := sink} :: rev
    rest := more
  if mask.testBit 3 then
    let one::addr::row::way::wm::value::more := rest | none
    let src ← (List.range sources).find? (fun i => one == 2 ^ i)
    guard (addr < 2^40 && row < 4096 && addr / 64 % 64 == row / 64 &&
      wm == 3 && value < 2^128 && (List.range (if boom then 8 else 4)).any (fun i => way == 2 ^ i))
    rev := {kind := .install, time := c, source := src, addr := addr / 4096 * 4096 + row,
            value, slot := way} :: rev
    rest := more
  guard rest.isEmpty
  return ⟨c,rev,partialC⟩

def transfers (boom : Bool) (pins : String) : Option History := do
  let rows := (pins.splitOn "\n").filter (·.startsWith "T ")
  guard (!rows.isEmpty)
  let state ← rows.foldlM (fun q row => do
    parse boom q (← ((row.splitOn " ").drop 1).mapM String.toNat?)) {}
  return state.rev.reverse

-- Measure the decoded beats, including installs at addresses previously
-- written back in this interval. An empty traffic log cannot pass a test
-- expecting nonzero coverage, even when every local check is vacuous.
def coverage (boom : Bool) (pins : String) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let bs ← transfers boom pins
  let occurrences := fun k => (bs.filter (·.kind == k)).length
  let mut rev := []
  let mut dirty := 0
  for b in bs do
    if b.kind == .install && (lastWrite rev b.addr).isSome then dirty := dirty + 1
    rev := b :: rev
  return (occurrences .acquire, occurrences .releaseData, occurrences .grant,
          occurrences .install, dirty)

def checksFrom (rev : History) : History → Bool
  | [] => true
  | b::bs => legal rev b && checksFrom (b::rev) bs

theorem atBeat (pre : History) (b : Beat) (post rev : History)
    (ok : checksFrom rev (pre ++ b::post) = true) :
    legal (pre.reverse ++ rev) b = true := by
  induction pre generalizing rev with
  | nil => exact (Bool.and_eq_true_iff.mp ok).1
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ih _ (Bool.and_eq_true_iff.mp ok).2

def Origin (rev : History) (b : Beat) : Prop :=
  ∃ a g, request rev b.source = some a ∧ prior rev b.addr .grant = some g ∧
    burst rev a b = true ∧ g.source = b.source ∧ a.time < g.time ∧ g.time ≤ b.time ∧
    g.value = b.value ∧ b.value = expected rev b.addr

theorem installOrigin {rev : History} {b : Beat}
    (ok : legal rev b = true) (write : b.kind = .install) : Origin rev b := by
  simp only [legal,write] at ok
  split at ok
  · rename_i a g ha hg
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    exact ⟨a,g,ha,hg,ok.1.1.1.1.1,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩
  · contradiction

theorem grantOrigin {rev : History} {b : Beat}
    (ok : legal rev b = true) (grant : b.kind = .grant) :
    ∃ a, request rev b.source = some a ∧ burst rev a b = true ∧ b.value = expected rev b.addr := by
  simp only [legal,grant] at ok
  split at ok
  · contradiction
  · rename_i a ha
    exact ⟨a,ha,(Bool.and_eq_true_iff.mp ok).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2⟩

-- The active allocation is recoverable at any accepted grant or install.
theorem allocated {rev : History} {x a : Beat}
    (ok : legal rev x = true) (k : x.kind = .grant ∨ x.kind = .install)
    (active : request rev x.source = some a) :
    a.kind = .acquire ∧ a.source = x.source ∧ burst rev a x = true := by
  have info := List.find?_some active
  simp only [Bool.and_eq_true,beq_iff_eq] at info
  refine ⟨info.1,info.2,?_⟩
  rcases k with g|i
  · obtain ⟨_,ha,h,_⟩ := grantOrigin ok g
    rw [active] at ha
    cases ha
    exact h
  · obtain ⟨_,_,ha,_,h,_⟩ := installOrigin ok i
    rw [active] at ha
    cases ha
    exact h

-- No two transfers of the same kind in one source epoch can consume
-- the same sector. The intervening transfers and their count are arbitrary.
theorem distinct {rev mid : History} {a x y : Beat}
    (first : legal rev x = true) (later : legal (mid ++ x :: rev) y = true)
    (kind : x.kind = .grant ∨ x.kind = .install) (same : x.kind = y.kind)
    (one : request rev x.source = some a)
    (two : request (mid ++ x :: rev) y.source = some a) :
    x.addr < y.addr ∧ y.addr ≤ a.addr + 48 ∧ x.slot = y.slot := by
  obtain ⟨_,src,beginning⟩ := allocated first kind one
  obtain ⟨_,src',ending⟩ := allocated later (same ▸ kind) two
  simp only [burst,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at beginning ending
  have xt := beginning.1.1.2
  have bigger : count rev x.kind a < count (mid ++ x::rev) y.kind a := by
    simp [count,List.filter_append,same,src,xt] <;> omega
  have slot := List.all_eq_true.mp ending.2 x (List.mem_append_right _ (.head _))
  have id : x.source = y.source := src.symm.trans src'
  have eq : x.slot = y.slot := by
    simpa [same,id,Nat.not_le.mpr xt] using slot
  exact ⟨by omega,by omega,eq⟩

-- This conclusion holds for arbitrary intervening traffic, even if the
-- earlier release and current acquire used unrelated TileLink sources.
theorem latest {pre mid : History} {w b : Beat} {post : History}
    (ok : checksFrom [] (pre ++ w :: mid ++ b :: post) = true)
    (release : w.kind = .releaseData) (addr : w.addr = b.addr)
    (quiet : ∀ x ∈ mid, x.kind = .releaseData → x.addr ≠ b.addr)
    (kind : b.kind = .grant ∨ b.kind = .install) : b.value = w.value := by
  have h := atBeat _ _ _ _ ok
  rw [List.append_nil] at h
  have data : b.value = expected (pre ++ w::mid).reverse b.addr := by
    rcases kind with g|i
    · obtain ⟨_,_,_,val⟩ := grantOrigin h g
      exact val
    · obtain ⟨_,_,_,_,_,_,_,_,_,val⟩ := installOrigin h i
      exact val
  have absent : lastWrite mid.reverse b.addr = none := by
    simp only [lastWrite,List.find?_eq_none,List.mem_reverse,Bool.and_eq_true,beq_iff_eq]
    intro x mem pair
    exact quiet _ mem pair.1 pair.2
  unfold lastWrite at absent
  rw [data]
  simp [expected,lastWrite,List.find?_append,absent,release,addr]

end SailBridge.ClockFabric
