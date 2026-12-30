import Std

/-! Replay of the two-BOOM coherence litmus. The backing store is the
bench's synchronous command RAM, separate from the AXI device theorem. -/
namespace SailBridge.Competing

abbrev main := 0x80002000
abbrev aliasLine := 0x80003000
def watched (a : Nat) := a == main || a == aliasLine

structure Ticket where
  slot : Nat
  hart : Nat
  base : Nat

structure Read where
  slot : Nat
  addr : Nat
  value : Nat

structure Ledger where
  clock : Nat := 24
  live : List Ticket := []
  overlap : Bool := false
  dirty : List (Nat × Nat) := []
  memory : List (Nat × Nat) := []
  reads : List Read := []
  grants : List (Nat × Nat) := []
  primary : Nat := 0
  aliases : Nat := 0
  deliveries : Nat := 0
  remote : Nat := 0

def lookup (pairs : List (Nat × Nat)) (addr : Nat) :=
  ((pairs.lookup addr).getD 0)

def observe (q : Ledger) (row : String) : Option Ledger := do
  let tag :: fields := row.splitOn " " | none
  let args ← fields.mapM String.toNat?
  match tag, args with
  | "T", [t] =>
    guard (t == q.clock + 1)
    return { q with clock := t, live := [] }
  | "L", [j,h,a] =>
    guard (j < 8 && h < 2 && q.live.all (fun l => l.slot != j && l.base != a))
    let other := q.live.any (fun l => watched l.base && watched a && l.hart != h)
    return { q with live := ⟨j,h,a⟩ :: q.live, overlap := q.overlap || other }
  | "C", [h,a,v] =>
    guard (watched a)
    let n := if a == main then q.primary else q.aliases
    let addr := a + 16 * (n % 4)
    guard (h == n / 4 % 2 && v == (if n % 4 == 0 then n / 4 + 1 else 0))
    guard ((q.dirty.lookup addr).isNone)
    return { q with
      dirty := (addr,v) :: q.dirty
      primary := q.primary + (if a == main then 1 else 0)
      aliases := q.aliases + (if a == aliasLine then 1 else 0) }
  | "M", [j,a,mask,v] =>
    let base := a / 64 * 64
    guard (watched base && a % 16 == 0 && j < 8)
    if mask == 0 then
      guard (q.live.any (fun l => l.slot == j && l.base == base))
      guard (q.reads.all (fun r => r.slot != j || r.addr != a))
      guard ((q.dirty.lookup a).isNone && v == lookup q.memory a)
      return { q with reads := ⟨j,a,v⟩ :: q.reads }
    guard (mask == 65535 && q.dirty.lookup a == some v)
    return { q with memory := (a,v) :: q.memory, dirty := q.dirty.filter (·.1 != a) }
  | "D", [j,h,a,k,v] =>
    guard (q.live.any (fun l => l.slot == j && l.hart == h && l.base == a))
    if !watched a then return q
    let addr := a + 16 * k
    let matchesRead := fun r : Read => r.slot == j && r.addr == addr
    let some r := q.reads.find? matchesRead | none
    guard (k == lookup q.grants j && k < 4 && v == r.value && v == lookup q.memory addr)
    guard ((q.dirty.lookup addr).isNone)
    let remote := k == 0 && v > 0 && h == v % 2
    return { q with
      reads := q.reads.filter (fun r => !matchesRead r)
      grants := (j,(k+1)%4) :: q.grants
      deliveries := q.deliveries + 1
      remote := q.remote + (if remote then 1 else 0) }
  | _,_ => none

def replay (pins : String) := (pins.splitOn "\n").foldlM observe ({} : Ledger)

def check (pins : String) : Bool :=
  match replay pins with
  | none => false
  | some q => q.overlap && q.primary == 32 && q.aliases == 28 && q.dirty.isEmpty &&
    q.reads.isEmpty && q.remote >= 15 && q.deliveries >= 60 &&
    lookup q.memory main == 8 && lookup q.memory aliasLine == 7


def FromStore (history : List (Nat × Nat)) (addr value : Nat) :=
  (value = 0 ∧ ∀ p ∈ history, (addr != p.1) = true) ∨
  ∃ newer older, history = newer ++ (addr,value) :: older ∧ ∀ p ∈ newer, (addr != p.1) = true

theorem latest {history : List (Nat × Nat)} {a v : Nat} (h : v = lookup history a) :
    FromStore history a v := by
  unfold lookup at h
  cases e : history.lookup a with
  | none =>
    rw [e] at h
    exact .inl ⟨h,List.lookup_eq_none_iff.mp e⟩
  | some value =>
    rw [e] at h
    change v = value at h
    subst v
    exact .inr (List.lookup_eq_some_iff.mp e)

-- Recover an arbitrary prefix from the single successful whole-log check.
theorem recover {pins : String} (ok : check pins = true) {pre post : List String} {row : String}
    (splitAt : pins.splitOn "\n" = pre ++ row :: post) :
    ∃ q q', pre.foldlM observe ({} : Ledger) = some q ∧ observe q row = some q' := by
  unfold check replay at ok
  rw [splitAt,List.foldlM_append] at ok
  cases e : pre.foldlM observe ({} : Ledger) with
  | none => simp [e] at ok
  | some q =>
    cases h : observe q row with
    | none => simp [e,List.foldlM_cons,h] at ok
    | some r => exact ⟨q,r,rfl,h⟩

def Grant (pins : String) := ∀ (pre post fields : List String) (row : String) (j h a k v : Nat),
    pins.splitOn "\n" = pre ++ row :: post → row.splitOn " " = "D" :: fields →
    fields.mapM String.toNat? = some [j,h,a,k,v] → watched a = true →
    ∃ q, pre.foldlM observe ({} : Ledger) = some q ∧
      (∃ ticket ∈ q.live, ticket.slot = j ∧ ticket.hart = h ∧ ticket.base = a) ∧
      k < 4 ∧ (q.dirty.lookup (a + 16*k)) = none ∧
      (∃ r ∈ q.reads, r.slot = j ∧ r.addr = a + 16*k ∧ r.value = v) ∧
      FromStore q.memory (a + 16*k) v

theorem grant {pins : String} (ok : check pins = true) : Grant pins := by
  intro pre post fields row j h a k v rows head args watch
  obtain ⟨q,r,run,step⟩ := recover ok rows
  refine ⟨q,run,?_⟩
  simp [observe,head,args,watch,guard] at step
  split at step
  next active =>
    obtain ⟨ticket,mem,⟨slot,hart⟩,addr⟩ := active
    simp only [Option.bind_some] at step
    split at step
    next item matchRead =>
      have matched := List.find?_some matchRead
      simp only [Bool.and_eq_true,beq_iff_eq] at matched
      split at step
      next grant =>
        obtain ⟨⟨⟨_,lt⟩,value⟩,last⟩ := grant
        split at step
        next clean => exact ⟨⟨ticket,mem,slot,hart,addr⟩,lt,Option.isNone_iff_eq_none.mp clean,
          ⟨item,List.mem_of_find?_eq_some matchRead,matched.1,matched.2,value.symm⟩,latest last⟩
        next => contradiction
      next => contradiction
    next => contradiction
  next => contradiction

end SailBridge.Competing
