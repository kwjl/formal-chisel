import ParallelGrant

/-! Clock-level reservation induction with dynamic LR addresses. A
row can contain any number of accepted commands at distinct harts. -/
noncomputable section
namespace SailBridge.Parallel
open AtomOrder AtomSchedule AtomStage
open NativeSystem.FabricRTL (Network)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

variable {z : Network} {c : Chip} {n h : Nat} {e r : Event}

-- A shadow of the last accepted LR, including its byte offset. The
-- physical reservation tag itself only distinguishes cache lines.
def Chip.last (c : Chip) (h : Nat) : Nat → Event
  | 0 => c.event 0 h
  | n+1 => if c.takes n h && (c.event n h).kind == .lr then c.event n h else c.last h n

def alignedPair (e r : Event) := e.hart = r.hart ∧ e.addr = r.addr ∧ e.size = r.size

-- The exact-byte SC profile only constrains a live line match. It
-- permits successive LR/SC pairs at different offsets on one line.
def Exact (c : Chip) :=
  ∀ n h, c.Active n h → (c.event n h).kind = .sc → hit (c.q n) (c.event n h) = true →
    alignedPair (c.event n h) (c.last h n)

def Own (z : Network) (c : Chip) (n : Nat) (r : Event) :=
  ∀ k, k < width r.size → Copy z c n r.hart (r.addr.toNat + k)

structure Tracked (z : Network) (c : Chip) (n h : Nat) : Prop where
  issuer : (c.last h n).hart = h
  owner : Own z c n (c.last h n)
  guard : ∀ e, alignedPair e (c.last h n) → held e (c.issued n).reverse = true

theorem skip {xs pre : List Event} (base : held e pre.reverse = true)
    (clean : ∀ f ∈ xs, breaks e f = false) : held e (pre ++ xs).reverse = true := by
  rw [List.reverse_append]
  suffices ∀ ys, (∀ f ∈ ys, breaks e f = false) → held e (ys ++ pre.reverse) = true from
    this xs.reverse (by simpa)
  intro ys
  induction ys with
  | nil => exact fun _ => base
  | cons a ys ih =>
    intro ok
    have done := ih (fun f m => ok f (by simp [m]))
    simp [held,ok a (by simp),done]

theorem separate {xs ys : List Event} (cut : c.row n = xs ++ e :: ys) :
    (∀ f ∈ xs, e.hart ≠ f.hart) ∧ (∀ f ∈ ys, e.hart ≠ f.hart) := by
  have d := c.distinct n
  rw [cut,List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at d
  constructor
  · intro f m eq
    exact d.2.2 _ (List.mem_map_of_mem (f := Event.hart) m) _ List.mem_cons_self eq.symm
  · intro f m eq
    exact d.2.1.1 (List.mem_map.mpr ⟨f,m,eq.symm⟩)

variable (p : Ports z c)
include p

theorem intact (own : Own z c n r) (matchE : alignedPair e r)
    {f} (mem : f ∈ c.row n) (diff : r.hart ≠ f.hart) : breaks e f = false := by
  obtain ⟨hart,addr,size⟩ := matchE
  simp only [breaks,hart,addr,size,Bool.or_eq_false_iff,Bool.and_eq_false_imp,
    beq_iff_eq,List.any_eq_false,List.mem_range]
  exact ⟨fun eq => (diff eq).elim,fun k lt wr => diff (unique (own k lt) (writer p mem wr))⟩

theorem renewed (a : c.Active n h) (lr : (c.event n h).kind = .lr) :
    Tracked z c (n+1) h := by
  let r := c.event n h
  have issued : r ∈ c.row n := c.members.mpr ⟨h,a,rfl⟩
  have take : c.takes n h = true := beq_iff_eq.mpr a.2
  have last : c.last h (n+1) = r := by simp [Chip.last,lr,take,r]
  constructor
  · rw [last]; rfl
  · rw [last]
    exact fun k lt => start (p.compare _ _ a k lt) lr
  intro e matchE
  rw [last] at matchE
  have pairedHere : paired e r = true := by
    simp only [paired,Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨⟨matchE.1,lr⟩,matchE.2.1⟩,matchE.2.2⟩
  obtain ⟨xs,ys,cut⟩ := List.append_of_mem issued
  have right := (separate cut).2
  rw [Chip.issued,cut,← List.singleton_append,← List.append_assoc,← List.append_assoc]
  apply skip (by simp [held,pairedHere])
  intro f m
  exact intact p (fun _ lt => resident p issued lt) matchE (by rw [cut]; simp [m]) (right _ m)

theorem tracked (n : Nat) (bound : h < c.harts) (live : AtomCounter.valid (c.q n h)) :
    Tracked z c n h := by
  induction n with
  | zero => exact (c.reset h live).elim
  | succ n ih =>
    rw [c.clock] at live
    by_cases was : AtomCounter.valid (c.q n h)
    · have idle : ¬fire (c.b h) (c.q n h) (c.i n h) := by
        intro take
        exact AtomCounter.consume _ _ _ was (decoder _ _ _ take).1 live
      have old := ih was
      have no : c.takes n h = false := Bool.eq_false_iff.mpr (fun t => idle (beq_iff_eq.mp t))
      have last : c.last h (n+1) = c.last h n := by simp [Chip.last,no]
      constructor
      · rw [last]; exact old.issuer
      · rw [last]
        apply fun k lt => keep (old.owner k lt) ?_
        rw [old.issuer]
        exact was
      intro e matched
      rw [last] at matched
      rw [Chip.issued]
      apply skip (old.guard _ matched)
      intro f mem
      apply intact p old.owner matched mem
      obtain ⟨g,a,rfl⟩ := c.members.mp mem
      rw [old.issuer]
      change h ≠ g
      exact fun eq => idle (eq.symm ▸ a.2)
    obtain ⟨yes,lr,_,_⟩ := AtomCounter.acquired _ _ _ (coherentCuts _ _ _) was live
    apply renewed p ⟨bound,yes⟩
    change kind (c.i n h).cmd = .lr
    rw [(decoder _ _ _ yes).2.1.mp lr]
    rfl

theorem scGuard (pairs : Exact c) {xs ys : List Event} (cut : c.row n = xs ++ e :: ys)
    (win : success e = true) : held e (c.issued n ++ xs).reverse = true := by
  have mem : e ∈ c.row n := by rw [cut]; simp
  obtain ⟨g,take,rfl⟩ := c.members.mp mem
  simp only [success,Bool.and_eq_true,beq_iff_eq] at win
  have yes : hit (c.q n) (c.event n g) = true := by
    have v := Chip.scResult p.toPinsOK take win.1
    dsimp only at v
    rw [win.2] at v
    split at v
    · assumption
    contradiction
  have old := tracked p n take.1 (of_decide_eq_true yes).1
  have eq := pairs _ _ take win.1 yes
  apply skip (old.guard _ eq)
  intro f m
  apply intact p old.owner eq (by rw [cut]; simp [m])
  rw [← eq.1]
  exact (separate cut).1 _ m

end SailBridge.Parallel
