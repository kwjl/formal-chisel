import ParallelStage

/-! A common grant witness for concurrent private accesses, including
heterogeneous pairs. BOOM uses the linked tag/probe path. Rocket needs
a grant-to-tag relation and a B-to-C path at the boundary. -/
noncomputable section
namespace SailBridge.Parallel
open NativeSystem FabricRTL GrantOrder
open ReservationNet
open AtomStage AtomSchedule
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

def AcceptedB (c : Chip) (n h : Nat) :=
  c.pending n h = true ∧ readyB (c.b h) (c.q n h) (c.probe n h) = 1

-- In the Rocket case track the grant and actual B handshakes for a
-- usable private copy. In particular a probe may already be in a FIFO.
structure RocketCopy (z : Network) (c : Chip) (n h x : Nat) where
  id : Client
  name : id.val = h
  s : Nat
  j : Id
  d : Nat
  grant : Delivered z id j s d (ReservationNet.base x)
  le : d ≤ n
  clean : ∀ l, d < l → l < n → ¬AcceptedB c l h
  route : ∀ f i r b, Issued z f i r (ReservationNet.base x) → InFlight z f i r b →
    Recalled z id i b (ReservationNet.base x) → ∃ l, r < l ∧ l < b ∧ AcceptedB c l h

variable {z : Network} {c : Chip} {n h g x : Nat}

-- Only copy provenance is an input. Cross-client exclusion is derived.
def Copy (z : Network) (c : Chip) (n h x : Nat) :=
  if c.b h then ∃ w : Watch z c.q h x, Stamp w n ∧ (w.c.p n).state = 0
  else Nonempty (RocketCopy z c n h x)

def Compare (z : Network) (c : Chip) (n h x : Nat) :=
  if c.b h then ∃ w : Watch z c.q h x, Hit w n ∧
    ((c.event n h).kind = .lr → (w.net.bc.ci n).auto_out_b_valid = 0)
  else Nonempty (RocketCopy z c n h x) ∧ ((c.event n h).kind = .lr → ¬AcceptedB c n h)

theorem copied (a : Compare z c n h x) : Copy z c n h x := by
  unfold Compare at a
  unfold Copy
  split at a
  next yes =>
    rw [if_pos yes]
    obtain ⟨w,hit,_⟩ := a
    exact ⟨w,beginAccess hit,hit.quiet⟩
  next no => rw [if_neg no]; exact a.1

theorem advance (a : RocketCopy z c n h x) (off : ¬AcceptedB c n h) :
    Nonempty (RocketCopy z c (n+1) h x) := by
  refine ⟨⟨a.id,a.name,a.s,a.j,a.d,a.grant,Nat.le_succ_of_le a.le,?_,a.route⟩⟩
  intro l start stop
  by_cases eq : l = n
  · exact eq ▸ off
  exact a.clean l start (by omega)

theorem start (a : Compare z c n h x) (lr : (c.event n h).kind = .lr) :
    Copy z c (n+1) h x := by
  unfold Compare at a
  unfold Copy
  split at a
  next yes =>
    rw [if_pos yes]
    obtain ⟨w,hit,low⟩ := a
    have quiet := afterLR hit (low lr)
    exact ⟨w,retain (beginAccess hit) quiet,quiet⟩
  next no => rw [if_neg no]; exact advance (Classical.choice a.1) (a.2 lr)

theorem keep (a : Copy z c n h x) (live : AtomCounter.valid (c.q n h)) :
    Copy z c (n+1) h x := by
  unfold Copy at *
  split at a
  next yes =>
    rw [if_pos yes]
    obtain ⟨w,old,idle⟩ := a
    have quiet := nextIdle w live idle
    exact ⟨w,retain old quiet,quiet⟩
  next no =>
    rw [if_neg no]
    apply advance (Classical.choice a)
    intro accept
    exact absurd (accept.2.symm.trans (blocks _ _ _ live)) (by decide)

def Newest (z : Network) (n h x : Nat) :=
  ∃ id : Client, ∃ s j d, id.val = h ∧ Delivered z id j s d (ReservationNet.base x) ∧ d ≤ n ∧
    ∀ g i r e, Delivered z g i r e (ReservationNet.base x) → d ≤ e → e ≤ n → g = id

theorem newest (a : Copy z c n h x) : Newest z n h x := by
  unfold Copy at a
  split at a
  · obtain ⟨w,stamp,_⟩ := a
    obtain ⟨s,j,d,grant,le,final⟩ := latest stamp
    exact ⟨w.id,s,j,d,w.name,grant,le,final⟩
  obtain ⟨w⟩ := a
  refine ⟨w.id,w.s,w.j,w.d,w.name,w.grant,w.le,?_⟩
  intro g i r e delivered lo hi
  by_cases eq : w.d = e
  · subst e
    exact delivered.same_hart w.grant
  apply Classical.byContradiction
  intro diff
  obtain ⟨v,b,k,f,after,_,before,_,issued,active,ack⟩ :=
    crossing w.grant delivered (Ne.symm diff) (by omega)
  obtain ⟨l,left,right,cut⟩ := w.route f k v b issued active ack
  exact w.clean l (by omega) (by omega) cut

theorem unique (a : Copy z c n h x) (b : Copy z c n g x) : h = g := by
  obtain ⟨u,s,j,d,rfl,first,le,last⟩ := newest a
  obtain ⟨v,r,i,e,rfl,second,hi,final⟩ := newest b
  apply congrArg Fin.val
  rcases Nat.le_total d e with early|early
  · exact (last _ _ _ _ second early hi).symm
  · exact final _ _ _ _ first early le

-- Each observed byte comes from the matching private hit. This
-- condition replaces any pairwise conflict check on an issue row.
structure Ports (z : Network) (c : Chip) : Prop extends c.PinsOK where
  compare : ∀ n h, c.Active n h → ∀ k, k < width (c.event n h).size →
    Compare z c n h ((c.event n h).addr.toNat + k)

variable (p : Ports z c)
include p

theorem resident {e} (mem : e ∈ c.row n) {k : Nat} (lt : k < width e.size) :
    Copy z c n e.hart (e.addr.toNat + k) := by
  obtain ⟨h,a,rfl⟩ := c.members.mp mem
  exact copied (p.compare _ _ a _ lt)

theorem writer {e} (mem : e ∈ c.row n) (write : RVWMO.covers (AtomOrder.effect e) x = true) :
    Copy z c n e.hart x := by
  have range : e.addr.toNat ≤ x ∧ x < e.addr.toNat + width e.size :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp write).2
  have a := resident p mem (k := x - e.addr.toNat) (by omega)
  rwa [Nat.add_sub_of_le range.1] at a

theorem disjoint {e f} (a : e ∈ c.row n) (b : f ∈ c.row n) (diff : e.hart ≠ f.hart)
    {k : Nat} (lt : k < width e.size) :
    RVWMO.covers (AtomOrder.effect f) (e.addr.toNat + k) = false :=
  Bool.eq_false_iff.mpr fun write => diff (unique (resident p a lt) (writer p b write))

end SailBridge.Parallel
