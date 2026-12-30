import AtomStage
import BRGlobal

/-! Derive byte ownership from delivered grants across a live BOOM
reservation. No byte permission oracle, future grant order, or bound on
the duration of a transaction is supplied by the caller. -/
noncomputable section
namespace SailBridge.ReservationNet
open NativeSystem FabricRTL GrantOrder
open AtomCounter (valid)
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

-- A physical byte maps to a line on the 32-bit manager. Each watched
-- projection refers to that same line throughout its history.
def base (x : Nat) := (BitVec.ofNat 32 x).extractLsb' 6 26 ++ 0#6
abbrev Files := Nat → AtomSchedule.File

structure Watch (z : Network) (q : Files) (h x : Nat) where
  id : Client
  name : id.val = h
  c : Global.Cache (base x)
  net : Global.Links z id c
  count : ∀ t, (net.bc.ci t).lrsc_count = (q t h).count

variable {z : Network} {q : Files} {h x t : Nat}

-- Connect the counter to the actual prober request and state registers.
-- A queued B upstream of the private port cannot become a new sample.
theorem suppress (s : Probe.CState) (i : Probe.CInputs) (live : i.lrsc_count ≥ 4) :
    (Probe.cOut s i).p_req_valid = 0 := by
  simp only [Probe.cOut,Probe.cOutHW]
  bv_decide

theorem idle (s : Probe.PState) (i : Probe.PInputs) (off : s.state = 0)
    (waitB : i.io_req_valid = 0) : (Probe.pStep s i).state = 0 := by
  simp only [Probe.pStep,Probe.pStepHW]
  bv_decide

theorem ready (s : Probe.PState) (i : Probe.PInputs) (off : s.state = 0) :
    (Probe.pOut s i).io_req_ready ≠ 0 := by
  simp only [Probe.pOut,Probe.pOutHW]
  bv_decide

def Stamp (w : Watch z q h x) (n : Nat) :=
  Global.Authorized z w.id w.c n n

def Owns (z : Network) (q : Files) (n h x : Nat) := ∃ w : Watch z q h x, Stamp w n

-- At the CPU cut, require the actual tag comparator and a quiescent
-- probe unit. Presence and a D transaction are both derived.
structure Hit (w : Watch z q h x) (n : Nat) : Prop where
  quiet : (w.c.p n).state = 0
  compare : ∃ r wb m, (Permission.lookupHW (w.c.row n) (0#8 ++ base x) 4 r wb m).1 ≠ 0

theorem beginAccess {w : Watch z q h x} (hit : Hit w t) : Stamp w t := by
  apply w.net.authority
  refine .inl ⟨.inl (ready _ _ hit.quiet),?_⟩
  obtain ⟨r,wb,m,ne⟩ := hit.compare
  apply Classical.byContradiction
  intro none
  have empty : Private.Covered (base x) 0 (w.c.row t) := fun k v => (none ⟨k,v⟩).elim
  exact ne (Private.miss_until_install _ _ _ empty .now r wb m 0 0 0 0 0 0 0 0).1

theorem nextIdle (w : Watch z q h x) (live : valid (q t h)) (off : (w.c.p t).state = 0) :
    (w.c.p (t+1)).state = 0 := by
  rw [w.net.bc.probe]
  apply idle _ _ off
  have link := w.net.bc.pins t
  rw [show (w.c.pi t).io_req_valid = (Probe.cOut (w.net.bc.c t) (w.net.bc.ci t)).p_req_valid from
    link.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact suppress _ _ (by rw [w.count]; exact live)

-- Keep the original delivery and strengthen its bound to the next
-- clock. A recalled copy needs an actual state-3 probe sample.
theorem retain {w : Watch z q h x} (old : Stamp w t) (off : (w.c.p (t+1)).state = 0) :
    Stamp w (t+1) := by
  obtain ⟨s,j,d,g,le,quiet⟩ := old
  refine ⟨s,j,d,g,by omega,?_⟩
  intro f i r l later issued after sample
  have bound := quiet f i r l later issued after sample
  by_cases eq : l = t+1
  · have seen := sample.ok.1
    rw [eq,off] at seen
    contradiction
  omega

theorem latest {w : Watch z q h x} (auth : Stamp w t) :
    ∃ s j d, Delivered z w.id j s d (base x) ∧ d ≤ t ∧
      ∀ g i r e, Delivered z g i r e (base x) → d ≤ e → e ≤ t → g = w.id := by
  obtain ⟨s,j,d,old,le,bound⟩ := auth
  refine ⟨s,j,d,old,le,?_⟩
  intro g i r e delivered lo hi
  by_cases eq : d = e
  · subst e
    exact delivered.same_hart old
  apply Classical.byContradiction
  intro diff
  obtain ⟨v,b,k,f,after,_,_,_,issued,active,ack⟩ :=
    crossing old delivered (Ne.symm diff) (by omega)
  obtain ⟨l,start,finish,⟨cut⟩⟩ := w.net.sampled issued active ack
  have := bound f k v l after issued start cut
  omega

theorem unique {g} (a : Owns z q t h x) (b : Owns z q t g x) : h = g := by
  obtain ⟨w,old⟩ := a
  obtain ⟨v,new⟩ := b
  obtain ⟨s,j,d,first,le,last⟩ := latest old
  obtain ⟨r,i,e,second,hi,final⟩ := latest new
  rw [← w.name,← v.name]
  apply congrArg Fin.val
  rcases Nat.le_total d e with early|early
  · exact (last _ _ _ _ second early hi).symm
  · exact final _ _ _ _ first early le

end SailBridge.ReservationNet
