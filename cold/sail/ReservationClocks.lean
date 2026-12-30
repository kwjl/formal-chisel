import ReservationNet
import AtomScheduleSail

/-! S2 observations on one timeline, without an owner or SC oracle. -/
noncomputable section
namespace SailBridge.ReservationNet
open NativeSystem FabricRTL
open AtomCounter (valid)
open AtomOrder (Event)
open AtomStage AtomSchedule
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

variable {z : Network} {q : Files} {h x n : Nat}

-- A new LR must not race a B already being presented. Subsequent
-- presentations, even from an already queued probe, are allowed.
theorem absent (s : NativeSystem.Probe.CState) (i : NativeSystem.Probe.CInputs)
    (low : i.auto_out_b_valid = 0) : (NativeSystem.Probe.cOut s i).p_req_valid = 0 := by
  simp only [NativeSystem.Probe.cOut,NativeSystem.Probe.cOutHW]
  bv_decide

theorem afterLR {w : Watch z q h x} (hit : Hit w n)
    (low : (w.net.bc.ci n).auto_out_b_valid = 0) : (w.c.p (n+1)).state = 0 := by
  rw [w.net.bc.probe]
  apply idle _ _ hit.quiet
  have link := w.net.bc.pins n
  rw [show (w.c.pi n).io_req_valid =
    (NativeSystem.Probe.cOut (w.net.bc.c n) (w.net.bc.ci n)).p_req_valid from
      link.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact absent _ _ low

-- Watch the tag row at the LR and each writer. No hit, residency,
-- ownership or idle probe premise is needed on the intervening edges.
abbrev boom : Tiles := fun _ => true
def Seen (z : Network) (q : Files) (n : Nat) (e : AtomOrder.Event) :=
  ∀ k, k < width e.size →
    ∃ w : Watch z q e.hart (e.addr.toNat + k), Hit w n ∧
      (e.kind = .lr → (w.net.bc.ci n).auto_out_b_valid = 0)

structure Bus (z : Network) (q : Files) (slot : Slots) where
  i : Nat → Inputs
  req : Nat → Option Ticket
  reset : ∀ h, ¬valid (q 0 h)
  clock : ∀ n, q (n+1) = AtomSchedule.tick boom (q n) (pins boom (q n) (i n))
  selected : ∀ n h, fire true (q n h) (i n h) ↔ ∃ t, req n = some t ∧ t.hart = h
  profile : ∀ n t, req n = some t → ordinary (i n t.hart).cmd = true
  fixed : ∀ n t, req n = some t → ((i n t.hart).cmd = 6 ∨ (i n t.hart).cmd = 7) →
    target slot (observe boom (q n) (i n) t)
  route : ∀ n t, req n = some t → (i n t.hart).respond = 1 ∧ (i n t.hart).hit = 1
  row : ∀ n t, req n = some t →
    let e := observe boom (q n) (i n) t
    (e.kind = .lr ∨ AtomOrder.writes e = true) → Seen z q n e

variable {slot : Slots} (bus : Bus z q slot)

def Shield (z : Network) (q : Files) (slot : Slots) (n : Nat) :=
  ∀ e, target slot e → valid (q n e.hart) → (q n e.hart).line = AtomSchedule.line e →
    ∀ k, k < width e.size →
      ∃ w : Watch z q e.hart (e.addr.toNat + k), Stamp w n ∧ (w.c.p n).state = 0

include bus

theorem protect (n : Nat) : Shield z q slot n := by
  induction n with
  | zero => exact fun e _ live => (bus.reset e.hart live).elim
  | succ n ih =>
    intro e targetE live eq k lt
    rw [bus.clock] at live eq
    have legal := coherentCuts true (q n e.hart) (bus.i n e.hart)
    by_cases was : valid (q n e.hart)
    · have same := (AtomCounter.countdown _ _ _ was legal live).2.symm.trans eq
      obtain ⟨w,old,off⟩ := ih e targetE was same k lt
      have quiet := nextIdle w was off
      exact ⟨w,retain old quiet,quiet⟩
    obtain ⟨a,l,addr,_⟩ := AtomCounter.acquired _ _ _ legal was live
    obtain ⟨t,take,hart⟩ := (bus.selected n e.hart).mp a
    let r := observe boom (q n) (bus.i n) t
    have same : r.hart = e.hart := hart
    have cmd : (bus.i n t.hart).cmd = 6 := by
      rw [hart]
      exact (decoder _ _ _ a).2.1.mp l
    have lr : r.kind = .lr := by
      change kind (bus.i n t.hart).cmd = .lr
      rw [cmd]
      rfl
    have tag : AtomSchedule.line r = AtomSchedule.line e := by
      rw [show AtomSchedule.line r = _ from sameLine boom (q n) (bus.i n) t,hart]
      exact addr.symm.trans eq
    have mapped : target slot r := bus.fixed n t take (.inl cmd)
    unfold target at mapped
    rw [same,tag,targetE] at mapped
    have ha : e.addr = r.addr := congrArg Prod.fst mapped
    have size : e.size = r.size := congrArg Prod.snd mapped
    obtain ⟨w,hit,low⟩ := bus.row n t take (.inl lr) k (size ▸ lt)
    have quiet := afterLR hit (low lr)
    rw [← same,ha]
    exact ⟨w,retain (beginAccess hit) quiet,quiet⟩

theorem edge (n : Nat) :
    Edge boom slot (q n) (bus.i n) (bus.req n) (Owns z q n) := by
  refine ⟨bus.selected n,bus.profile n,bus.fixed n,fun t r _ => bus.route n t r,?_,?_⟩
  · intro e targetE live eq k lt
    obtain ⟨w,stamp,_⟩ := protect bus n e targetE live eq k lt
    exact ⟨w,stamp⟩
  · intro t take x write h own
    let e := observe boom (q n) (bus.i n) t
    have wr : AtomOrder.writes e = true := (Bool.and_eq_true_iff.mp write).1
    have range : e.addr.toNat ≤ x ∧ x < e.addr.toNat + width e.size :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp write).2
    obtain ⟨w,hit,_⟩ := bus.row n t take (.inr wr) (x - e.addr.toNat) (by change _ < width e.size; omega)
    have yes : Owns z q n t.hart (e.addr.toNat + (x - e.addr.toNat)) := ⟨w,beginAccess hit⟩
    rw [Nat.add_sub_of_le range.1] at yes
    exact unique yes own

end SailBridge.ReservationNet
