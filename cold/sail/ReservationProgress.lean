import ReservationClocks
import ExternalProgress

/-! Derive the manager's B readiness condition for a BOOM client.
Once the prober is idle, LR/SC cannot hold both FIFOs full forever. -/
noncomputable section
namespace SailBridge.ReservationNet
open NativeSystem FabricRTL
open AtomSchedule AtomStage
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

variable {z : Network} {q : Files} {h x : Nat} {slot : Slots}

-- The bottleneck is the first clock at which the reservation is
-- invalid, even if that very edge also acquires another reservation.
theorem gate (c : NativeSystem.Probe.CState) (i : NativeSystem.Probe.CInputs)
    (off : i.lrsc_count < 4) (ready : i._prober_io_req_ready ≠ 0) :
    (NativeSystem.Probe.cOut c i).auto_out_b_ready = 1 := by
  simp only [NativeSystem.Probe.cOut,NativeSystem.Probe.cOutHW]
  bv_decide

variable (bus : Bus z q slot) (w : Watch z q h x)
def down (n : Nat) :=
  (NativeSystem.Probe.cOut (w.net.bc.c n) (w.net.bc.ci n)).auto_out_b_ready

include bus in
theorem opportunity (n : Nat) (off : (w.c.p n).state = 0) :
    ∃ t ≥ n, t ≤ n + (q n h).count.toNat ∧ down w t = 1 := by
  suffices ∀ bound n, (w.c.p n).state = 0 → (q n h).count.toNat ≤ bound →
      ∃ t ≥ n, t ≤ n + bound ∧ down w t = 1 from this _ n off (Nat.le_refl _)
  intro bound
  induction bound using Nat.strongRecOn with
  | ind k ih =>
    intro n quiet limit
    by_cases live : AtomCounter.valid (q n h)
    · have later := nextIdle w live quiet
      have smaller : (q (n+1) h).count.toNat < (q n h).count.toNat := by
        by_cases still : AtomCounter.valid (q (n+1) h)
        · rw [bus.clock] at still ⊢
          have dec := (AtomCounter.countdown true (q n h) _
            live (coherentCuts true (q n h) (bus.i n h)) still).1
          change (AtomCounter.step true (q n h) (stage true (q n h) (bus.i n h)).bus).1.count.toNat < _
          rw [dec]
          unfold AtomCounter.valid at live
          rw [← BitVec.lt_def]
          bv_decide
        rw [← BitVec.lt_def]
        unfold AtomCounter.valid at live still
        bv_decide
      obtain ⟨t,le,lt,r⟩ := ih (q (n+1) h).count.toNat (by omega) (n+1) later (Nat.le_refl _)
      exact ⟨t,by omega,by omega,r⟩
    · refine ⟨n,Nat.le_refl _,by omega,gate _ _ ?_ ?_⟩
      · rw [w.count]
        unfold AtomCounter.valid at live
        bv_decide
      rw [(w.net.bc.pins n).2.2.1]
      exact ready _ _ quiet

open Buffers
-- A ready receiver opens one entry in a two-entry FIFO regardless
-- of producer validity, even when both entries had been occupied.
theorem space {α : Type} (a : Queue α) (v : Bool) (d : α) :
    (items (Buffers.edge a false v true d).next).length < 2 := by
  obtain ⟨e,p,f,m⟩ := a
  cases e <;> cases p <;> cases f <;> cases v <;>
    simp [Buffers.edge,items,fifoHW,bit,BitVec.ofBool]

-- These pin equalities are stronger than equating transferred beats.
-- In particular they still constrain the ready wire on an empty FIFO.
structure Flow (w : Watch z q h x) : Prop where
  tail : ∀ t, w.net.bc.bs.r t = (down w t == 1)
  head : ∀ t, (z.io w.id t).b_ready =
    BitVec.ofBool (decide ((items (w.net.bc.bs.s t).first).length < 2))
  available : ∀ n, ∃ t ≥ n, (w.c.p t).state = 0

theorem upstream (flow : Flow w) (t : Nat) (pulse : down w t = 1) :
    (z.io w.id (t+2)).b_ready = 1 := by
  have r : w.net.bc.bs.r t = true := by rw [flow.tail,pulse]; rfl
  have free : decide ((items (w.net.bc.bs.s (t+1)).last).length < 2) = true := by
    rw [w.net.bc.bs.clock, r]
    exact decide_eq_true (space _ _ _)
  rw [flow.head,w.net.bc.bs.clock]
  simp only [Buffers.tick,free,decide_eq_true (space _ _ _)]
  rfl

include bus in
theorem offered (flow : Flow w) (n : Nat) : ∃ t ≥ n, (z.io w.id t).b_ready = 1 := by
  obtain ⟨u,start,idle⟩ := flow.available n
  obtain ⟨t,le,_,pulse⟩ := opportunity bus w u idle
  exact ⟨t+2,by omega,upstream w flow t pulse⟩

-- Other clients may use different ready policies.
def Offers (z : Network) (g : Client) :=
  ∀ t, (∀ n ≥ t, (z.q g n).b_active_q = 1 ∧ (z.q g n).b_sent_q = 0) →
    ∃ n ≥ t, (z.io g n).b_ready = 1

include bus in
theorem probes (flow : Flow w) (other : ∀ g, g ≠ w.id → Offers z g) :
    ∀ g, Offers z g := by
  intro g
  by_cases same : g = w.id
  · subst g
    exact fun n _ => offered bus w flow n
  exact other g same

-- Supply the derived B condition to the actual slot progress proof.
-- No B readiness assumption for the watched client
-- appears in Remaining.
include bus in
theorem retirement (flow : Flow w) (other : ∀ g, g ≠ w.id → Offers z g)
    (clients : External.Remaining z) {mem : Cache.Trace} {schedule}
    (service : External.Service mem schedule) (ram : z.ram = mem.axi)
    (client : Client) (j : Id) (t : Nat) :
    ∃ n ≥ t, (z.x client n j).state_q = 0 :=
  External.progress service z ram ⟨clients,probes bus w flow other⟩ client j t

end SailBridge.ReservationNet
