import ExternalAck

/-! Composing the interface obligations with the actual AXI rings,
ID arbitration, cache data, response mux and manager slot induction. -/
namespace SailBridge.External
open NativeSystem AXI AXI.Memory
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

structure Service (x : Cache.Trace) (schedule : Nat → Option ID) : Prop extends WriteService x where
  read : Responsive (fun t => io_ar_valid (x.mem t) (x.i t)) (fun t => (x.i t).io_ar_ready)
  wire : Wired x schedule
  visit : Visits x schedule

variable {x : Cache.Trace} {schedule : Nat → Option ID}

theorem service (h : Service x schedule) : Fair x.axi := by
  refine ⟨h.read,h.address,h.data,readReply h.wire h.visit,?_⟩
  intro a d addr data same
  have awHead := (selected_heads (x.i a) (reachable_rings (x.memReached a))).2.1
    (Bool.and_eq_true_iff.mp addr).1
  have wHead := (selected_heads (x.i d) (reachable_rings (x.memReached d))).2.2
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp data).1).1
  change aw (x.mem a) (x.i a) = w (x.mem d) (x.i d) at same
  by_cases last : d ≤ a
  · obtain ⟨n,gt,v,id⟩ := answered h.toWriteService a awHead
    exact ⟨n,by omega,v,id⟩
  · obtain ⟨n,gt,v,id⟩ := answered h.toWriteService d wHead
    rw [← same] at id
    exact ⟨n,by omega,v,id⟩

theorem response (h : Service x schedule) (t : Nat)
    (take : (x.port t).valid ∧ (x.port t).ready) :
    ∃ n > t, Responses.resp_valid (x.mux n) (x.port n) ∧
      Responses.resp_tag (x.mux n) (x.port n) = (x.port t).tag :=
  returns _ (service h) x.wiring t take

open FabricRTL

theorem value (h : Service x schedule) (z : Network) (bus : z.ram = x.axi) (wire : Coupled z)
    (t : Nat) (take : (x.port t).valid ∧ (x.port t).ready) (ram : Cache.InRAM (x.c t).addr)
    (rd : (x.c t).mask = 0) :
    ∃ n > t, Responses.resp_valid (x.mux n) (x.port n) ∧
      Responses.resp_tag (x.mux n) (x.port n) = (x.port t).tag ∧
      (Responses.resp_error (x.mux n) (x.port n) = false →
       Responses.resp_data (x.mux n) (x.port n) = x.ram t (Cache.sector (x.c t).addr)) :=
  x.read_returns (compliant z x bus wire h.wire) (service h) t take ram rd

-- TileLink client assumptions only, independent of the AXI service proof.
structure Remaining (z : Network) : Prop where
  ack : ∀ h t, (∀ n ≥ t, (z.q h n).b_active_q = 1 ∧ (z.q h n).b_sent_q = 1) →
    Offered z t (fun n => Ports.reply (z.io h n))
  i : ∀ h t, (∀ n ≥ t, (z.q h n).i_active_q = 1) → ∃ n ≥ t, (z.io h n).i_ready = 1
  d : ∀ h t, (∀ n ≥ t, (z.q h n).d_active_q = 1) → ∃ n ≥ t, (z.io h n).d_ready = 1
  e : ∀ h j t, (∀ n ≥ t, (z.x h n j).state_q = 7) → ∃ n ≥ t, (z.u h n j).ack = 1
  collect : ∀ h j t, (∀ n ≥ t, (z.x h n j).state_q = 1) →
    Offered z t (fun n => CaptureBeat (z.u h n j))
  -- A client cannot keep injecting fresh releases of the disputed
  -- line after its probes and invalidations have all been answered.
  quiet : ∀ h j t, (∀ n ≥ t, (z.x h n j).state_q = 2 ∧
    (z.u h n j).probes_pending ≠ 1 ∧ (z.u h n j).inv_pending ≠ 1) →
    ∃ k ≥ t, ∀ n ≥ k, ¬((z.u h n j).take = 1 ∧ (z.u h n j).is_c = 1 ∧
      line (z.u h n j).addr = line (z.x h n j).base_q)

structure Clients (z : Network) : Prop extends Remaining z where
  b : ∀ h t, (∀ n ≥ t, (z.q h n).b_active_q = 1 ∧ (z.q h n).b_sent_q = 0) →
    ∃ n ≥ t, (z.io h n).b_ready = 1

theorem manager (h : Service x schedule) (z : Network) (bus : z.ram = x.axi)
    (c : Clients z) : FabricRTL.Fair z :=
  ⟨bus.symm ▸ service h,c.b,c.ack,c.i,c.d,c.e,c.collect,c.quiet⟩

theorem progress (h : Service x schedule) (z : Network) (bus : z.ram = x.axi)
    (c : Clients z) (client : Client) (j : Id) (t : Nat) :
    ∃ n ≥ t, (z.x client n j).state_q = 0 :=
  retires z (manager h z bus c) client j t

-- A concrete external selection policy. The ticket source can pause
-- indefinitely often. It only has to eventually deliver each ticket.
def wheel (ticket : Nat → Option Nat) (n : Nat) : Option ID :=
  (ticket n).map (BitVec.ofNat 3)

def Ticks (ticket : Nat → Option Nat) :=
  ∀ k, ∃ n ≥ k, ticket n = some k

theorem turn {ticket : Nat → Option Nat} (ticks : Ticks ticket) (j : ID) (t : Nat) :
    ∃ n ≥ t, wheel ticket n = some j := by
  obtain ⟨n,ge,hit⟩ := ticks (8*t + j.toNat)
  refine ⟨n,by omega,?_⟩
  have eq : BitVec.ofNat 3 (8*t + j.toNat) = j := by
    apply BitVec.eq_of_toNat_eq
    have lt : j.toNat < 8 := j.isLt
    rw [BitVec.toNat_ofNat]
    change _ % 8 = _
    omega
  simp [wheel,hit,eq]

theorem rotating {ticket : Nat → Option Nat} (ticks : Ticks ticket)
    (link : Wired x (wheel ticket))
    (ar : Responsive (fun t => io_ar_valid (x.mem t) (x.i t)) (fun t => (x.i t).io_ar_ready))
    (aw : Responsive (fun t => io_aw_valid (x.mem t) (x.i t)) (fun t => (x.i t).io_aw_ready))
    (w : Responsive (fun t => io_w_valid (x.mem t) (x.i t)) (fun t => (x.i t).io_w_ready))
    (pinsB : ∀ j n, wheel ticket n = some j → eligibleB x n j →
       (x.i n).io_b_valid ∧ (x.i n).io_b_bits_id = j.setWidth 4) :
    Service x (wheel ticket) := by
  refine ⟨⟨aw,w,?_⟩,ar,link,fun j t _ => turn ticks j t⟩
  intro j t pending
  obtain ⟨n,ge,sel⟩ := turn ticks j t
  exact ⟨n,ge,pinsB j n sel (pending n ge)⟩

theorem running : Ticks (fun n => some n) := fun k => ⟨k,Nat.le_refl k,rfl⟩

end SailBridge.External
