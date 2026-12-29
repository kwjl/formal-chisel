import Stuttering
import RVFIOrder

/-! Linearize a post-reset interval of sparse, ordered retirement.
    The hardware rank counter is modular. Architectural list indices
    and counts are unbounded natural numbers. -/
noncomputable section
namespace SailBridge.Sequence.Lanes
open RVFI LeanRV64D LeanRV64D.Functions

structure Packet where
  mask : BitVec 3
  a : Event
  b : Event
  c : Event

def active (r : BitVec 3) (j : Nat) (e : Event) : List Event :=
  if r.getLsbD j then [e] else []

def Packet.events (p : Packet) :=
  active p.mask 0 p.a ++ active p.mask 1 p.b ++ active p.mask 2 p.c

def linearize (ps : List Packet) := ps.flatMap Packet.events

-- A wiring obligation only. It relates the sampled order fields and
-- next counter to the translated RTL, without postulating prefix sums.
def Tapped (q : BitVec 64) (p : Packet) (next : BitVec 64) : Prop :=
  let d := RVFIOrder.dut 0 p.mask q
  (p.mask.getLsbD 0 → p.a.order = d.1.toNat) ∧
  (p.mask.getLsbD 1 → p.b.order = d.2.1.toNat) ∧
  (p.mask.getLsbD 2 → p.c.order = d.2.2.1.toNat) ∧ next = d.2.2.2

def Ranked (q : BitVec 64) (es : List Event) (next : BitVec 64) : Prop :=
  match es with
  | [] => next = q
  | e :: rest => e.order = q.toNat ∧ Ranked (q + 1) rest next

theorem Ranked.join {q mid last : BitVec 64} {xs ys : List Event}
    (a : Ranked q xs mid) (b : Ranked mid ys last) : Ranked q (xs ++ ys) last := by
  induction xs generalizing q with
  | nil =>
    change mid = q at a
    subst q; exact b
  | cons e es ih => exact ⟨a.1, ih a.2⟩

private theorem one (q : BitVec 64) (r : BitVec 3) (j : Nat) (e : Event)
    (h : r.getLsbD j → e.order = q.toNat) :
    Ranked q (active r j e) (q + RVFIOrder.inc r j) := by
  unfold active RVFIOrder.inc
  split
  · rename_i bit; exact ⟨h bit, rfl⟩
  · exact BitVec.add_zero q

theorem Tapped.ranked {q next : BitVec 64} {p : Packet} (tap : Tapped q p next) :
    Ranked q p.events next := by
  obtain ⟨a,b,c,d⟩ := RVFIOrder.ranks 0 p.mask q
  obtain ⟨ta,tb,tc,td⟩ := tap
  have first := one q p.mask 0 p.a (fun h => (ta h).trans (congrArg BitVec.toNat a))
  have second := one (q + RVFIOrder.inc p.mask 0) p.mask 1 p.b
    (fun h => (tb h).trans (congrArg BitVec.toNat b))
  have third := one (q + RVFIOrder.inc p.mask 0 + RVFIOrder.inc p.mask 1) p.mask 2 p.c
    (fun h => (tc h).trans (congrArg BitVec.toNat c))
  rw [show next = RVFIOrder.advance q p.mask from td.trans d]
  exact (first.join second).join third

private theorem add_succ (q : BitVec 64) (n : Nat) :
    q + BitVec.ofNat 64 (n + 1) = q + 1 + BitVec.ofNat 64 n := by
  rw [Nat.add_comm n 1, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem Ranked.count {q next : BitVec 64} {es : List Event} (h : Ranked q es next) :
    next = q + BitVec.ofNat 64 es.length := by
  induction es generalizing q with
  | nil =>
    change next = q at h
    rw [h]; exact (BitVec.add_zero q).symm
  | cons e es ih =>
    rw [List.length_cons, add_succ]
    exact ih h.2

theorem Ranked.at_index {q next : BitVec 64} {es : List Event} (h : Ranked q es next)
    (i : Nat) {e : Event} (at_i : es[i]? = some e) :
    e.order = (q.toNat + i) % 2^64 := by
  have offset : e.order = (q + BitVec.ofNat 64 i).toNat := by
    induction es generalizing q i with
    | nil => simp at at_i
    | cons x xs ih =>
      cases i with
      | zero =>
        simp at at_i
        subst x
        rw [show q + BitVec.ofNat 64 0 = q from BitVec.add_zero q]
        exact h.1
      | succ i =>
        rw [add_succ]
        exact ih h.2 i at_i
  rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

-- A reset edge terminates the preceding interval. Begin the next one
-- at the actual reset output even if retirement bits were asserted.
theorem reset_counter (q : BitVec 64) (r : BitVec 3) :
    (RVFIOrder.dut 1 r q).2.2.2 = 0 := (RVFIOrder.ranks 1 r q).2.2.2

abbrev Tick (σ : Type) := σ → Packet → σ → Prop

-- A hole may preserve exactly the same state, or account for a silent
-- internal transition. A valid lane must emit the sampled event.
def Slot {σ : Type} (edge : Edge σ) (r : BitVec 3) (j : Nat) (e : Event) (u v : σ) :=
  if r.getLsbD j then edge u (some e) v else u = v ∨ edge u none v

structure ClockMap {σ : Type} (tick : Tick σ) (edge : Edge σ) where
  counter : σ → BitVec 64
  tapped : ∀ {u v p}, tick u p v → Tapped (counter u) p (counter v)
  split : ∀ {u v p}, tick u p v → ∃ x y,
    Slot edge p.mask 0 p.a u x ∧ Slot edge p.mask 1 p.b x y ∧ Slot edge p.mask 2 p.c y v

inductive Cycles {σ : Type} (tick : Tick σ) : σ → List Packet → σ → Prop
  | stop (u) : Cycles tick u [] u
  | more {u v z p ps} : tick u p v → Cycles tick v ps z → Cycles tick u (p :: ps) z

variable {σ : Type} {edge : Edge σ} {tick : Tick σ}

theorem Slot.prepend {r : BitVec 3} {j : Nat} {e : Event} {u v z : σ} {es : List Event}
    (slot : Slot edge r j e u v) (rest : Path edge v es z) :
    Path edge u (active r j e ++ es) z := by
  unfold Slot at slot
  unfold active
  split
  · rename_i valid
    rw [if_pos valid] at slot
    exact .event slot rest
  · rename_i invalid
    rw [if_neg invalid] at slot
    rcases slot with rfl|silent
    · exact rest
    · exact .idle silent rest

theorem Cycles.linear (hw : ClockMap tick edge) {u v : σ} {ps : List Packet}
    (cycles : Cycles tick u ps v) :
    Path edge u (linearize ps) v ∧ Ranked (hw.counter u) (linearize ps) (hw.counter v) := by
  induction cycles with
  | stop u => exact ⟨.stop u, rfl⟩
  | more h _ ih =>
    obtain ⟨x,y,a,b,c⟩ := hw.split h
    simp only [linearize, List.flatMap_cons]
    refine ⟨?_, (hw.tapped h).ranked.join ih.2⟩
    rw [Packet.events, List.append_assoc, List.append_assoc]
    exact a.prepend (b.prepend (c.prepend ih.1))

theorem Cycles.simulates {alu : ALU} {program : Image} (ok : Correct alu)
    (image : DecodedImage program) (hw : ClockMap tick edge) (map : LocalMap edge program)
    {u v : σ} {ps : List Packet} (cycles : Cycles tick u ps v)
    {m : Machine} {s : State} (related : map.relates u m) (start : StateOK m s)
    (mem : MemoryReady m s (linearize ps)) :
    let es := linearize ps
    hw.counter v = hw.counter u + BitVec.ofNat 64 es.length ∧
    (∀ i e, es[i]? = some e → e.order = ((hw.counter u).toNat + i) % 2^64) ∧
    ∃ z, Execution alu program m s es z ∧ run program es.length s = .ok () z ∧
      StateOK (es.foldl advance m) z ∧ map.relates v (es.foldl advance m) := by
  obtain ⟨path, ranks⟩ := cycles.linear hw
  exact ⟨ranks.count, fun i _ => ranks.at_index i,
    path.simulates ok image map related start mem⟩

end SailBridge.Sequence.Lanes
#print axioms SailBridge.Sequence.Lanes.Tapped.ranked
