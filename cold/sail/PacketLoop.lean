import Lanes

/-! Constructive use of the three-lane contract. This transition
    system batches the ALU loop according to an arbitrary stream of masks.
    The visible order wraps while the internal count remains unbounded. -/
noncomputable section
namespace SailBridge.Sequence.PacketLoop
open RVFI LeanRV64D LeanRV64D.Functions Lanes

abbrev Counter := Loop.Counter

def low (q : Counter) := BitVec.ofNat 64 q.order
def normalize (q : Counter) : Counter := {q with order := (low q).toNat}
def payload (alu : ALU) (q : Counter) := Loop.event alu (normalize q)

inductive micro (alu : ALU) : Edge Counter
  | idle (q) : micro alu q none q
  | retire (q) : micro alu q (some (payload alu q)) (Loop.tick alu q)

variable {alu : ALU}

def projection (ok : Correct alu) : LocalMap (micro alu) Loop.program where
  relates q m := m = Loop.view q
  idle h r := by cases h; exact r
  retire {u _ m _} h r := by
    cases h
    have step := (Loop.mapping ok).retire (.fire (normalize u)) (m := m) r
    exact step

def lane (alu : ALU) (r : BitVec 3) (j : Nat) (q : Counter) : Counter :=
  if r.getLsbD j then Loop.tick alu q else q

def packet (alu : ALU) (q : Counter) (r : BitVec 3) : Packet :=
  let b := lane alu r 0 q
  let c := lane alu r 1 b
  ⟨r, payload alu q, payload alu b, payload alu c⟩

def after (alu : ALU) (q : Counter) (r : BitVec 3) :=
  lane alu r 2 (lane alu r 1 (lane alu r 0 q))

inductive clock (alu : ALU) : Tick Counter
  | sample (q r) : clock alu q (packet alu q r) (after alu q r)

private theorem hold (q : Counter) (r : BitVec 3) (j : Nat) :
    Slot (micro alu) r j (payload alu q) q (lane alu r j q) := by
  unfold Slot lane
  split
  · exact .retire q
  · exact Or.inr (.idle q)

private theorem ordinal (q : Counter) : (payload alu q).order = (low q).toNat := by
  unfold payload Loop.event
  split <;> rfl

private theorem lane_count (q : Counter) (r : BitVec 3) (j : Nat) :
    low (lane alu r j q) = low q + RVFIOrder.inc r j := by
  unfold lane RVFIOrder.inc
  split
  · exact BitVec.ofNat_add _ _
  · exact (BitVec.add_zero _).symm

private theorem connected (q : Counter) (r : BitVec 3) :
    Tapped (low q) (packet alu q r) (low (after alu q r)) := by
  obtain ⟨a,b,c,d⟩ := RVFIOrder.ranks 0 r (low q)
  refine ⟨fun _ => (ordinal q).trans (congrArg BitVec.toNat a.symm), ?_, ?_, ?_⟩
  · intro _
    exact (ordinal _).trans (congrArg BitVec.toNat ((lane_count _ _ _).trans b.symm))
  · intro _
    have eq : low (lane alu r 1 (lane alu r 0 q)) =
        low q + RVFIOrder.inc r 0 + RVFIOrder.inc r 1 := by rw [lane_count, lane_count]
    exact (ordinal _).trans (congrArg BitVec.toNat (eq.trans c.symm))
  · unfold after
    rw [lane_count, lane_count, lane_count]
    exact d.symm

def hardware (alu : ALU) : ClockMap (clock alu) (micro alu) where
  counter := low
  tapped h := by cases h; exact connected _ _
  split h := by cases h; exact ⟨_, _, hold _ _ _, hold _ _ _, hold _ _ _⟩

def packets (alu : ALU) (q : Counter) : List (BitVec 3) → List Packet
  | [] => []
  | r :: rs => packet alu q r :: packets alu (after alu q r) rs

def final (alu : ALU) (q : Counter) (rs : List (BitVec 3)) := rs.foldl (after alu) q

theorem realizable (q : Counter) (rs : List (BitVec 3)) :
    Cycles (clock alu) q (packets alu q rs) (final alu q rs) := by
  induction rs generalizing q with
  | nil => exact .stop _
  | cons r rs ih => exact .more (.sample q r) (ih _)

private theorem no_mem (q : Counter) : pureWord (payload alu q).insn = true := by
  unfold payload Loop.event
  split
  · exact (by decide : pureWord 0xfe011ee3 = true)
  · exact (by decide : pureWord 0x002080b3 = true)

private theorem active_pure (q : Counter) (r : BitVec 3) (i : Nat) :
    (active r i (payload alu q)).all (fun e => pureWord e.insn) = true := by
  unfold active
  split
  · exact Bool.and_eq_true_iff.mpr ⟨no_mem q, rfl⟩
  · rfl

private theorem no_memory (q : Counter) (rs : List (BitVec 3)) :
    (linearize (packets alu q rs)).all (fun e => pureWord e.insn) = true := by
  induction rs generalizing q with
  | nil => rfl
  | cons r rs ih =>
    simp only [linearize, packets, List.flatMap_cons, List.all_append, Packet.events,
      packet, active_pure, Bool.true_and]
    exact ih _

theorem any_masks (ok : Correct alu) (q : Counter) (rs : List (BitVec 3)) :
    let es := linearize (packets alu q rs)
    low (final alu q rs) = low q + BitVec.ofNat 64 es.length ∧
    (∀ i e, es[i]? = some e → e.order = ((low q).toNat + i) % 2^64) ∧
    ∃ z, Execution alu Loop.program (Loop.view q) (setupState (Loop.view q)) es z ∧
      run Loop.program es.length (setupState (Loop.view q)) = .ok () z ∧
      StateOK (Loop.view (final alu q rs)) z := by
  have source := setupState_ok (Loop.view q) rfl
  obtain ⟨count, rank, z, history, ran, out, rel⟩ :=
    (realizable q rs).simulates ok Loop.decoded (hardware alu) (projection ok)
      rfl source (pure_ready (no_memory q rs) _ _)
  change (linearize (packets alu q rs)).foldl advance (Loop.view q) =
    Loop.view (final alu q rs) at rel
  exact ⟨count, rank, z, history, ran, rel ▸ out⟩

def singleLane (rs : List Bool) : List (BitVec 3) :=
  rs.map fun valid => if valid then 1 else 0

end SailBridge.Sequence.PacketLoop
