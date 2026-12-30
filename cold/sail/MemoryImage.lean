import Memory

/-! Construct a Sail state for any finite set of initialized doublewords.
Unmapped words remain absent, as required by the partial Sail byte map. -/
noncomputable section
namespace SailBridge.Memory
open Sequence LeanRV64D LeanRV64D.Functions
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def setup (m : Machine) (keys : List Key) : State :=
  keys.foldr (fun k s => put s (baseOf k) (m.mem k)) (setupState m)

theorem seedMem (m : Machine) : (setupState m).mem = ∅ := by
  have same (s : State) (rs : List (BitVec 5)) :
      (populate m s rs).mem = s.mem := by
    induction rs generalizing s with
    | nil => rfl
    | cons r rs ih =>
      change (populate m (install r (m.reg r) s) rs).mem = _
      rw [ih]
      unfold install
      split <;> rfl
  exact same initialCSRs indices

theorem setup_bytes (m : Machine) (keys : List Key) (k : Key) (i : Nat) (hi : i < 8) :
    (setup m keys).mem[baseOf k + i]? =
      if k ∈ keys then some (byte (m.mem k) i) else none := by
  induction keys with
  | nil =>
    simp only [setup,List.foldr_nil,seedMem]
    simp
  | cons j keys ih =>
    simp only [setup,List.foldr_cons]
    by_cases h : k = j
    · subst j; simp [bytes_here _ _ _ i hi]
    · rw [bytes_away _ _ _ _ (separated k j h i hi)]
      simpa [h,setup] using ih

theorem setup_ok (m : Machine) (keys : List Key) (zero : m.reg 0 = 0) :
    StateOK m (setup m keys) ∧ Coherent m (setup m keys) ∧
      ∀ k ∈ keys, Initialized (setup m keys) k := by
  have st : StateOK m (setup m keys) := by
    induction keys with
    | nil => exact setupState_ok m zero
    | cons j keys ih =>
      simp only [setup,List.foldr_cons]
      obtain ⟨p,r,pc,n⟩ := ih
      exact ⟨⟨p.machine,p.cfg,p.compressed⟩,r,pc,n⟩
  refine ⟨st,?_,?_⟩
  · intro k i hi b hb
    rw [setup_bytes _ _ _ i hi] at hb
    split at hb
    · exact Option.some.inj hb.symm
    · contradiction
  · intro k mem i hi
    exact ⟨_,(setup_bytes _ _ _ i hi).trans (if_pos mem)⟩

theorem setupRead (m : Machine) (keys : List Key) (zero : m.reg 0 = 0) (a : Word)
    (present : index a ∈ keys) (h : aligned a 3 = true) :
    read_ram .Read_plain (.Physaddr a) 8 false (setup m keys) =
      .ok (m.mem (index a),()) (setup m keys) := by
  obtain ⟨_,ok,init⟩ := setup_ok m keys zero
  exact get_word ok (init _ present) h

theorem agree {m n : Machine} {s : State}
    (left : Coherent m s) (right : Coherent n s) (k : Key) (init : Initialized s k) :
    m.mem k = n.mem k := by
  have h (i : Nat) (hi : i < 8) : byte (m.mem k) i = byte (n.mem k) i := by
    obtain ⟨b,hb⟩ := init i hi
    exact (left _ _ hi b hb).symm.trans (right _ _ hi b hb)
  have b0 := h 0 (by decide)
  have b1 := h 1 (by decide)
  have b2 := h 2 (by decide)
  have b3 := h 3 (by decide)
  have b4 := h 4 (by decide)
  have b5 := h 5 (by decide)
  have b6 := h 6 (by decide)
  have b7 := h 7 (by decide)
  simp only [byte] at *
  bv_decide -structures -enums

-- setupState contains just the register profile. Keep the platform
-- registers of any independently configured Sail state for execution.
def seed (s : State) (m : Machine) (keys : List Key) : State :=
  {s with mem := (setup m keys).mem}

theorem seed_ok (s : State) (m : Machine) (keys : List Key) (start : StateOK m s) :
    StateOK m (seed s m keys) ∧ Coherent m (seed s m keys) ∧
      ∀ k ∈ keys, Initialized (seed s m keys) k := by
  have zero : m.reg 0 = 0 := Option.some.inj (start.regs 0).symm
  obtain ⟨_,coherent,init⟩ := setup_ok m keys zero
  obtain ⟨p,r,pc,n⟩ := start
  exact ⟨⟨⟨p.machine,p.cfg,p.compressed⟩,r,pc,n⟩,coherent,init⟩

end SailBridge.Memory
