import BRCoherence
import BoomFreshQueue

/-! The shared cache's reference RAM changes at the serialized command
edge. Reflect accepted masked writes as a sequence of physical Sail byte
writes. An arbitrary watched byte either retains its initial value or
comes from the latest accepted write covering that byte. -/
noncomputable section
namespace SailBridge.BoomRefill
open NativeSystem LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev Key := BitVec 28
abbrev Lane := BitVec 4
abbrev Beat := BitVec 128
abbrev Byte := BitVec 8

def location (k : Key) (j : Lane) := 16 * k.toNat + j.toNat
def enabled (u : Cache.Inputs) (j : Lane) := (u.mask >>> j).extractLsb' 0 1 = 1
def touched (u : Cache.Inputs) (k : Key) (j : Lane) :=
  Cache.Store u ∧ k = Cache.sector u.addr ∧ enabled u j

instance (u : Cache.Inputs) (j : Lane) : Decidable (enabled u j) := by
  unfold enabled
  infer_instance

instance (u : Cache.Inputs) (k : Key) (j : Lane) : Decidable (touched u k j) := by
  unfold touched
  infer_instance

-- A symbolic location and serializer. The same physical sector may
-- be rewritten with different masks by consecutive unrelated clients.
theorem update (m : Cache.RAM) (u : Cache.Inputs) (k : Key) (j : Lane) :
    Cache.lane (Cache.commit m u k) j =
      if touched u k j then Cache.lane u.writeData j else Cache.lane (m k) j := by
  unfold Cache.commit
  split
  · rename_i h
    rw [Cache.merge_byte]
    split
    · rename_i yes
      rw [if_pos (show touched u k j from ⟨h.1,h.2,yes⟩)]
    · rename_i no
      rw [if_neg (show ¬touched u k j from fun z => no z.2.2)]
  · rename_i h
    rw [if_neg (fun e => h ⟨e.1,e.2.1⟩)]

def Origin (x : Cache.Trace) (k : Key) (j : Lane) (t : Nat) (v : Byte) :=
  ((∀ r < t, ¬touched (x.c r) k j) ∧ v = Cache.lane (x.ram 0 k) j) ∨
  (∃ w < t, touched (x.c w) k j ∧ (∀ r, w < r → r < t → ¬touched (x.c r) k j) ∧
     v = Cache.lane (x.c w).writeData j)

theorem latest (x : Cache.Trace) (k : Key) (j : Lane) (t : Nat) :
    Origin x k j t (Cache.lane (x.ram t k) j) := by
  induction t with
  | zero => exact .inl ⟨fun _ h => by omega,rfl⟩
  | succ t ih =>
    rw [x.ramStep,update]
    split
    next h => exact .inr ⟨t,by omega,h,fun _ _ _ => by omega,rfl⟩
    next h =>
      rcases ih with ⟨none,eq⟩|⟨w,lt,yes,none,eq⟩
      · refine .inl ⟨?_,eq⟩
        intro r hr
        by_cases e : r = t
        · subst r; exact h
        exact none r (by omega)
      · refine .inr ⟨w,by omega,yes,?_,eq⟩
        intro r lo hi
        by_cases e : r = t
        · subst r; exact h
        exact none r lo (by omega)

def poke (s : State) (k : Key) (j : Lane) (v : Byte) :=
  {s with mem := s.mem.insert (location k j) v}

theorem physical (s : State) (k : Key) (j : Lane) (v : Byte) :
    write_ram .Write_plain (.Physaddr (BitVec.ofNat 64 (location k j))) 1 v () s =
      .ok true (poke s k j v) := by
  have eq : (BitVec.ofNat 64 (location k j)).toNat = location k j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    unfold location
    omega
  have h (a : BitVec 64) :
      write_ram .Write_plain (.Physaddr a) 1 v () s =
        .ok true (Memory.Scalar.putN s a.toNat v 1) := by rfl
  rw [h]
  rw [eq]
  simp [Memory.Scalar.putN,poke]

def bytes (s : State) (u : Cache.Inputs) : Nat → State
  | 0 => s
  | i+1 =>
    let j := BitVec.ofNat 4 i
    let a := Cache.sector u.addr
    let p := bytes s u i
    if touched u a j then poke p a j (Cache.lane u.writeData j) else p

-- Exact writePrefix effect, including all bytes outside the selected beat.
theorem writePrefix (s : State) (u : Cache.Inputs) (k : Key) (j : Lane) (n : Nat) (hn : n ≤ 16) :
    (bytes s u n).mem[location k j]? =
      if j.toNat < n ∧ touched u k j then some (Cache.lane u.writeData j)
      else s.mem[location k j]? := by
  induction n with
  | zero => simp [bytes]
  | succ n ih =>
    have num : (BitVec.ofNat 4 n).toNat = n := Nat.mod_eq_of_lt (by omega)
    by_cases same : location (Cache.sector u.addr) (BitVec.ofNat 4 n) = location k j
    · have eq : Cache.sector u.addr = k := by
        apply BitVec.eq_of_toNat_eq
        unfold location at same
        omega
      have which : j = BitVec.ofNat 4 n := by
        apply BitVec.eq_of_toNat_eq
        unfold location at same
        omega
      subst k j
      simp only [bytes,num,Nat.lt_succ_self,true_and]
      split
      · simp [poke]
      · rw [ih (by omega)]
        simp [num]
    · rw [bytes]
      have cond : (j.toNat < n+1 ∧ touched u k j) ↔ (j.toNat < n ∧ touched u k j) := by
        constructor
        · rintro ⟨lt,h⟩
          refine ⟨?_,h⟩
          by_cases ge : j.toNat < n
          · exact ge
          exfalso
          apply same
          rw [← h.2.1]
          unfold location
          omega
        · exact fun h => ⟨by omega,h.2⟩
      simp only [cond,← ih (by omega)]
      split
      · simp [poke,Std.ExtHashMap.getElem?_insert,same]
      · rfl

def run (x : Cache.Trace) (s : State) : Nat → State
  | 0 => s
  | t+1 => bytes (run x s t) (x.c t) 16

def Mirrors (s : State) (k : Key) (b : Beat) :=
  ∀ j : Lane, s.mem[location k j]? = some (Cache.lane b j)

theorem mirror (x : Cache.Trace) (k : Key) (s : State) (initial : Mirrors s k (x.ram 0 k)) (t : Nat) :
    Mirrors (run x s t) k (x.ram t k) := by
  induction t with
  | zero => exact initial
  | succ t ih =>
    intro j
    rw [run,writePrefix _ _ _ _ _ (by decide),x.ramStep,update,ih]
    have small : j.toNat < 16 := j.isLt
    by_cases h : touched (x.c t) k j <;> simp [small,h]

-- The state transformer above agrees with a sequence of generated
-- write_ram actions. A mask can select any subset of the 16 bytes.
def byteProgram (u : Cache.Inputs) : Nat → SailM Unit
  | 0 => pure ()
  | i+1 => do
    byteProgram u i
    let j := BitVec.ofNat 4 i
    let k := Cache.sector u.addr
    if touched u k j then
      let _ ← write_ram .Write_plain (.Physaddr (BitVec.ofNat 64 (location k j)))
        1 (Cache.lane u.writeData j) ()
      pure ()
    else pure ()

theorem executes (s : State) (u : Cache.Inputs) (i : Nat) :
    byteProgram u i s = .ok () (bytes s u i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [byteProgram,Sequence.bind_ok ih,bytes]
    by_cases h : touched u (Cache.sector u.addr) (BitVec.ofNat 4 i)
    · simp only [h,if_true,Sequence.bind_ok (physical _ _ _ _)]
      rfl
    · simp only [h,if_false]
      rfl

def serialize (x : Cache.Trace) : Nat → SailM Unit
  | 0 => pure ()
  | t+1 => do
    serialize x t
    byteProgram (x.c t) 16

theorem serialized (x : Cache.Trace) (s : State) (t : Nat) :
    serialize x t s = .ok () (run x s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [serialize,Sequence.bind_ok ih,run]
    exact executes _ _ _

-- One possible initialization for an arbitrary physical image. Other
-- sectors need no initialization to establish the watched byte theorem.
def seed (x : Cache.Trace) (s : State) (k : Key) :=
  Memory.Scalar.putN s (16 * k.toNat) (x.ram 0 k) 16

theorem seeded (x : Cache.Trace) (s : State) (k : Key) :
    Mirrors (seed x s k) k (x.ram 0 k) := by
  intro j
  have ix (b : Beat) : b.extractLsb' (8 * j.toNat) 8 = Cache.lane b j := by
    have eq : 8 * j.toNat = (j.setWidth 128 <<< 3).toNat := by
      simp [BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.shiftLeft_eq]
      omega
    rw [eq]
    simp [Cache.lane,BitVec.extractLsb']
  rw [seed,Memory.Scalar.contents,location,if_pos (by omega),Nat.add_sub_cancel_left,ix]

end SailBridge.BoomRefill
