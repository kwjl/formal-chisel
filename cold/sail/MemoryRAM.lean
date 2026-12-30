import Execution

/-! Byte-level refinement of aligned doubleword accesses at the generated
Sail RAM interface. The byte map is partial, so a load requires eight
initialized bytes. Stores can initialize previously absent storage. -/
noncomputable section
namespace SailBridge.Memory
open RVFI Sequence LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

abbrev Word := BitVec 64
abbrev Key := BitVec 61
abbrev Byte := BitVec 8

def byte (v : Word) (i : Nat) := v.extractLsb' (8 * i) 8
def baseOf (k : Key) := 8 * k.toNat
def Initialized (s : State) (k : Key) :=
  ∀ i : Nat, i < 8 → ∃ b, s.mem[baseOf k + i]? = some b

def Coherent (m : Machine) (s : State) :=
  ∀ k i, i < 8 → ∀ b, s.mem[baseOf k + i]? = some b → b = byte (m.mem k) i

def put (s : State) (a : Nat) (d : Word) : State :=
  let x := s.mem.insert a (byte d 0)
  let x := x.insert (a+1) (byte d 1)
  let x := x.insert (a+2) (byte d 2)
  let x := x.insert (a+3) (byte d 3)
  let x := x.insert (a+4) (byte d 4)
  let x := x.insert (a+5) (byte d 5)
  let x := x.insert (a+6) (byte d 6)
  {s with mem := x.insert (a+7) (byte d 7)}

theorem write_word (s : State) (a d : Word) :
    write_ram .Write_plain (.Physaddr a) 8 d () s = .ok true (put s a.toNat d) := by
  rfl

theorem bytes_here (s : State) (a : Nat) (d : Word) (i : Nat) (h : i < 8) :
    (put s a d).mem[a + i]? = some (byte d i) := by
  simp only [put,Std.ExtHashMap.getElem?_insert,beq_iff_eq]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem bytes_away (s : State) (a : Nat) (d : Word) (x : Nat) (h : x < a ∨ a+8 ≤ x) :
    (put s a d).mem[x]? = s.mem[x]? := by
  simp only [put,Std.ExtHashMap.getElem?_insert,beq_iff_eq]
  repeat' rw [if_neg (by omega)]

theorem read_byte (s : State) (a : Nat) (b : Byte) (h : s.mem[a]? = some b) :
    (PreSail.readByte a : SailM Byte) s = .ok b s := by
  change s.mem.get? a = some b at h
  simp only [PreSail.readByte]
  have get_ok : (get : SailM State) s = .ok s s := rfl
  rw [bind_ok get_ok, h]
  rfl

theorem read_bytes (s : State) (a : Nat) (v : Word)
    (h : ∀ i : Nat, i < 8 → s.mem[a + i]? = some (byte v i)) :
    (PreSail.readBytes 8 a : SailM _) s = .ok (v,none) s := by
  simp only [PreSail.readBytes, bind_assoc]
  erw [bind_ok (read_byte _ _ _ (h 0 (by decide)))]
  erw [bind_ok (read_byte _ _ _ (h 1 (by decide)))]
  erw [bind_ok (read_byte _ _ _ (h 2 (by decide)))]
  erw [bind_ok (read_byte _ _ _ (h 3 (by decide)))]
  erw [bind_ok (read_byte _ _ _ (h 4 (by decide)))]
  erw [bind_ok (read_byte _ _ _ (h 5 (by decide)))]
  erw [bind_ok (read_byte _ _ _ (h 6 (by decide)))]
  erw [bind_ok (read_byte _ _ _ (h 7 (by decide)))]
  simp only [pure_bind]
  let combined : Word := byte v 7 ++ byte v 6 ++ byte v 5 ++ byte v 4 ++
    byte v 3 ++ byte v 2 ++ byte v 1 ++ byte v 0
  have eq : combined = v := by simp only [combined,byte]; bv_decide -structures -enums
  change EStateM.Result.ok (combined, none) s = _
  rw [eq]

theorem read_word (s : State) (a : Word) (v : Word)
    (h : ∀ i : Nat, i < 8 → s.mem[a.toNat + i]? = some (byte v i)) :
    read_ram .Read_plain (.Physaddr a) 8 false s = .ok (v,()) s := by
  simp only [read_ram, pure_bind, PreSail.sail_mem_read, bind_assoc]
  erw [bind_ok (read_bytes _ _ _ h)]
  rfl

theorem read_written (s : State) (a d : Word) :
    ∃ t, write_ram .Write_plain (.Physaddr a) 8 d () s = .ok true t ∧
      read_ram .Read_plain (.Physaddr a) 8 false t = .ok (d,()) t ∧
      ∀ x, (x < a.toNat ∨ a.toNat+8 ≤ x) → t.mem[x]? = s.mem[x]? := by
  exact ⟨_,write_word s a d,read_word _ _ _ (bytes_here _ _ _),bytes_away _ _ _⟩

end SailBridge.Memory
