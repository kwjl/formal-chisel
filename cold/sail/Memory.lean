import MemoryRAM

/-! Refine flat aligned LD/SD retirements using Sail's physical byte map.
The translation contract relates two calls, without specifying either
the read result or the post-store contents. -/
noncomputable section
namespace SailBridge.Memory
open RVFI Sequence LeanRV64D LeanRV64D.Functions
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def FlatRead (s : State) (e : Event) (a : Word) :=
  ∀ (v : Word) t, read_ram .Read_plain (.Physaddr a) 8 false s = .ok (v,()) t →
    vmem_read (base e) (sign_extend (m := 64) (immediate e)) 8 (.Load .Data)
      false false false s = .ok (.Ok v) t

def FlatWrite (s : State) (e : Event) (a : Word) :=
  ∀ (v : Word) t, write_ram .Write_plain (.Physaddr a) 8 v () s = .ok true t →
    vmem_write (base e) (sign_extend (m := 64) (storeImm e)) 8 v (.Store .Data)
      false false false s = .ok (.Ok true) t

def Access (m : Machine) (s : State) (e : Event) :=
  match effect m e with
  | .load a _ => e.size = 3 ∧ Initialized s (index a) ∧ FlatRead s e a
  | .store a _ => e.size = 3 ∧ FlatWrite s e a
  | _ => True

def Covered (s t : State) := ∀ k, Initialized s k → Initialized t k

theorem base_ok (a : Word) (h : aligned a 3 = true) :
    lane a = 0 ∧ baseOf (index a) = a.toNat := by
  have eq : lane a = 0 ∧ (index a).append 0#3 = a := by
    simp only [lane,aligned,index] at *
    bv_decide -structures -enums
  have n := congrArg BitVec.toNat eq.2
  refine ⟨eq.1,?_⟩
  erw [BitVec.toNat_append] at n
  simp [Nat.shiftLeft_eq,Nat.mul_comm,baseOf] at n ⊢
  exact n

theorem same (s t : State) (m : Machine) (e : Event)
    (ok : Coherent m s) (noWrite : e.wmask = 0) (mem : t.mem = s.mem) :
    Coherent (advance m e) t ∧ Covered s t := by
  simp only [Coherent,advance,noWrite,true_or,if_true,mem,Covered,Initialized]
  exact ⟨ok,fun _ h => h⟩

theorem separated (k j : Key) (ne : k ≠ j) (i : Nat) (h : i < 8) :
    baseOf k + i < baseOf j ∨ baseOf j + 8 ≤ baseOf k + i := by
  have n : k.toNat ≠ j.toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
  unfold baseOf
  omega

theorem stored (s : State) (m : Machine) (e : Event) (a d : Word)
    (ok : Coherent m s) (size : e.size = 3) (align : aligned a 3 = true)
    (addr : e.addr = a) (data : e.wdata = d) (nz : e.wmask ≠ 0) :
    let t := put s a.toNat d
    Coherent (advance m e) t ∧ Covered s t ∧ Initialized t (index a) := by
  intro t
  obtain ⟨zero,base⟩ := base_ok a align
  have new : (advance m e).mem (index a) = d := by
    simp only [advance,addr,data,size,zero,ne_eq,not_true_eq_false,or_false,nz,
      RVFI.extend]
    bv_decide -structures -enums
  have here (i : Nat) (hi : i < 8) : t.mem[baseOf (index a) + i]? = some (byte d i) := by
    rw [base]; exact bytes_here _ _ _ _ hi
  have away (k : Key) (ne : k ≠ index a) (i : Nat) (hi : i < 8) :
      t.mem[baseOf k + i]? = s.mem[baseOf k + i]? := by
    apply bytes_away
    rw [← base]; exact separated _ _ ne i hi
  have full : Initialized t (index a) := fun i hi => ⟨_,here i hi⟩
  refine ⟨?_,?_,full⟩
  · intro k i hi b hb
    by_cases ne : k = index a
    · subst k
      rw [new]
      exact Option.some.inj (hb.symm.trans (here i hi))
    · rw [untouched _ _ _ (by rw [addr]; exact ne)]
      rw [away k ne i hi] at hb
      exact ok k i hi b hb
  · intro k init
    by_cases ne : k = index a
    · subst k; exact full
    · intro i hi
      rw [away k ne i hi]
      exact init i hi

theorem get_word {s : State} {m : Machine} {a : Word}
    (ok : Coherent m s) (ready : Initialized s (index a)) (align : aligned a 3 = true) :
    read_ram .Read_plain (.Physaddr a) 8 false s = .ok (m.mem (index a),()) s := by
  apply read_word
  intro i hi
  obtain ⟨b,h⟩ := ready i hi
  rw [← (base_ok a align).2, h,ok _ _ hi b h]

theorem load_data (m : Machine) (e : Event) (a d : Word)
    (ef : effect m e = .load a d) (size : e.size = 3) (align : aligned a 3 = true) :
    d = m.mem (index a) := by
  unfold effect at ef
  generalize decode e.insn = op at ef
  cases op <;> simp only [predict] at ef
  case ld =>
    cases ef
    rw [(base_ok _ align).1, size]
    simp [RVFI.extend]
  case bne => split at ef <;> cases ef
  all_goals cases ef

theorem payload_full (d : Word) : payload d 3 = d := by
  change d.extractLsb' 0 64 = d
  simp

theorem pre (s : State) (m : Machine) (e : Event) (profile : Profile s)
    (ok : Coherent m s) (legal : matchesEffect m e (effect m e) = true)
    (allowed : Access m s e) :
    ∃ t, Stage e s t (effect m e) ∧ Coherent (advance m e) t ∧ Covered s t ∧
      (e.wmask ≠ 0 → Initialized t (index e.addr)) := by
  unfold Access at allowed
  generalize eq : effect m e = x at allowed legal ⊢
  cases x
  case load a d =>
    obtain ⟨size,init,flat⟩ := allowed
    have pair := Bool.and_eq_true_iff.mp legal
    have align : aligned a 3 = true := by rw [← size]; exact pair.1
    have noWrite : e.wmask = 0 := congrArg Event.wmask (of_decide_eq_true pair.2)
    have data := load_data m e a d eq size align
    have mem := flat _ _ (get_word ok init align)
    have stage : Stage e s s (.load a d) := by
      refine ⟨?_,fun _ => rfl,profile,rfl⟩
      simp only [Platform,read,data]
      rw [size,payload_full]
      exact mem
    obtain ⟨ram,cover⟩ := same s s m e ok noWrite rfl
    exact ⟨s,stage,ram,cover,fun ne => False.elim (ne noWrite)⟩
  case store a d =>
    obtain ⟨size,flat⟩ := allowed
    have pair := Bool.and_eq_true_iff.mp legal
    have align : aligned a 3 = true := by rw [← size]; exact pair.1
    have addr : e.addr = a := congrArg Event.addr (of_decide_eq_true pair.2)
    have data : e.wdata = RVFI.extend d e.size true := congrArg Event.wdata (of_decide_eq_true pair.2)
    have mask : e.wmask = bytes e.size := congrArg Event.wmask (of_decide_eq_true pair.2)
    have nz : e.wmask ≠ 0 := by rw [mask,size]; decide
    rw [size] at data
    obtain ⟨ram,cover,full⟩ := stored s m e a d ok size align addr data nz
    have mem := flat d _ (write_word s a d)
    have stage : Stage e s (put s a.toNat d) (.store a d) := by
      refine ⟨?_,fun _ => rfl, ⟨profile.machine,profile.cfg,profile.compressed⟩, rfl⟩
      simp only [Platform]
      rw [size,payload_full]
      exact mem
    exact ⟨_,stage,ram,cover,fun _ => by rw [addr]; exact full⟩
  case jump target =>
    have noWrite : e.wmask = 0 := congrArg Event.wmask (of_decide_eq_true (Bool.and_eq_true_iff.mp legal).2)
    let t : State := {s with regs := s.regs.insert .nextPC target}
    obtain ⟨ram,cover⟩ := same s t m e ok noWrite rfl
    exact ⟨t,rfl,ram,cover,fun ne => False.elim (ne noWrite)⟩
  case bad => contradiction
  all_goals
    have noWrite : e.wmask = 0 := congrArg Event.wmask (of_decide_eq_true legal)
    obtain ⟨ram,cover⟩ := same s s m e ok noWrite rfl
    exact ⟨s,rfl,ram,cover,fun ne => False.elim (ne noWrite)⟩

theorem preserve {m : Machine} {s : State} {e : Event}
    (start : StateOK m s) (ram : Coherent m s)
    (legal : matchesEffect m e (effect m e) = true) (allowed : Access m s e) :
    ∃ t, Stage e s t (effect m e) ∧
      Coherent (advance m e) (nextState (install e.rd e.value t)) ∧
      Covered s (nextState (install e.rd e.value t)) ∧
      (e.wmask ≠ 0 → Initialized (nextState (install e.rd e.value t)) (index e.addr)) := by
  obtain ⟨t,stage,ok,cover,full⟩ := pre s m e start.profile ram legal allowed
  refine ⟨t,stage,?_⟩
  unfold install
  split <;> exact ⟨ok,cover,full⟩

theorem step {m : Machine} {s : State} {e : Event}
    (start : StateOK m s) (ram : Coherent m s)
    (legal : matchesEffect m e (effect m e) = true) (allowed : Access m s e) :
    ∃ t, Stage e s t (effect m e) ∧ Coherent (advance m e) (nextState (install e.rd e.value t)) := by
  obtain ⟨t,stage,ok,_⟩ := preserve start ram legal allowed
  exact ⟨t,stage,ok⟩

end SailBridge.Memory
