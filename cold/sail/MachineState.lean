import Decode

/-! A concrete adapter for Sail's PC and nextPC protocol. We model
    nontrapping 32-bit machine-mode steps without asynchronous changes. -/
noncomputable section
namespace SailBridge.Sequence
open RVFI LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

structure StateOK (m : Machine) (s : State) : Prop where
  profile : Profile s
  regs : Registers m s
  pc : s.regs.get? .PC = some m.pc
  next : s.regs.get? .nextPC = some (m.pc + 4)

def prepare (pc : BitVec 64) (s : State) : State :=
  {s with regs := (s.regs.insert .PC pc).insert .nextPC (pc + 4)}

def nextState (s : State) : State := prepare ((s.regs.get? .nextPC).getD 0) s

def advancePC : SailM Unit := do
  let target ← get_next_pc ()
  writeReg .PC target
  set_next_pc (target + 4)

theorem advancePC_ok (s : State) (pc : BitVec 64) (h : s.regs.get? .nextPC = some pc) :
    advancePC s = .ok () (nextState s) := by
  unfold advancePC get_next_pc nextState
  rw [bind_ok (read_reg h), h]
  rfl

private theorem special : ∀ k, intReg k ≠ .PC ∧ intReg k ≠ .nextPC ∧
    intReg k ≠ .cur_privilege ∧ intReg k ≠ .mseccfg ∧ intReg k ≠ .misa := by decide

private theorem different {s : State} {r k : Register} (ne : r ≠ k) (v : RegisterType r) :
    (s.regs.insert r v).get? k = s.regs.get? k := by
  simp [Std.ExtDHashMap.get?_insert, ne]

private theorem install_other {s : State} (d : BitVec 5) (v : BitVec 64)
    {k : Register} (ne : intReg d ≠ k) :
    (install d v s).regs.get? k = s.regs.get? k := by
  unfold install
  split
  · rfl
  · exact different ne _

theorem Profile.install {s : State} (p : Profile s) (k : BitVec 5) (v : BitVec 64) :
    Profile (Sequence.install k v s) := by
  obtain ⟨_,_,machine,cfg,misa⟩ := special k
  obtain ⟨csr, ok, bit⟩ := p.compressed
  exact ⟨(install_other k v machine).trans p.machine, (install_other k v cfg).trans p.cfg,
    csr, (install_other k v misa).trans ok, bit⟩

theorem install_next {s : State} (d : BitVec 5) (v : BitVec 64) :
    (install d v s).regs.get? .nextPC = s.regs.get? .nextPC :=
  install_other d v (special d).2.1

theorem prepare_regs (pc : BitVec 64) (s : State) : Preserves s (prepare pc s) := by
  intro k
  unfold readX prepare
  simp [Std.ExtDHashMap.get?_insert, Ne.symm (special k).1, Ne.symm (special k).2.1]

theorem Profile.prepare {s : State} (p : Profile s) (pc : BitVec 64) :
    Profile (Sequence.prepare pc s) := by
  obtain ⟨csr, ok, bit⟩ := p.compressed
  refine ⟨?_, ?_, csr, ?_, bit⟩
  all_goals simp [Sequence.prepare, Std.ExtDHashMap.get?_insert, ok, p.machine, p.cfg]

theorem prepared {s : State} (m : Machine) (p : Profile s) (r : Registers m s) :
    StateOK m (prepare m.pc s) := by
  refine ⟨p.prepare _, preserved _ _ _ r (prepare_regs _ _), ?_, ?_⟩
  all_goals simp [prepare, Std.ExtDHashMap.get?_insert]

theorem redirected {s : State} (p : Profile s) (target : BitVec 64) :
    let t : State := {s with regs := s.regs.insert .nextPC target}
    Preserves s t ∧ Profile t ∧ t.regs.get? .nextPC = some target := by
  obtain ⟨csr, ok, bit⟩ := p.compressed
  refine ⟨?_, ⟨?_, ?_, csr, ?_, bit⟩, ?_⟩
  · intro k
    simp [readX, Std.ExtDHashMap.get?_insert, Ne.symm (special k).2.1]
  all_goals simp [Std.ExtDHashMap.get?_insert, ok, p.machine, p.cfg]

-- An actual starting register map. No symbolic assumption about the
-- existence of a model state satisfying our reset relation is needed.
def initialCSRs : State :=
  ⟨(((∅ : Std.ExtDHashMap Register RegisterType).insert .cur_privilege .Machine).insert
    .mseccfg 0).insert .misa 0x800000000014112d, (), ∅, (), 0, #[]⟩

private theorem initial_profile : Profile initialCSRs := by
  refine ⟨?_, ?_, 0x800000000014112d, ?_, rfl⟩
  all_goals simp [initialCSRs, Std.ExtDHashMap.get?_insert]

def populate (m : Machine) (s : State) (ks : List (BitVec 5)) :=
  ks.foldl (fun t k => install k (m.reg k) t) s

private theorem populate_profile (m : Machine) (s : State) (ks : List (BitVec 5))
    (p : Profile s) : Profile (populate m s ks) := by
  induction ks generalizing s with
  | nil => exact p
  | cons k ks ih => exact ih _ (p.install _ _)

private theorem populate_read (m : Machine) (s : State) (ks : List (BitVec 5)) (j : BitVec 5)
    (nz : j ≠ 0) :
    readX j (populate m s ks) = if j ∈ ks then some (m.reg j) else readX j s := by
  induction ks generalizing s with
  | nil => simp [populate]
  | cons k ks ih =>
    change readX j (populate m (install k (m.reg k) s) ks) = _
    rw [ih, installed]
    by_cases same : k = j
    · subst k; rw [if_pos (And.intro nz (Eq.refl j))]; simp
    · simp [same, Ne.symm same]

def indices := (List.range 32).map (BitVec.ofNat 5)

def setupState (m : Machine) := prepare m.pc (populate m initialCSRs indices)

theorem setupState_ok (m : Machine) (zero : m.reg 0 = 0) : StateOK m (setupState m) := by
  apply prepared _ (populate_profile _ _ _ initial_profile)
  intro k
  by_cases h : k = 0
  · subst k; rw [zero]; rfl
  · have ks : k ∈ indices := by
      apply List.mem_map.mpr
      exact ⟨k.toNat, List.mem_range.mpr k.isLt, by simp⟩
    rw [populate_read _ _ _ _ h, if_pos ks]

theorem reset_ok : StateOK reset (setupState reset) := setupState_ok _ rfl
end SailBridge.Sequence
