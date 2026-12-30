import Memory

/-! Move the virtual-to-physical platform hypothesis below Sail's
source register read, effective address adder and pointer-mask transform. -/
noncomputable section
namespace SailBridge.Memory
open Sequence RVFI LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def AddrRead (s : State) (a : Word) :=
  ∀ (v : Word) t, read_ram .Read_plain (.Physaddr a) 8 false s = .ok (v,()) t →
    vmem_read_addr (.Virtaddr a) 8 (.Load .Data) false false false s = .ok (.Ok v) t

def AddrWrite (s : State) (a : Word) :=
  ∀ (v : Word) t, write_ram .Write_plain (.Physaddr a) 8 v () s = .ok true t →
    vmem_write_addr (.Virtaddr a) 8 v (.Store .Data) false false false s = .ok (.Ok true) t

def kind (store : Bool) : MemoryAccessType mem_payload :=
  if store then .Store .Data else .Load .Data

theorem transform (s : State) (profile : Profile s)
    (status : s.regs.get? .mstatus = some 0) (store : Bool) (a : Word) :
    transform_effective_address (.Virtaddr a) (kind store) s = .ok (.Virtaddr a) s := by
  have priv : effectivePrivilege (kind store) 0 .Machine = pure .Machine := by
    cases store <;> rfl
  have length : get_pmlen (kind store) .Machine s = .ok 0 s := by
    simp only [get_pmlen,is_pmm_applicable,get_pmm,bind_assoc,bind_ok (read_reg status),pure_bind]
    split
    · rw [bind_ok (read_reg profile.cfg)]
      rfl
    · rfl
  simp only [transform_effective_address,bind_ok (read_reg status),
    bind_ok (read_reg profile.machine),priv,pure_bind,bind_ok length]
  have masked : pm_transform_PA (.Virtaddr a) 0 = .Virtaddr a := by
    change virtaddr.Virtaddr ((a.extractLsb' 0 64).zeroExtend 64) = _
    simp
  exact congrArg (fun x => EStateM.Result.ok x s) masked

theorem source (s : State) (m : Machine) (ok : StateOK m s)
    (status : s.regs.get? .mstatus = some 0) (store : Bool) (e : Event) (imm : BitVec 12) :
    get_transformed_data_addr (base e) (sign_extend (m := 64) imm) (kind store) 8 s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (x m e + imm.signExtend 64))) s := by
  have r : rX_bits (base e) s = .ok (x m e) s := read_eq _ _ _ (ok.regs _)
  simp only [get_transformed_data_addr,ext_data_get_addr,bind_assoc,bind_ok r,pure_bind,
    bind_ok (transform s ok.profile status store _)]
  rfl

private theorem lifted {α β : Type} (a : SailM α) :
    ExceptT.run (liftM a : SailME β α) = (a >>= fun x => pure (Except.ok x)) := by rfl

theorem flatRead (s : State) (m : Machine) (ok : StateOK m s)
    (status : s.regs.get? .mstatus = some 0) (e : Event)
    (read : AddrRead s (x m e + (immediate e).signExtend 64)) :
    FlatRead s e (x m e + (immediate e).signExtend 64) := by
  intro v t h
  have addr := source s m ok status false e (immediate e)
  change get_transformed_data_addr _ _ (.Load .Data) _ _ = _ at addr
  simp only [vmem_read,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,
    bind_assoc,lifted,pure_bind,bind_ok addr,ExceptT.run_pure,bind_ok (read v t h)]
  rfl

theorem flatWrite (s : State) (m : Machine) (ok : StateOK m s)
    (status : s.regs.get? .mstatus = some 0) (e : Event)
    (write : AddrWrite s (x m e + (storeImm e).signExtend 64)) :
    FlatWrite s e (x m e + (storeImm e).signExtend 64) := by
  intro v t h
  have addr := source s m ok status true e (storeImm e)
  change get_transformed_data_addr _ _ (.Store .Data) _ _ = _ at addr
  simp only [vmem_write,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,
    bind_assoc,lifted,pure_bind,bind_ok addr,ExceptT.run_pure,bind_ok (write v t h)]
  rfl

def Plain (m : Machine) (s : State) (e : Event) :=
  match decode e.insn with
  | .ld =>
    let a := x m e + (immediate e).signExtend 64
    s.regs.get? .mstatus = some 0 ∧ e.size = 3 ∧ Initialized s (index a) ∧ AddrRead s a
  | .st =>
    let a := x m e + (storeImm e).signExtend 64
    s.regs.get? .mstatus = some 0 ∧ e.size = 3 ∧ AddrWrite s a
  | _ => True

theorem access {s : State} {m : Machine} {e : Event}
    (ok : StateOK m s) (plain : Plain m s e) : Access m s e := by
  unfold Access effect
  unfold Plain at plain
  generalize decode e.insn = op at *
  cases op
  case ld =>
    obtain ⟨status,size,init,read⟩ := plain
    exact ⟨size,init,flatRead _ _ ok status e read⟩
  case st =>
    obtain ⟨status,size,write⟩ := plain
    exact ⟨size,flatWrite _ _ ok status e write⟩
  case bne => by_cases h : (x m e != y m e) = true <;> simp [predict,h]
  all_goals trivial


-- Two generated instruction bodies. The store can target an absent
-- word and initialize every byte required by the subsequent load.
-- These bodies do not include fetch or the next-PC update.
theorem store_load (m : Machine) (s : State) (ok : StateOK m s)
    (status : s.regs.get? .mstatus = some 0) (st ld : Event)
    (alias : x m ld + (immediate ld).signExtend 64 = x m st + (storeImm st).signExtend 64) :
    let a := x m st + (storeImm st).signExtend 64
    let v := y m st
    let t := put s a.toNat v
    AddrWrite s a → AddrRead t a →
    execute_STORE (storeImm st) (second st) (base st) 8 s = .ok RETIRE_SUCCESS t ∧
    execute_LOAD (immediate ld) (base ld) (dest ld) false 8 t =
      .ok RETIRE_SUCCESS (install (ld.insn.extractLsb' 7 5) v t) := by
  intro a v t write read
  have src : rX_bits (second st) s = .ok v s := read_eq _ _ _ (ok.regs _)
  have wr := flatWrite s m ok status st write v t (write_word _ _ _)
  have mid : StateOK m t :=
    ⟨⟨ok.profile.machine,ok.profile.cfg,ok.profile.compressed⟩,ok.regs,ok.pc,ok.next⟩
  have virtual := flatRead t m mid status ld (by rw [alias]; exact read)
  rw [alias] at virtual
  have rd := virtual v t (read_word t a v (bytes_here _ _ _))
  have output := load_ok (immediate ld) (base ld) (dest ld) 3 false v t t rd
  have eq : extend_value false (v : BitVec (8 * width 3)) = v := by
    have h := extension v 3 false
    rw [payload_full] at h
    exact h.symm
  erw [eq] at output
  refine ⟨?_,output.trans (commit_eq _ _ _)⟩
  apply store_ok (storeImm st) (base st) (second st) 3 v v s s t true src rfl
  rw [payload_full]
  exact wr

end SailBridge.Memory
