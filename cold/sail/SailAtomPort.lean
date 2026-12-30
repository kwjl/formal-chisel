import SailAtom
import ByteRAM

/-! Sail virtual address formation, atomic RAM access kinds and LR/SC.
Only the translation, physical protection and reservation interfaces
are external. No returned value or updated memory is a port premise. -/
noncomputable section
namespace SailBridge.SailAtom
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Memory Memory.Scalar
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

structure Base (s : State) (rs1 : regidx) (a : Word) : Prop where
  profile : Sequence.Profile s
  status : s.regs.get? .mstatus = some 0
  source : rX_bits rs1 s = .ok a s

open Sequence in
theorem transform {s rs1 a} (h : Base s rs1 a) (k : MemoryAccessType mem_payload) :
    transform_effective_address (.Virtaddr a) k s = .ok (.Virtaddr a) s := by
  have priv : effectivePrivilege k 0 .Machine = pure .Machine := by
    simp only [effectivePrivilege, show (_get_Mstatus_MPRV 0 == 1#1) = false from rfl,
      Bool.and_false,Bool.false_eq_true,if_false]
  have length : get_pmlen k .Machine s = .ok 0 s := by
    simp only [get_pmlen,is_pmm_applicable,get_pmm,bind_assoc,bind_ok (read_reg h.status),pure_bind]
    split
    · rw [bind_ok (read_reg h.profile.cfg)]
      rfl
    · rfl
  simp only [transform_effective_address,bind_ok (read_reg h.status),
    bind_ok (read_reg h.profile.machine),priv,pure_bind,bind_ok length]
  have masked : pm_transform_PA (.Virtaddr a) 0 = .Virtaddr a := by
    change virtaddr.Virtaddr ((a.extractLsb' 0 64).zeroExtend 64) = _
    simp
  exact congrArg (fun x => EStateM.Result.ok x s) masked

theorem address {s rs1 a} (h : Base s rs1 a) (k : MemoryAccessType mem_payload) (n : Nat) :
    get_transformed_data_addr rs1 (zeros (n := 64)) k n s =
      .ok (.Ext_DataAddr_OK (.Virtaddr a)) s := by
  simp only [get_transformed_data_addr,ext_data_get_addr,bind_assoc,Sequence.bind_ok h.source,
    pure_bind,show zeros (n := 64) = 0#64 from rfl,BitVec.add_zero,Sequence.bind_ok (transform h k)]
  rfl

theorem lifted {α β : Type} (a : SailM α) :
    ExceptT.run (liftM a : SailME β α) = (a >>= fun x => pure (Except.ok x)) := by rfl

abbrev Wide (sz : Size) := sz = 2 ∨ sz = 3

def rdKind (aq rl : Bool) : read_kind :=
  if aq then (if rl then .Read_RISCV_reserved_strong_acquire else .Read_RISCV_reserved_acquire)
  else .Read_RISCV_reserved

def wrKind (aq rl : Bool) : write_kind :=
  if rl then (if aq then .Write_RISCV_conditional_strong_release else .Write_RISCV_conditional_release)
  else .Write_RISCV_conditional

theorem reserved (aq rl : Bool) (s : State) (a d : Word) (sz : Size)
    (physical : read_ram .Read_plain (.Physaddr a) (width sz) false s = .ok (payload d sz,()) s) :
    read_ram (rdKind aq rl) (.Physaddr a) (width sz) false s = .ok (payload d sz,()) s := by
  cases aq <;> cases rl <;> exact physical

theorem conditional (aq rl : Bool) (s t : State) (a d : Word) (sz : Size)
    (physical : write_ram .Write_plain (.Physaddr a) (width sz) (payload d sz) () s = .ok true t) :
    write_ram (wrKind aq rl) (.Physaddr a) (width sz) (payload d sz) () s = .ok true t := by
  cases aq <;> cases rl <;> exact physical

theorem sign (sz : Size) (wide : Wide sz) (v : Word) :
    sign_extend (m := 64) (payload v sz) = RVFI.extend v sz false := by
  rcases wide with rfl|rfl
  · rfl
  · change (v.extractLsb' 0 64).signExtend 64 = v
    simp

end SailBridge.SailAtom
