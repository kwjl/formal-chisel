import SailAtomISA
import SailAtomLR

/-! Discharge the generated LR/SC virtual-memory layer in bare machine mode.
Reservation state is outside the sequential Sail register and memory maps.
The match hook is related to the global-order monitor one cut at a time. -/
noncomputable section
namespace SailBridge.SailAtom
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Memory Memory.Scalar
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

abbrev regular (k : MemoryAccessType mem_payload) :=
  is_shadow_stack_access k = pure false

private theorem priv (k : MemoryAccessType mem_payload) :
    effectivePrivilege k 0 .Machine = pure .Machine := by
  simp only [effectivePrivilege, show (_get_Mstatus_MPRV 0 == 1#1) = false from rfl,
    Bool.and_false,Bool.false_eq_true,if_false]

private theorem bare : translationMode .Machine = pure .Bare := by rfl

open Sequence in
theorem flat {s r a} (h : Base s r a) (k : MemoryAccessType mem_payload) (ok : regular k) :
    translateAddr (.Virtaddr a) k s = .ok (.Ok (.Physaddr a,.PBMT_PMA,())) s := by
  unfold regular at ok
  simp only [translateAddr,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,bind_assoc,lifted,
    pure_bind,bind_ok (read_reg h.status),bind_ok (read_reg h.profile.machine),
    priv,bare,ok,Bool.false_eq_true,if_false]
  rfl

structure Mapped (s : State) (r : regidx) (a : Word) (sz : Size) : Prop
    extends Base s r a where
  wide : Wide sz
  aligned : is_aligned_vaddr (.Virtaddr a) (width sz) = true
  page : split_on_page_boundary (bits_of_virtaddr (.Virtaddr a)) (width sz) s =
    .ok (width sz,0) s

structure LRBus (s : State) (r : regidx) (a : Word) (sz : Size) (aq rl : Bool) : Prop
    extends Mapped s r a sz where
  read : ∀ v, read_ram (rdKind aq rl) (.Physaddr a) (width sz) false s = .ok (v,()) s →
    mem_read (lrAccess aq rl) .PBMT_PMA (.Physaddr a) (width sz) aq (aq && rl) true s = .ok (.Ok v) s
  record : load_reservation (bits_of_physaddr (.Physaddr a)) (width sz) s = .ok () s

open Sequence in
theorem lrPort {s r a sz aq rl} (h : LRBus s r a sz aq rl) :
    LRPort s r a sz aq rl := by
  refine ⟨h.toBase,?_⟩
  intro v raw
  have tr := flat h.toBase (lrAccess aq rl) rfl
  have load := h.read v raw
  have first : translate_and_read_value (.Virtaddr a) (width sz) (lrAccess aq rl) aq (aq && rl) true s =
      .ok (.Ok (.Physaddr a,v)) s := by
    simp only [translate_and_read_value,bind_ok tr,bind_ok load]
    rfl
  have neg : Functions.not true = false := rfl
  have no : bne SATPMode.Bare SATPMode.Bare = false := rfl
  simp only [vmem_read_addr,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,bind_assoc,lifted,
    pure_bind,ExceptT.run_pure,h.aligned,neg,if_false,Bool.false_eq_true,bind_ok h.page,
    bind_ok (read_reg h.status),bind_ok (read_reg h.profile.machine),priv,bare,no,
    Bool.false_and,Bool.and_false,ite_self,Int.toNat_natCast,if_true,PreSail.assert,beq_self_eq_true]
  erw [bind_ok first]
  simp only [ExceptT.run_bind,bind_assoc,lifted,pure_bind,ExceptT.run_pure,bind_ok h.record]
  have whole : Sail.BitVec.updateSubrange (zeros (n := 8 * width sz))
      ((8 * (width sz : Int)) - 1).toNat 0 (BitVec.setWidth _ v) = v := by
    rcases h.wide with rfl|rfl
    · change Sail.BitVec.updateSubrange (0#32) 31 0 (v.setWidth 32) = v
      simp [Sail.BitVec.updateSubrange,Sail.BitVec.updateSubrange',width]
      exact BitVec.shiftLeft_zero v
    · change Sail.BitVec.updateSubrange (0#64) 63 0 (v.setWidth 64) = v
      simp [Sail.BitVec.updateSubrange,Sail.BitVec.updateSubrange',width]
      exact BitVec.shiftLeft_zero v
  exact congrArg (fun x => EStateM.Result.ok (Sail.Ok x) s) whole



structure SCBus (s : State) (r rs2 : regidx) (a d : Word) (sz : Size) (aq rl : Bool) : Prop
    extends Mapped s r a sz where
  src : rX_bits rs2 s = .ok d s
  permission : ∃ info, phys_access_check (scAccess aq rl) .PBMT_PMA .Machine (.Physaddr a)
    (width sz) true s = .ok (.Ok info) s
  ea : mem_write_ea (.Physaddr a) (width sz) (scAccess aq rl) .PBMT_PMA (aq && rl) rl true s =
    .ok (.Ok ()) s
  write : ∀ v t, write_ram (wrKind aq rl) (.Physaddr a) (width sz) v () s = .ok true t →
    mem_write_value (.Physaddr a) (width sz) v (scAccess aq rl) .PBMT_PMA
      (aq && rl) rl true s = .ok (.Ok true) t
  cancel : ∀ u, cancel_reservation () u = .ok () u

open Sequence in
theorem scPortWith (probe : Probe) {s r rs2 a d sz aq rl win} (h : SCBus s r rs2 a d sz aq rl)
    (matched : probe (bits_of_physaddr (.Physaddr a)) = win) :
    SCWith probe s r rs2 a d sz aq rl win := by
  refine ⟨h.toBase,h.src,?_,h.cancel⟩
  intro v t raw
  have tr := flat h.toBase (scAccess aq rl) rfl
  have write := h.write _ _ raw
  obtain ⟨info,allow⟩ := h.permission
  have neg : Functions.not true = false := rfl
  have no : bne SATPMode.Bare SATPMode.Bare = false := rfl
  have sc : is_store_conditional (scAccess aq rl) = true := rfl
  simp only [addressWith,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,bind_assoc,lifted,
    pure_bind,ExceptT.run_pure,h.aligned,neg,if_false,Bool.false_eq_true,bind_ok h.page,
    bind_ok (read_reg h.status),bind_ok (read_reg h.profile.machine),priv,bare,no,
    Bool.false_and,Bool.and_false,ite_self,Int.toNat_natCast,if_true,PreSail.assert,beq_self_eq_true,
    bind_ok tr,sc,matched,Bool.true_and]
  cases win
  · simp only [show Functions.not false = true from rfl, if_true,ExceptT.run_bind,
      bind_assoc,lifted,pure_bind,bind_ok (read_reg h.status),
      bind_ok (read_reg h.profile.machine),priv]
    erw [bind_ok allow]
    rfl
  · simp only [neg,if_false,Bool.false_eq_true,ExceptT.run_bind,bind_assoc,lifted,pure_bind]
    erw [bind_ok h.ea]
    simp only [ExceptT.run_bind,bind_assoc,lifted,pure_bind]
    have whole : BitVec.setWidth (8 * width sz)
        (Sail.BitVec.extractLsb v ((8 * (width sz : Int)) - 1).toNat 0) = v := by
      rcases h.wide with rfl|rfl
      · change BitVec.setWidth 32 (v.extractLsb' 0 32) = v
        simp [width]
      · change BitVec.setWidth 64 (v.extractLsb' 0 64) = v
        simp [width]
    erw [whole,bind_ok write]
    rfl

theorem scPort {s r rs2 a d sz aq rl win} (h : SCBus s r rs2 a d sz aq rl)
    (matched : match_reservation (bits_of_physaddr (.Physaddr a)) = win) :
    SCPort s r rs2 a d sz aq rl win := by
  exact scPortWith (@match_reservation) h matched

theorem wordAligned {sz a} (w : Wide sz) (h : Sequence.aligned a sz = true) :
    is_aligned_vaddr (.Virtaddr a) (width sz) = true := by
  simp only [is_aligned_vaddr,Sail.BitVec.toNatInt,beq_iff_eq]
  apply Int.natAbs_eq_zero.mp
  rw [Int.natAbs_tmod]
  rcases w with rfl|rfl
  · change a.toNat % 4 = 0
    have x : a.extractLsb' 0 2 = 0 := by unfold Sequence.aligned at h; bv_decide
    simpa using congrArg BitVec.toNat x
  · change a.toNat % 8 = 0
    have x : a.extractLsb' 0 3 = 0 := by unfold Sequence.aligned at h; bv_decide
    simpa using congrArg BitVec.toNat x

theorem singlePage {sz a} (w : Wide sz) (h : Sequence.aligned a sz = true) :
    split_on_page_boundary (bits_of_virtaddr (.Virtaddr a)) (width sz) =
      pure ((width sz : Int),(0 : Int)) := by
  unfold split_on_page_boundary
  dsimp only
  rw [if_pos]
  have mask : Sail.BitVec.updateSubrange (ones (n:=64))
      ((Functions.pagesize_bits : Int)-1).toNat 0 (zeros (n:=12)) = 0xfffffffffffff000#64 := rfl
  simp only [bits_of_virtaddr,Sail.BitVec.subInt,Sail.BitVec.addInt]
  erw [mask]
  rcases w with rfl|rfl
  · change (a &&& 0xfffffffffffff000#64 == (a + 4 - 1) &&& 0xfffffffffffff000#64) = true
    unfold Sequence.aligned at h
    bv_decide
  · change (a &&& 0xfffffffffffff000#64 == (a + 8 - 1) &&& 0xfffffffffffff000#64) = true
    unfold Sequence.aligned at h
    bv_decide

theorem mapped {s r a sz} (h : Base s r a) (w : Wide sz) (ok : Sequence.aligned a sz = true) :
    Mapped s r a sz := by
  refine ⟨h,w,wordAligned w ok,?_⟩
  rw [singlePage w ok]
  rfl

theorem atomicFlat {s r a} (h : Base s r a) (op : amoop) (aq rl : Bool) :
    translateAddr (.Virtaddr a) (atomic op aq rl) s = .ok (.Ok (.Physaddr a,.PBMT_PMA,())) s :=
  flat h _ rfl

end SailBridge.SailAtom
