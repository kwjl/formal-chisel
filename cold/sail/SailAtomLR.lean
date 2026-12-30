import SailAtomPort
import SailHooks

/-! LR and SC at the generated address-translation boundary. The success
flag is supplied by the reservation monitor. Both paths call Sail's
external cancellation hook after updating the destination. -/
noncomputable section
namespace SailBridge.SailAtom
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Memory Memory.Scalar
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

abbrev lrAccess (aq rl : Bool) : MemoryAccessType mem_payload := .LoadReserved (aq,rl,.Data)
abbrev scAccess (aq rl : Bool) : MemoryAccessType mem_payload := .StoreConditional (aq,rl,.Data)

structure LRPort (s : State) (rs1 : regidx) (a : Word) (sz : Size) (aq rl : Bool) : Prop
    extends Base s rs1 a where
  read : ∀ v, read_ram (rdKind aq rl) (.Physaddr a) (width sz) false s = .ok (v,()) s →
    vmem_read_addr (.Virtaddr a) (width sz) (lrAccess aq rl) aq (aq && rl) true s = .ok (.Ok v) s

structure SCWith (probe : Probe) (s : State) (rs1 rs2 : regidx) (a operand : Word) (sz : Size)
    (aq rl win : Bool) : Prop extends Base s rs1 a where
  input : rX_bits rs2 s = .ok operand s
  write : ∀ v t, write_ram (wrKind aq rl) (.Physaddr a) (width sz) v () s = .ok true t →
    addressWith probe (.Virtaddr a) (width sz) v (scAccess aq rl) (aq && rl) rl true s =
      .ok (.Ok win) (if win then t else s)
  cancel : ∀ u, cancel_reservation () u = .ok () u

abbrev SCPort := SCWith (@match_reservation)

theorem executeLR {s rs1 rd a sz aq rl} (old : Word) (wide : Wide sz)
    (ctx : LRPort s rs1 a sz aq rl)
    (load : read_ram .Read_plain (.Physaddr a) (width sz) false s = .ok (payload old sz,()) s) :
    execute_LOADRES aq rl rs1 (width sz) rd s = commit rd (RVFI.extend old sz false) s := by
  have sum := address ctx.toBase (lrAccess aq rl) (width sz)
  have read := ctx.read _ (reserved aq rl _ _ _ _ load)
  have got : vmem_read rs1 (zeros (n := 64)) (width sz) (lrAccess aq rl) aq (aq && rl) true s =
      .ok (.Ok (payload old sz)) s := by
    simp only [vmem_read,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,bind_assoc,lifted,
      pure_bind,Sequence.bind_ok sum,ExceptT.run_pure,Sequence.bind_ok read]
    rfl
  have small : (width sz ≤b Functions.xlen_bytes) = true := by rcases wide with rfl|rfl <;> decide
  unfold lrAccess at got
  simp only [execute_LOADRES,PreSail.assert,small,if_true,pure_bind,Sequence.bind_ok got,
    sign sz wide old]
  rfl

theorem executeSCWith {probe : Probe} {s t rs1 rs2 rd a operand sz aq rl win} (wide : Wide sz)
    (ctx : SCWith probe s rs1 rs2 a operand sz aq rl win)
    (store : write_ram .Write_plain (.Physaddr a) (width sz) (payload operand sz) () s = .ok true t) :
    storeWith probe aq rl rs2 rs1 (width sz) rd s =
      commit rd (if win then 0 else 1) (if win then t else s) := by
  have sum := address ctx.toBase (scAccess aq rl) (width sz)
  have write := ctx.write _ _ (conditional aq rl _ _ _ _ _ store)
  have got : writeWith probe rs1 (zeros (n := 64)) (width sz) (payload operand sz)
      (scAccess aq rl) (aq && rl) rl true s = .ok (.Ok win) (if win then t else s) := by
    simp only [writeWith,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,bind_assoc,lifted,
      pure_bind,Sequence.bind_ok sum,ExceptT.run_pure,Sequence.bind_ok write]
    rfl
  have small : (width sz ≤b Functions.xlen_bytes) = true := by rcases wide with rfl|rfl <;> decide
  have bytes : BitVec.setWidth (8 * width sz)
      (Sail.BitVec.extractLsb operand ((width sz : Int) * 8 - 1).toNat 0) = payload operand sz := by
    rcases wide with rfl|rfl <;> rfl
  have bit : zero_extend (m := 64) (bool_bit_forwards (!win)) =
      (if win then 0 else 1) := by cases win <;> rfl
  have cancel : cancel_reservation () = pure () := funext ctx.cancel
  unfold scAccess at got
  simp only [storeWith,PreSail.assert,small,if_true,pure_bind,
    Sequence.bind_ok ctx.input,bytes,Sequence.bind_ok got,bit,cancel]
  rfl

theorem executeSC {s t rs1 rs2 rd a operand sz aq rl win} (wide : Wide sz)
    (ctx : SCPort s rs1 rs2 a operand sz aq rl win)
    (store : write_ram .Write_plain (.Physaddr a) (width sz) (payload operand sz) () s = .ok true t) :
    execute_STORECON aq rl rs2 rs1 (width sz) rd s =
      commit rd (if win then 0 else 1) (if win then t else s) := by
  exact executeSCWith (probe := @match_reservation) wide ctx store

end SailBridge.SailAtom
