import SailAtomPort

/-! Symbolic AMO instruction theorem. The generated model computes both
the write bytes and the sign-extended architectural destination. -/
noncomputable section
namespace SailBridge.SailAtom
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Memory Memory.Scalar
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

abbrev atomic (op : amoop) (aq rl : Bool) : MemoryAccessType mem_payload :=
  .Atomic (op, aq, rl, .Data, .Data)

structure AMOPort (s : State) (rs1 rs2 rd : regidx) (a operand : Word) (sz : Size)
    (op : amoop) (aq rl : Bool) (pb : page_based_mem_type) : Prop extends Base s rs1 a where
  aligned : is_aligned_vaddr (.Virtaddr a) (width sz) = true
  translation : translateAddr (.Virtaddr a) (atomic op aq rl) s = .ok (.Ok (.Physaddr a,pb,())) s
  ea : mem_write_ea (.Physaddr a) (width sz) (atomic op aq rl) pb (aq && rl) rl true s =
    .ok (.Ok ()) s
  input : rX_bits rs2 s = .ok operand s
  destination : ∃ v, rX_bits rd s = .ok v s
  read : ∀ v, read_ram (rdKind aq rl) (.Physaddr a) (width sz) false s = .ok (v,()) s →
    mem_read (atomic op aq rl) pb (.Physaddr a) (width sz) aq (aq && rl) true s = .ok (.Ok v) s
  write : ∀ v t, write_ram (wrKind aq rl) (.Physaddr a) (width sz) v () s = .ok true t →
    mem_write_value (.Physaddr a) (width sz) v (atomic op aq rl) pb (aq && rl) rl true s =
      .ok (.Ok true) t

-- Sail represents loaded values as 8 * width bits. Its intermediate ALU
-- result has width * 8 bits before conversion back to memory order.
def alu (op : amoop) {n : Nat} (v : Word) (d : BitVec (8*n)) : BitVec (8*n) :=
  let x := trunc (m := n * 8) v
  let y := d.setWidth (n * 8)
  sign_extend (m := 8*n) <| match op with
    | .AMOSWAP => x
    | .AMOADD => x + y
    | .AMOXOR => x ^^^ y
    | .AMOAND => x &&& y
    | .AMOOR => x ||| y
    | .AMOMIN => if zopz0zI_s x y then x else y
    | .AMOMAX => if zopz0zK_s x y then x else y
    | .AMOMINU => if zopz0zI_u x y then x else y
    | .AMOMAXU => if zopz0zK_u x y then x else y
    | .AMOCAS => x

theorem rmw (op : amoop) (sz : Size) (wide : Wide sz) (operand old : Word) :
    alu op operand (payload old sz) = payload (result op sz operand old) sz := by
  rcases wide with rfl|rfl <;> cases op <;>
    simp [alu,result,modify,payload,width,sign_extend,Sail.BitVec.signExtend,
      trunc,Sail.BitVec.truncate,BitVec.truncate,zopz0zI_s,zopz0zK_s,zopz0zI_u,zopz0zK_u,
      Sail.BitVec.toNatInt]
  all_goals try bv_decide
  all_goals
    split <;> rename_i h <;> split <;> first | omega | bv_decide

theorem executeAMO {s t rs1 rs2 rd a operand sz op aq rl pb} (old : Word)
    (wide : Wide sz) (legal : (op == amoop.AMOCAS) = false)
    (ctx : AMOPort s rs1 rs2 rd a operand sz op aq rl pb)
    (load : read_ram .Read_plain (.Physaddr a) (width sz) false s = .ok (payload old sz,()) s)
    (store : write_ram .Write_plain (.Physaddr a) (width sz)
      (payload (result op sz operand old) sz) () s = .ok true t) :
    execute_AMO op aq rl rs2 rs1 (width sz) rd s =
      commit rd (RVFI.extend old sz false) t := by
  have sum := address ctx.toBase (atomic op aq rl) (width sz)
  have read := ctx.read _ (reserved aq rl _ _ _ _ load)
  have write := ctx.write _ _ (conditional aq rl _ _ _ _ _ store)
  rw [← rmw op sz wide operand old] at write
  have small : (width sz ≤b Functions.xlen_bytes) = true := by rcases wide with rfl|rfl <;> decide
  have fit : (width sz ≤b (Int.toNat (Functions.xlen_bytes * 2))) = true := by
    rcases wide with rfl|rfl <;> decide
  obtain ⟨v,reg⟩ := ctx.destination
  have tr := ctx.translation
  have ea := ctx.ea
  have src := ctx.input
  simp only [atomic] at sum read write tr ea
  have neg : Functions.not true = false := rfl
  simp only [execute_AMO,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,bind_assoc,lifted,
    PreSail.assert,fit,small,if_true,if_false,neg,Bool.false_eq_true,
    pure_bind,Sequence.bind_ok sum,ExceptT.run_pure,ctx.aligned,Sequence.bind_ok tr,
    Sequence.bind_ok ea,Sequence.bind_ok read,Sequence.bind_ok src,Sequence.bind_ok reg,legal,
    Bool.false_and]
  erw [Sequence.bind_ok write]
  have sizeEq : width sz * 8 = 8 * width sz := Nat.mul_comm _ _
  rw [← sign sz wide old]
  simp only [ExceptT.run_bind,lifted,bind_assoc,ExceptT.run_pure,pure_bind]

  rw [sizeEq, BitVec.setWidth_eq]
  rfl

end SailBridge.SailAtom
