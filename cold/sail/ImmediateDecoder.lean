import ImmediateStep

/-! Match the generated decision tree by definitional equality.
    Zicbop prefetch aliases are handled before ITYPE in this Sail profile. -/
noncomputable section
namespace SailBridge.Immediates
open LeanRV64D LeanRV64D.Functions IntegerHW Sequence Registers
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def itype (w : Word) :=
  other w (encdec_reg_backwards_matches (a w) &&
    (encdec_iop_backwards_matches (minor w) && encdec_reg_backwards_matches (d w))) 19
    (do
      let rs1 ← encdec_reg_backwards (a w)
      let op ← encdec_iop_backwards (minor w)
      let rd ← encdec_reg_backwards (d w)
      pure (some (.ITYPE (w.extractLsb' 20 12,rs1,rd,op))))

def shift (w : Word) (f6 : BitVec 6) (f3 : BitVec 3) (op : sop) :=
  clause ((encdec_reg_backwards_matches (a w) && encdec_reg_backwards_matches (d w)) &&
    (w.extractLsb' 26 6 == f6 && (minor w == f3 && w.extractLsb' 0 7 == 19)))
    (do
      let rs1 ← encdec_reg_backwards (a w)
      let rd ← encdec_reg_backwards (d w)
      pure (some (.SHIFTIOP (w.extractLsb' 20 6,rs1,rd,op))))

structure IPrefix (w : Word) where
  t1 : Bool
  b1 : Body
  t2 : Bool
  f2 : Bool
  b2 : Body
  t3 : Bool
  b3 : Body
  tail : SailM instruction
  eq : (thirdGuard w).more none =
    (other w t1 111 b1 <| clause (t2 && (f2 && w.extractLsb' 0 7 == 103)) b2 <|
    other w t3 99 b3 <| itype w <| shift w 0 1 .SLLI <| shift w 0 5 .SRLI <|
    shift w 16 5 .SRAI tail)

def segmentI (w : Word) : IPrefix w := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try rfl

theorem ityped (w : Word) (h : validI w) :
    (thirdGuard w).more none = pure (instructionI w) := by
  rw [(segmentI w).eq]
  simp [other,h.1,skip]
  have yes (k : BitVec 5) : encdec_reg_backwards_matches k = true := rfl
  simp only [itype,other,shift,clause,reg_ok,pure_bind,yes,h.1,beq_self_eq_true,
    Bool.true_and,Bool.and_true,instructionI]
  rcases split3 (minor w) with f|f|f|f|f|f|f|f <;> rw [f]
  all_goals try rfl
  · rw [h.2.1 f]; rfl
  · rcases h.2.2 f with z|z
    · have bit : w.getLsbD 30 = false := by bv_decide
      rw [bit,z]; rfl
    · have bit : w.getLsbD 30 = true := by bv_decide
      rw [bit,z]; rfl

def prefetch (w : Word) :=
  (encdec_cbop_zicbop_backwards_matches (b w) && encdec_reg_backwards_matches (a w)) &&
    w.extractLsb' 0 15 == 0b110000000010011

theorem prefetch_cases (w : Word) : prefetch w = true ↔
    d w = 0 ∧ minor w = 6 ∧ w.extractLsb' 0 7 = 19 ∧ (b w = 0 ∨ b w = 1 ∨ b w = 3) := by
  have cb : ∀ k : BitVec 5, encdec_cbop_zicbop_backwards_matches k = true ↔
      k = 0 ∨ k = 1 ∨ k = 3 := by decide
  have yes (k : BitVec 5) : encdec_reg_backwards_matches k = true := rfl
  simp only [prefetch, yes, Bool.and_true, Bool.and_eq_true, cb, b, d, minor]
  bv_decide

theorem decodeI (w : Word) (h : validI w) (plain : prefetch w = false) (s : State)
    (p : Profile s) : ext_decode w s = .ok (instructionI w) s := by
  have op := h.1
  have skip0 : (firstGuard w).guard = pure none := (early w).miss plain
  have skip1 : (secondGuard w).guard = pure none := by
    have low : (w.extractLsb' 0 20 == 0x00033) = false := by clear p s h plain skip0; bv_decide
    exact (ntl w).miss (by rw [hint,low,Bool.and_false,Bool.and_false])
  have upper : upperGuard w s = .ok none s := by
    have noneUpper : upperResult w = none := by rw [upperResult, op]; rfl
    rw [← noneUpper]
    refine p.guard _ ?_ ?_
    · clear p s plain h skip0 skip1; bv_decide
    · rw [op,noneUpper]
      rfl
  rw [(firstGuard w).eq,skip0,pure_bind,(secondGuard w).eq,skip1,pure_bind,(thirdGuard w).eq]
  refine bind_step upper ?_
  rw [ityped w h]
  rfl

end SailBridge.Immediates
