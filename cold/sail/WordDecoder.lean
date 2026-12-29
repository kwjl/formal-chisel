import WordStep

noncomputable section
namespace SailBridge.Words
open LeanRV64D LeanRV64D.Functions IntegerHW Sequence Registers
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

def addiw (w : Word) :=
  clause ((encdec_reg_backwards_matches (a w) && encdec_reg_backwards_matches (d w)) &&
    (minor w == 0 && op7 w == 0x1b))
    (do
      let rs1 ← encdec_reg_backwards (a w)
      let rd ← encdec_reg_backwards (d w)
      pure (some (.ADDIW (w.extractLsb' 20 12,rs1,rd))))

def regW (w : Word) (f7 : BitVec 7) (f3 : BitVec 3) (op : ropw) :=
  clause ((encdec_reg_backwards_matches (b w) &&
    (encdec_reg_backwards_matches (a w) && encdec_reg_backwards_matches (d w))) &&
    (top7 w == f7 && (minor w == f3 && op7 w == 0x3b)))
    (do
      let rs2 ← encdec_reg_backwards (b w)
      let rs1 ← encdec_reg_backwards (a w)
      let rd ← encdec_reg_backwards (d w)
      pure (some (.RTYPEW (rs2,rs1,rd,op))))

def shiftW (w : Word) (f7 : BitVec 7) (f3 : BitVec 3) (op : sopw) :=
  clause ((encdec_reg_backwards_matches (a w) && encdec_reg_backwards_matches (d w)) &&
    (top7 w == f7 && (minor w == f3 && op7 w == 0x1b)))
    (do
      let rs1 ← encdec_reg_backwards (a w)
      let rd ← encdec_reg_backwards (d w)
      pure (some (.SHIFTIWOP (b w,rs1,rd,op))))

def choicesW (w : Word) (tail : SailM instruction) :=
  addiw w <| regW w 0 0 .ADDW <| regW w 32 0 .SUBW <| regW w 0 1 .SLLW <|
  regW w 0 5 .SRLW <| regW w 32 5 .SRAW <| shiftW w 0 1 .SLLIW <|
  shiftW w 0 5 .SRLIW <| shiftW w 32 5 .SRAIW tail

structure WPrefix (w : Word) where
  load : Bool
  lb : Body
  store : Bool
  size : Bool
  sb : Body
  tail : SailM instruction
  eq : (segment w).tail =
    (other w load 3 lb <| clause (store && (size && op7 w == 35)) sb <| choicesW w tail)

def segmentW (w : Word) : WPrefix w := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try rfl

theorem toW (w : Word) (h : validW w) :
    (thirdGuard w).more none = choicesW w (segmentW w).tail := by
  rw [(segment w).eq, (segmentW w).eq]
  rcases h.1 with op|op <;> unfold op7 at op <;>
    simp [other,choices,choose,op7,op,skip]

theorem wtyped (w : Word) (h : validW w) :
    (thirdGuard w).more none = pure (instrW w) := by
  rw [toW w h]
  have yes (k : BitVec 5) : encdec_reg_backwards_matches k = true := rfl
  simp only [choicesW,addiw,regW,shiftW,clause,reg_ok,pure_bind,yes,
    Bool.true_and,Bool.and_true,instrW]
  obtain ⟨op,fields⟩ := h
  rcases op with op|op <;> rw [op] <;>
    rcases fields with ⟨f,z⟩|⟨f,z⟩|⟨f,z⟩ <;> rw [f]
  all_goals try rfl
  · rcases z with z|z|z
    · rw [op] at z; contradiction
    all_goals rw [z]; rfl
  all_goals first | (rw [z]; rfl) | (rcases z with z|z <;> rw [z] <;> rfl)

theorem decodeW (w : Word) (h : validW w) (s : State) (p : Profile s) :
    ext_decode w s = .ok (instrW w) s := by
  have op := h.1
  unfold op7 at op
  have skip0 : (firstGuard w).guard = pure none := by
    have low : (w.extractLsb' 0 15 == 0b110000000010011) = false := by clear p s h; bv_decide
    exact (early w).miss (by rw [low,Bool.and_false])
  have skip1 : (secondGuard w).guard = pure none := by
    have low : (w.extractLsb' 0 20 == 0x00033) = false := by clear p s h skip0; bv_decide
    exact (ntl w).miss (by rw [hint,low,Bool.and_false,Bool.and_false])
  have upper : upperGuard w s = .ok none s := by
    have noneUpper : upperResult w = none := by
      rcases op with e|e <;> rw [upperResult,e] <;> rfl
    rw [← noneUpper]
    refine p.guard _ ?_ ?_
    · clear p s h skip0 skip1; bv_decide
    · rw [noneUpper]
      rcases op with e|e <;> rw [e] <;> rfl
  rw [(firstGuard w).eq,skip0,pure_bind,(secondGuard w).eq,skip1,pure_bind,(thirdGuard w).eq]
  refine bind_step upper ?_
  rw [wtyped w h]
  rfl

end SailBridge.Words
