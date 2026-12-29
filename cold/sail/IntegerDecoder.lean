import IntegerStep
noncomputable section
namespace SailBridge.Registers
open LeanRV64D LeanRV64D.Functions IntegerHW Sequence
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

abbrev Body := SailM (Option instruction)

def clause (test : Bool) (body : Body) (next : SailM instruction) : SailM instruction := do
  match (← if test then body else pure none) with
  | some i => pure i
  | none => next

def body (w : Word) (o : rop) : Body := do
  let rs2 ← encdec_reg_backwards (b w)
  let rs1 ← encdec_reg_backwards (a w)
  let rd ← encdec_reg_backwards (d w)
  pure (some (.RTYPE (rs2, rs1, rd, o)))

def choose (w : Word) (f7 : BitVec 7) (f3 : BitVec 3) (o : rop) :=
  clause ((encdec_reg_backwards_matches (b w) &&
    (encdec_reg_backwards_matches (a w) && encdec_reg_backwards_matches (d w))) &&
    (w.extractLsb' 25 7 == f7 && (minor w == f3 && w.extractLsb' 0 7 == 0x33))) (body w o)

def choices (w : Word) (next : SailM instruction) :=
  choose w 0 0 .ADD <| choose w 0 2 .SLT <| choose w 0 3 .SLTU <|
  choose w 0 7 .AND <| choose w 0 6 .OR <| choose w 0 4 .XOR <|
  choose w 0 1 .SLL <| choose w 0 5 .SRL <| choose w 32 0 .SUB <|
  choose w 32 5 .SRA next

def other (w : Word) (pre : Bool) (op : BitVec 7) :=
  clause (pre && w.extractLsb' 0 7 == op)

structure Prefix (w : Word) where
  t1 : Bool
  b1 : Body
  t2 : Bool
  f2 : Bool
  b2 : Body
  t3 : Bool
  b3 : Body
  t4 : Bool
  b4 : Body
  t5 : Bool
  f5 : Bool
  g5 : Bool
  b5 : Body
  t6 : Bool
  f6 : Bool
  g6 : Bool
  b6 : Body
  t7 : Bool
  f7 : Bool
  g7 : Bool
  b7 : Body
  tail : SailM instruction
  eq : (thirdGuard w).more none =
    (other w t1 111 b1 <| clause (t2 && (f2 && w.extractLsb' 0 7 == 103)) b2 <|
    other w t3 99 b3 <| other w t4 19 b4 <|
    clause (t5 && (f5 && (g5 && w.extractLsb' 0 7 == 19))) b5 <|
    clause (t6 && (f6 && (g6 && w.extractLsb' 0 7 == 19))) b6 <|
    clause (t7 && (f7 && (g7 && w.extractLsb' 0 7 == 19))) b7 <| choices w tail)

def segment (w : Word) : Prefix w := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try rfl
private theorem split5 : ∀ k : BitVec 5,
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
    k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
    k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
    k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by decide

theorem reg_ok (k : BitVec 5) : encdec_reg_backwards k = pure (.Regidx k) := by
  rcases split5 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem skip (x : Body) (next : SailM instruction) : clause false x next = next := by rfl
theorem toR (w : Word) (h : valid w) :
    (thirdGuard w).more none = choices w (segment w).tail := by
  rw [(segment w).eq]
  simp [other,h.1,skip]

def choose' (w : Word) (f7 : BitVec 7) (f3 : BitVec 3) (o : rop)
    (next : SailM instruction) :=
  if (w.extractLsb' 25 7 == f7 && minor w == f3)
    then (pure (.RTYPE (.Regidx (b w),.Regidx (a w),.Regidx (d w),o)) : SailM instruction)
    else next

theorem choose_ok (w : Word) (h : valid w) (f7 : BitVec 7) (f3 : BitVec 3)
    (o : rop) (next : SailM instruction) : choose w f7 f3 o next = choose' w f7 f3 o next := by
  have yes (k : BitVec 5) : encdec_reg_backwards_matches k = true := rfl
  simp only [choose, clause, body, reg_ok, pure_bind, yes, h.1, beq_self_eq_true,
    Bool.true_and, Bool.and_true, choose']
  split <;> rfl

theorem rtyped (w : Word) (h : valid w) :
    (thirdGuard w).more none = pure (instructionOf w) := by
  rw [toR w h]
  simp only [choices, choose_ok w h, choose', instructionOf, code]
  rcases h.2 with z|⟨z,f⟩
  · have bit : w.getLsbD 30 = false := by bv_decide
    have split : ∀ f : BitVec 3, f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨
      f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 := by decide
    rw [bit,z]
    rcases split (minor w) with f|f|f|f|f|f|f|f <;> rw [f] <;> rfl
  · have bit : w.getLsbD 30 = true := by bv_decide
    rw [bit,z]
    rcases f with f|f <;> rw [f] <;> rfl

structure Guard (g : Body) (test : Bool) where
  body : Body
  eq : g = if test then body else pure none

theorem Guard.miss {g : Body} {test : Bool} (x : Guard g test) (h : test = false) :
    g = pure none := by
  exact x.eq.trans (if_neg (by simp [h]))

def early (w : Word) : Guard (firstGuard w).guard
    ((encdec_cbop_zicbop_backwards_matches (b w) && encdec_reg_backwards_matches (a w)) &&
      w.extractLsb' 0 15 == 0b110000000010011) := by
  refine ⟨?_,?_⟩
  all_goals try rfl

def hint (w : Word) : Bool := encdec_ntl_backwards_matches (b w) &&
    (w.extractLsb' 25 7 == 0 && w.extractLsb' 0 20 == 0x00033)

def ntl (w : Word) : Guard (secondGuard w).guard (hint w) := by
  refine ⟨?_,?_⟩
  all_goals try rfl

theorem ordinary (w : Word) (h : valid w) (plain : hint w = false) (s : State)
    (p : Profile s) : ext_decode w s = .ok (instructionOf w) s := by
  have op := h.1
  have low : (w.extractLsb' 0 15 == 0b110000000010011) = false := by clear p s plain h; bv_decide
  have skip0 : (firstGuard w).guard = pure none := by
    exact (early w).miss (by rw [low, Bool.and_false])
  have skip1 : (secondGuard w).guard = pure none := by
    exact (ntl w).miss plain
  have upper : upperGuard w s = .ok none s := by
    have noneUpper : upperResult w = none := by rw [upperResult, op]; rfl
    rw [← noneUpper]
    refine p.guard _ ?_ ?_
    · clear p s plain h skip0 skip1; bv_decide
    · rw [op,noneUpper]
      rfl
  rw [(firstGuard w).eq,skip0,pure_bind,(secondGuard w).eq,skip1,pure_bind,(thirdGuard w).eq]
  refine bind_step upper ?_
  rw [
    rtyped w h]
  rfl

theorem hint_cases (w : Word) (h : hint w = true) :
    w = 0x00200033 ∨ w = 0x00300033 ∨ w = 0x00400033 ∨ w = 0x00500033 := by
  have cb : ∀ x : BitVec 5, encdec_ntl_backwards_matches x = true →
      x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
  simp only [hint, Bool.and_eq_true] at h
  have hb := cb _ h.1
  simp only [b] at hb
  obtain ⟨_,rest⟩ := h
  bv_decide

theorem decoded (w : Word) (h : valid w) (s : State) (p : Profile s)
    (m : Machine) (r : Registers m s) :
    (ext_decode w >>= execute) s = execute (instructionOf w) s := by
  cases e : hint w with
  | false => exact bind_ok (ordinary w h e s p) execute
  | true =>
    rw [(encoded w h).2, evaluated m s r]
    have enabled : currentlyEnabled .Ext_Zihintntl = pure true := by
      funext t
      rw [currentlyEnabled, hartSupports]
    have dst : d w = 0 := by rcases hint_cases w e with rfl|rfl|rfl|rfl <;> rfl
    rw [dst]
    have dispatch (op : ntl_type) (g : (secondGuard w).guard =
        (do if (← currentlyEnabled .Ext_Zihintntl) then pure (some (.NTL op)) else pure none))
        (skip : (firstGuard w).guard = pure none) :
        (ext_decode w >>= execute) s = .ok RETIRE_SUCCESS s := by
      rw [(firstGuard w).eq, skip, pure_bind, (secondGuard w).eq, g, enabled, pure_bind]
      rfl
    change (ext_decode w >>= execute) s = .ok RETIRE_SUCCESS s
    rcases hint_cases w e with rfl|rfl|rfl|rfl
    · exact dispatch .NTL_P1 rfl rfl
    · exact dispatch .NTL_PALL rfl rfl
    · exact dispatch .NTL_S1 rfl rfl
    · exact dispatch .NTL_ALL rfl rfl

end SailBridge.Registers
