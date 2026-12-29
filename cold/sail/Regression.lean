import Stuttering

/-! Independent negative controls for decode, memory and x0.
    The end-to-end regressions additionally mutate actual RVFI events. -/
open LeanRV64D LeanRV64D.Functions SailBridge.Sequence

-- A mistaken local decode of the Cold ADD as SUB must disagree with
-- the generated ISA decoder even before either datapath is evaluated.
example : ext_decode 0x00b50633 (setupState reset) ≠
    .ok (.RTYPE (.Regidx 11,.Regidx 10,.Regidx 12,.SUB)) (setupState reset) := by
  rw [(firstGuard _).eq]
  rw [show (firstGuard 0x00b50633).guard = pure none from rfl]
  rw [pure_bind, (secondGuard _).eq]
  rw [show (secondGuard 0x00b50633).guard = pure none from rfl]
  rw [pure_bind, (thirdGuard _).eq]
  have h := reset_ok.profile.guard 0x00b50633 rfl rfl
  have a : ((thirdGuard 0x00b50633).guard >>= (thirdGuard 0x00b50633).more)
      (setupState reset) = .ok (.RTYPE (.Regidx 11,.Regidx 10,.Regidx 12,.ADD)) (setupState reset) :=
    bind_step h rfl
  rw [a]
  intro bad
  cases bad

-- ADDI x1,x0,42 then SD x1,0(x0) and LD x2,8(x0). Reusing the value
-- from the previous doubleword would violate architectural memory.
private def crossWord : List RVFI.Event := [
  ⟨0,0x10000,0x02a00093,1,42,0,0,0,0,0⟩,
  ⟨1,0x10004,0x00103023,0,0,0,0,255,0,42⟩,
  ⟨2,0x10008,0x00803103,2,0,8,255,0,0,0⟩]

example : checks reset crossWord = true := by decide
example : checks reset (crossWord.modify 2 (fun e =>
    {e with rdata := 42, value := 42})) = false := by decide

example : Decoded 0x00100013 := by sail_decode
example : checks reset [⟨0,0x10000,0x00100013,0,0,0,0,0,0,0⟩] = true := by decide
example : checks reset [⟨0,0x10000,0x00100013,0,1,0,0,0,0,0⟩] = false := by decide
