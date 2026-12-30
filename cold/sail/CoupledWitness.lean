import CoupledSail
noncomputable section
namespace SailBridge.Coupled.Witness
open IntegerHW RetireHW Reach Reach.Overlap Retirement.RocketOperands
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000

def rom (n : Nat) : Advance.Pins :=
  ⟨if n == 4 || n == 5 then 1 else 0,if n == 4 then 0x00100093 else 0x001080b3,
    0,0,0,0,0x40000002,0,0,0,0,0,0,0⟩

def stream : Env :=
  ⟨emptyPipe,by unfold cold normal emptyPipe; decide,
    ⟨Advance.Example.seed,Advance.Example.drive 0,rom⟩,fun _ => 0,fun _ => empty,
    fun _ => ⟨0,0,0,0,0⟩,fun n => {issue 0 0 0 with stall := if n == 4 then 1 else 0},
    fun _ => ⟨0,0,0,0⟩⟩

def program : Sequence.Image := [0x00100093,0x001080b3]

-- The image premise is over all clocks. Only two S2 responses are
-- enabled, with a head stall while the second instruction arrives.
theorem environment : Profile stream program := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro n
    simp only [externalOK,stream,Overlap.issue,Recovery.isolated,noCollision]
    decide
  · intro n _ _
    simp [stream,rom]
  · intro n _ _ yes
    change (rom n).valid = 1 at yes
    have chosen : n = 4 ∨ n = 5 := by
      apply Classical.byContradiction
      intro no
      simp [rom,(not_or.mp no).1,(not_or.mp no).2] at yes
    rcases chosen with rfl|rfl
    · have pc : (atTick stream 4).front.f.b = 0x80000000 := by native_decide
      rw [pc]
      change _ ∧ (0x00100093#32).extractLsb' 0 2 = 3 ∧ Advance.wordOK program _ 0x00100093
      simp only [Advance.wordOK,Mixed.legal,IntegerHW.valid,validI,validW]
      decide
    · have pc : (atTick stream 5).front.f.b = 0x80000004 := by native_decide
      rw [pc]
      change _ ∧ (0x001080b3#32).extractLsb' 0 2 = 3 ∧ Advance.wordOK program _ 0x001080b3
      simp only [Advance.wordOK,Mixed.legal,IntegerHW.valid,validI,validW]
      decide

def bus := Connected.bus (tile stream)

theorem schedule :
    (bus 4).valid = 1 ∧ (bus 4).stall = 1 ∧
    (bus 5).valid = 1 ∧ (bus 5).pc = 0x80000000 ∧
    (bus 6).valid = 1 ∧ (bus 6).pc = 0x80000004 ∧
    (bus 8).redirect = 1 ∧
    (Reach.pins stream.seed bus 8).retire = 1 ∧ (Reach.pins stream.seed bus 9).retire = 1 ∧
    count stream.seed bus 0 7 = 2 ∧
    Retirement.RocketOperands.read (atTick stream 10).core.rf 1 = 2 := by
  native_decide

theorem result :
    let m : Sequence.Machine := {Sequence.reset with
      pc := 0x80000000
      reg := Retirement.RocketOperands.read stream.file}
    ∃ z last, Sequence.run program 2 (Sequence.setupState m) = .ok () z ∧
      Sequence.StateOK last z ∧ last.reg 1 = 2 ∧
      ∀ r, Retirement.RocketOperands.read (atTick stream 10).core.rf r = last.reg r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,two,reg⟩ := schedule
  have ran := refines environment 7
  unfold bus at two
  rw [two] at ran
  obtain ⟨z,last,executed,state,all⟩ := ran
  exact ⟨z,last,executed,state,(all 1).symm.trans reg,all⟩

end SailBridge.Coupled.Witness
