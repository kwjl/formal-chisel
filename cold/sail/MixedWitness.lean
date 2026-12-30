import MixedSchedule
import MemoryWitness

/-! The load put into x3 is consumed by a real integer schedule.
The BOOM schedule allocates p32 for the LD and p33 for ADDI. -/
noncomputable section
namespace SailBridge.InFlight.Interleave.Example
open Sequence RVFI Retirement IntegerHW Reach Reach.Recovery
open InFlight.Witness
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def program : Image := [0x0020b023,0x0000b183,0x00118213]
def blocks (a old d : Data) : List Block :=
  [.integer 0,.access (view (stale a old d)) (sd a d),.integer 0,.integer 0,
    .access (view (ready a old d)) (ld a d),.integer 1]

theorem prefixSteps (forward : Bool) (a old d : Data)
    (fits : a < 0x4000000000) (align : a.extractLsb' 0 3 = 0)
    {b : Bool} {f g h z : Backend b}
    (st : Delivery (stale a old d) (sd a d) f g)
    (ldw : Delivery (ready a old d) (ld a d) g h) {v : Core}
    (use : Step program (finish a old d) h (.integer 1) v z) :
    Interleave.Path program (initialCore a old d) f (blocks a old d) v z := by
  obtain ⟨before,afterDrain⟩ := routes forward a old d
  have sw : lookup program (stale a old d).pc = some (sd a d).insn := by
    change lookup program 0x80000000 = some 0x0020b023
    decide
  have lw : lookup program (ready a old d).pc = some (ld a d).insn := by
    rw [readyPC]
    change lookup program 0x80000004 = some 0x0000b183
    decide
  have ds : Decoded (sd a d).insn := InFlight.Witness.decoded _ (by simp [boot,InFlight.Witness.image,sd])
  have dl : Decoded (ld a d).insn := InFlight.Witness.decoded _ (by simp [boot,InFlight.Witness.image,ld])
  exact .more (.silent f (.read _ 7 (index a)))
    (.more (.access (store b a old d fits align) (.inr (MemHW.decodeStore 0x0020b023 (by decide))) ds sw st)
    (.more (.silent g before) (.more (.silent g afterDrain)
    (.more (.access (load b a old d fits align) (.inl (MemHW.decodeLoad 0x0000b183 (by decide))) dl lw ldw)
    (.more use (.stop ..))))))

theorem nextPC (a old d : Data) : (finish a old d).pc = 0x80000008 := by
  change (Sequence.advance (view (ready a old d)) (ld a d)).pc = _
  rw [Sequence.advance]
  simp only [Sequence.effect,ld,MemHW.decodeLoad 0x0000b183 (by decide),predict]
  decide

theorem legal : Mixed.legal 0x00118213 := by
  simp only [Mixed.legal,IntegerHW.valid,validI,validW]
  decide

theorem boom (env : BoomExtra) (a old d : Data)
    (fits : a < 0x4000000000) (align : a.extractLsb' 0 3 = 0) :
    ∃ v z, Interleave.Path program (initialCore a old d)
      (.boom (Schedule.startCore (machine a old d)) []) (blocks a old d) v (.boom z []) ∧
      v.count = 3 := by
  let q := Schedule.startCore (machine a old d)
  let j := {q with pc := (pending a old d).pc, order := q.order+1}
  let r := replaceAt j 32 (ld a d) (finish a old d).pc
  have fresh : Schedule.fresh j.committed 32 := by
    refine ⟨by decide,?_⟩
    intro i
    change i.zeroExtend 7 ≠ 32
    bv_decide -structures -enums
  have room : Schedule.fresh r.committed 33 := by
    refine ⟨by decide,?_⟩
    intro i
    change (if 3#5 = i then 32#7 else i.zeroExtend 7) ≠ 33
    bv_decide -structures -enums
  let x : Schedule.Job := ⟨⟨0x00118213,.first,env⟩,33,.waiting⟩
  let p := Schedule.execute (Schedule.before r []) r.rf x
  let t := {r with rf := Operands.physical r.rf p}
  let y := {x with phase := Schedule.Phase.done}
  let z := Schedule.commit t y
  let es := [none,none,none,Schedule.output t y]
  have code : lookup program t.pc = some x.op.word := by
    change lookup program (finish a old d).pc = some 0x00118213
    rw [nextPC]
    change lookup program 0x80000008 = some 0x00118213
    decide
  have path : Schedule.Path program r [] es z [] :=
    .tick (.append r [] x.op 33 room (by simp))
    (.tick (.issue r [] x [] rfl ⟨trivial,trivial⟩)
    (.tick (.writeback r [] {x with phase := .issued p} [] p rfl)
    (.tick (.retire t y [] rfl code legal) (.stop z []))))
  have inv := (delivered (u := stale a old d) (e := sd a d)
    (f := .boom q []) ⟨Schedule.init _,rfl⟩ (.skip q rfl))
  have post : represents (finish a old d) (.boom r []) :=
    delivered (u := ready a old d) (e := ld a d) (f := .boom j [])
      (by
        obtain ⟨pr,ord⟩ := inv
        exact ⟨⟨rfl,pr.released_ok,pr.separate,trivial⟩,ord⟩) (.load j 32 (by change (3#5) ≠ 0; decide) fresh)
  have len := (Schedule.historyOf path post.1).1
  change 3 = 2 + (es.filterMap id).length at len
  have k : (es.filterMap id).length = 1 := by omega
  have h := Step.jobs (finish a old d) path
  rw [k] at h
  exact ⟨_,z,prefixSteps true a old d fits align (.skip q rfl) (.load j 32 (by change (3#5) ≠ 0; decide) fresh) h,rfl⟩

def single : Stream
  | 0 => Overlap.issue 1 0x00118213 0x80000008
  | _+1 => Overlap.issue 0 0 0

theorem rocket (file : RocketOperands.File) (oldPorts : Nat → RocketOperands.Pending)
    (resp : Nat → BitVec 1) (a old d : Data)
    (fits : a < 0x4000000000) (align : a.extractLsb' 0 3 = 0) :
    ∃ v z, Interleave.Path program (initialCore a old d)
      (.rocket file) (blocks a old d) v (.rocket z) ∧ v.count = 3 := by
  let st := RocketOperands.store file 0 (~~~0) 0
  let f := RocketOperands.store st 1 (~~~3) d
  let seed := Overlap.emptyPipe
  let v := wired seed single f oldPorts resp
  let pipe := atCycle seed v
  have free (t) : isolated (single t) := by
    cases t <;> simp only [isolated,noCollision,single,Overlap.issue] <;> decide
  have stable (t : Nat) : clear {v t with redirect := 0} := by
    have noReplay : (v t).mreplay = 0 := by
      cases t with
      | zero => rfl
      | succ k =>
        have off : (v k).retry = 0 := by change (single k).retry = 0; cases k <;> rfl
        exact (wiring seed single f oldPorts resp k).1.trans (Recovery.Witness.replayOff _ _ off)
    have raw : clear {single t with redirect := 0, mreplay := 0} := by
      cases t <;> simp [clear,single,Overlap.issue]
    dsimp only [clear] at *
    rw [noReplay]
    exact raw
  have norm (t) : normal (pipe t) := by
    induction t with
    | zero => simp [pipe,atCycle,seed,Overlap.emptyPipe,normal]
    | succ t ih => exact (Recovery.Witness.progression (pipe t) (v t) ih (stable t)).1
  have prog (t) := Recovery.Witness.progression (pipe t) (v t) (norm t) (stable t)
  have still (t) (h : (pipe t).m.valid ≠ 1) : (v t).redirect = 0 :=
    (congrArg Prod.snd (redirectWire seed single f oldPorts resp t)).trans
      (Recovery.Witness.noRedirect _ _ _ h)
  have first := (prog 0).2.2.2 (still 0 (by change (0#1) ≠ 1; decide))
  have second := (prog 1).2.2.2 (still 1 (by rw [show (pipe 1).m.valid = 0 from first.2]; decide))
  have fired : (pins seed v 3).retire = 1 :=
    (prog 3).2.2.1.trans ((prog 2).2.1.trans (second.2.trans first.1))
  have init : Reach.empty seed := by simp [Reach.empty,liveM,seed,Overlap.emptyPipe]
  have code : imageOK program seed v 0 1 (finish a old d).pc := by
    rw [imageOK,if_pos fired,nextPC]
    exact ⟨rfl,rfl,legal,trivial⟩
  have n : count seed v 0 1 = 1 := by rw [count,if_pos fired]; rfl
  have step := Step.cycles (finish a old d) f seed single oldPorts resp init free 1 code
  unfold v at n
  rw [n] at step
  exact ⟨_,_,prefixSteps false a old d fits align (.rocket file) (.rocket st) step,rfl⟩

end SailBridge.InFlight.Interleave.Example
