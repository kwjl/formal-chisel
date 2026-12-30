import WindowRTLPath

/-! A three-transition path through enqueue, grant and completion.
The grant is the p32 winner of the translated collapsing queue. -/
noncomputable section
namespace SailBridge.WindowRTL.Witness
open RetireHW Retirement Retirement.Schedule Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def idle : Port := ⟨0,0⟩
def alu : Result := ⟨BoomReach.off,0,0,0,0⟩
def empty (enq : Bit) : Cycle :=
  let b : Branch := ⟨0,0,0⟩
  ⟨⟨1,1,enq,0,0,idle,idle,idle,idle,idle,idle,idle,idle,idle,idle⟩,
    ⟨alu,alu,alu⟩,⟨b,b,b,0⟩⟩

def complete (data : BitVec 64) : Cycle :=
  {empty 0 with alu := ⟨⟨⟨1,0,32,data⟩,4,0,0,0⟩,alu,alu⟩}

def rob (w : Word) : Rob :=
  {BoomReach.head with head := 1, a := ⟨2,w,0,0⟩}

theorem path (m : Machine) (e : IntegerHW.BoomExtra) (w : Word) :
    ∃ q x w' es,
      Track exampleCode (startCore m) [] .first 1 q [] x [] w' es ∧
      w' = step .first (step .first (step .first w (empty 1)) (empty 0))
        (complete (Mixed.alu (.boomUnit e) 0x00100093 m)) ∧
      (slot (rob w') .first).2 = 1 ∧ x.tag = 32 ∧ x.op.word = 0x00100093 ∧ q.pc = m.pc ∧ q.order = 0 := by
  let q := startCore m
  let x := Schedule.first e
  have fresh : Schedule.fresh q.committed x.tag := by
    refine ⟨by change (32#7) < 100; decide,?_⟩
    intro i
    change i.zeroExtend 7 ≠ 32
    bv_decide -structures -enums
  have new : New .first 1 (empty 1) := by
    refine ⟨⟨by change (1#2) ≠ 3; decide,?_⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
    · simp [external,hit,empty,idle]
    · intro l
      cases l <;> simp [targets,live,result,select,empty,alu,BoomReach.off]
  have hold : Hold .first 1 (empty 0) := by
    refine ⟨⟨new.normal,new.other⟩,?_,new.unique⟩
    simp [alloc,empty]
  let offer := SailBridge.Issue.fire SailBridge.Issue.later 0
  have pu : offer = ⟨0x0400,1,4,32,0,1,0⟩ := SailBridge.Issue.reversed.2.2
  have boot := Track.enqueue (prog := exampleCode) (init := q) (jobs := []) w (empty 1)
    x.op x.tag new fresh (by simp)
  have dest : offer.dst = x.tag := by rw [pu]; rfl
  have left : offer.src = (before q []).tags (IntegerHW.a x.op.word) := by
    rw [pu]; dsimp only [before,q,startCore,x,Schedule.first,BoomReach.initial,List.foldl_nil,released]; decide
  have right : offer.rhs = (before q []).tags (IntegerHW.b x.op.word) := by
    rw [pu]; dsimp only [before,q,startCore,x,Schedule.first,BoomReach.initial,List.foldl_nil,released]; decide
  have issue := Track.issue (empty 0) offer boot hold (by rw [pu]; rfl) (by rw [pu])
    rfl ⟨trivial,trivial⟩ dest left right
  let v := Mixed.alu (.boomUnit e) 0x00100093 m
  have out : Schedule.response q [] x offer = (1,32,v) := by
    unfold Schedule.response
    rw [SailBridge.Issue.accepted_eq,
      SailBridge.Issue.launched _ _ _ dest left right]
    exact BoomReach.writes_ok (BoomReach.reset_ok m (BoomReach.initial m).map).2 x.op
  have aim : targets (complete v).alu (complete v).control .first (address .first 1) := by
    refine ⟨⟨rfl,rfl,?_,?_,?_⟩,rfl⟩ <;> simp [cancel,complete,empty]
  have done := Track.complete (complete v) .first issue ⟨hold.normal,hold.other⟩ hold.keep aim rfl rfl
    (congrArg Phase.issued out)
  let status := step .first (step .first (step .first w (empty 1)) (empty 0)) (complete v)
  have flush : bit status 1 = false := (tracks done).2.mpr rfl
  have fired : (slot (rob status) .first).2 = 1 := by
    apply (slots _ _).2.mpr
    refine ⟨⟨.inl rfl,rfl,rfl,rfl,rfl,?_,⟨flush,?_⟩,trivial⟩,?_⟩ <;> dsimp only [rob,select] <;> decide
  exact ⟨_,_,_,_,done,rfl,fired,rfl,rfl,rfl,rfl⟩

-- Preserve the observed vector and selected row when passing to Sail.
theorem runOne (m : Machine) (e : IntegerHW.BoomExtra) (w : Word)
    (pc : m.pc = 0x80000000) (zero : m.reg 0 = 0) :
    ∃ q x w' es b,
      Track exampleCode (startCore m) [] .first 1 q [] x [] w' es ∧
      (slot (rob w') .first).2 = 1 ∧ names (rob w') .first b x ∧
      Schedule.Path exampleCode (startCore m) [] (es ++ [sample q x (rob w') .first b])
        (Schedule.commit q x) [] ∧
      ∃ t last, run exampleCode 1 (setupState m) = .ok () t ∧ StateOK last t ∧
        ∀ i, q.rf ((Schedule.commit q x).committed i) = last.reg i := by
  obtain ⟨q,x,w',es,p,_,fire,tag,insn,eq,first⟩ := path m e w
  let row := BoomReach.dispatch x.op.word x.tag 1
  let b := {row with a := {row.a with row := 1}}
  have own : names (rob w') .first b x := by
    have word : latest (rob w').head b .first =
        0#10 ++ (IntegerHW.d x.op.word).zeroExtend 6 ++ x.tag ++ 1#7 := rfl
    unfold names
    rw [word]
    bv_decide -structures -enums
  have fetch : Sequence.lookup exampleCode q.pc = some x.op.word := by
    rw [eq,pc,insn]; decide
  have legal : Mixed.legal x.op.word := by
    rw [insn]
    simp only [Mixed.legal,IntegerHW.valid,IntegerHW.validI,IntegerHW.validW]
    decide
  have hist := WindowRTL.retire (rob w') b p fire own fetch legal
  obtain ⟨count,_,t,last,ran,done,_,_,reads⟩ := Schedule.fromReset m zero hist
  rw [← count] at ran
  change run exampleCode (q.order + 1) _ = _ at ran
  rw [first] at ran
  exact ⟨_,_,_,_,_,p,fire,own,hist,t,last,ran,done,reads⟩

end SailBridge.WindowRTL.Witness
