import RetireTrace

noncomputable section
namespace SailBridge.Retirement
open IntegerHW IntegerViews Sequence RetireHW RetireViews
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

-- The issuing unit controls are valid, ALU selected, integer destination.
-- Each view starts at the named execution registers of that actual
-- instance in BoomCore and ends at its four physical response pins.
def response (j : Lane) (ex : BoomExtra) (w : Word) (m : Machine) (pdst : Cell) :
    RetireHW.ALU :=
  let x := m.reg (a w)
  let y := m.reg (b w)
  let (dw,fn,l,r,_,_,_,mov,sel,ip,p) := boomD w 0 0
  let (dw,fn,l,r,mov,rvc,sfb,p,sel) := boomRead dw fn l r mov 0 0 p sel
  let (dw,fn,l,r,mov,rvc,sfb,p,i) := boomTransfer dw fn l r mov rvc sfb p sel (ip.zeroExtend 64)
  let (x,y) := boomSources 0 0 ex.prs1 0 x y 0 0 0 0 0 0 0 0 0 0 0 0
  let run := select j boomLane0 boomLane1 boomLane2
  let (valid,dst,kind,value) := run l r dw fn x y i mov rvc sfb ex.br ex.pred ex.alias
    ex.pc ex.lob ex.edge p ex.prs1 1 1 pdst 0
  ⟨valid,kind,dst,value⟩

theorem response_ok (j : Lane) (ex : BoomExtra) (w : Word) (m : Machine) (p : Cell) :
    response j ex w m p = ⟨1,0,p,Mixed.alu (.boomUnit ex) w m⟩ := by
  cases j <;> rfl

def place (j : Lane) (issued u v : RetireHW.ALU) :=
  select j (issued,u,v) (u,issued,v) (u,v,issued)

theorem placed (j : Lane) (issued u v : RetireHW.ALU) :
    let (x,y,z) := place j issued u v
    select j x y z = issued := by
  cases j <;> rfl

-- No response-pin value or write-enable assumption. The issue and
-- commit lanes are independent. The two other result ports are arbitrary.
theorem Attempt.fromExe (m : Machine) (n : Nat) (w : Word)
    (e : BoomExtra) (r : Rob) (b : Bypasses) (lane exec : Lane)
    (p : Cell) (u v : RetireHW.ALU) (rf : RF) (ws : List Port)
    (same : (latest r.head b lane).extractLsb' 7 7 = p)
    (reg : (latest r.head b lane).extractLsb' 14 6 = (d w).zeroExtend 6)
    (kind : (latest r.head b lane).extractLsb' 20 2 = 0)
    (live : survives p ws) :
    let (x,y,z) := place exec (response exec e w m p) u v
    Attempt m n w (observed n m.pc w r b lane
      (ws.foldl update (update rf (RetireHW.write x y z exec)))) := by
  have eq := placed exec (response exec e w m p) u v
  generalize place exec (response exec e w m p) u v = t at eq ⊢
  obtain ⟨x,y,z⟩ := t
  change select exec x y z = _ at eq
  rw [response_ok] at eq
  apply Attempt.boom e r b lane exec x y z rf ws
  all_goals first | assumption | rw [eq] <;> assumption

-- A concrete, nonempty history at the cuts. Rocket first observes a
-- negative acknowledgement, then accepts a retry. An independent BOOM
-- observation commits the same word from a single live ROB entry.
theorem paired {program : Image} {m : Machine} {w : Word}
    (fetch : lookup program m.pc = some w) (legal : Mixed.legal w)
    (zero : m.reg 0 = 0) (e : RocketExtra) (pc : e.pc.signExtend 64 = m.pc)
    (u : Advance) (path : clearPath u) (p : Side) (free : ¬collision p) (b : BoomExtra) :
    ∃ x y, History program m 0 [none, some x] (commitWord m x) ∧
      History program m 0 [some y] (commitWord m y) ∧
      ∀ r, (commitWord m x).reg r = (commitWord m y).reg r := by
  have start := setupState_ok m zero
  have retry := (rocket_step e w legal m _ start 0 u {p with nack := 1} path free pc).1.mpr
    (by change (1#1) ≠ 0; decide)
  have idle := Attempt.rocket (m := m) (n := 0) (w := w) e u {p with nack := 1} path free pc
  rw [retry] at idle
  have fire := (rocket_step e w legal m _ start 0 u {p with nack := 0} path free pc).1
  have step := Attempt.rocket (m := m) (n := 0) (w := w) e u {p with nack := 0} path free pc
  obtain ⟨x,yes⟩ : ∃ x, rocketEvent u {p with nack := 0} e w m 0 = some x := by
    cases h : rocketEvent u {p with nack := 0} e w m 0 with
    | none => exact False.elim (fire.mp h rfl)
    | some x => exact ⟨x,rfl⟩
  rw [yes] at step
  have left := History.quiet idle (History.retire fetch legal step (.stop _ _))
  let bank : Bank := ⟨0,0,0,0⟩
  let rob : Rob := ⟨0,1,0,0,0,0,{bank with valid := 1},bank,bank⟩
  let empty : Recent := ⟨0,0,0⟩
  let row : BitVec 30 := 0#10 ++ (d w).zeroExtend 6 ++ 1#7 ++ 0#7
  let bypass : Bypasses := ⟨⟨0,1,row⟩,empty,empty,empty,empty,empty,0⟩
  let off : RetireHW.ALU := ⟨0,0,0,0⟩
  have atHead : latest rob.head bypass .first = row := rfl
  have commit := Attempt.fromExe m 0 w b rob bypass .first .first 1 off off (fun _ => 0) []
    (by rw [atHead]; change row.extractLsb' 7 7 = 1; unfold row; bv_decide)
    (by rw [atHead]; unfold row; bv_decide)
    (by rw [atHead]; unfold row; bv_decide)
    (by intro q h; cases h)
  have ready : (slot rob .first).2 = 1 := (slots rob .first).2.mpr (by
    simp [architectural, RetireHW.ready,good,RetireHW.bit,select,rob,bank])
  dsimp only [place,select,observed] at commit
  rw [fields, atHead] at commit
  have kind : row.extractLsb' 20 2 = 0 := by unfold row; bv_decide
  simp only [ready,kind,and_self,if_true] at commit
  have right := History.retire fetch legal commit (.stop _ _)
  exact ⟨x,_,left,right,(left.agree right zero rfl).2⟩

end SailBridge.Retirement
