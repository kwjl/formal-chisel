import BoomReach

/-! Two in-flight BOOM instructions. Issue after rename, complete the
younger one first, observe both integer retirements in program order.
The younger destination may equal the older architectural destination.
This checks a schedule at the cuts, not the choice of the issue queue. -/
noncomputable section
namespace SailBridge.Retirement.BoomReach
open IntegerHW RetireHW Operands Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def independent (i j : Issue) :=
  d i.word ≠ a j.word ∧ d i.word ≠ b j.word

structure Spare (q : BankState) (p : Cell) : Prop where
  bound : p < 100
  fresh : ∀ r, q.map r ≠ p
  distinct : q.spare ≠ p

-- The same map before and after the older write. During early issue the
-- older physical destination need not even contain a meaningful value.
def late (q : BankState) (i : Issue) (p : Cell) :=
  {next q i with spare := p}

def early (q : BankState) (i : Issue) (p : Cell) :=
  {late q i p with rf := q.rf}

def finish (q : BankState) (p : Cell) (i j : Issue) :=
  physical (physical q.rf (wb (early q i p) j)) (wb q i)

theorem freshAfter {q : BankState} {p : Cell} (spare : Spare q p) (i : Issue) {m : Machine}
    (ok : Aligned (next q i) m) : Aligned (late q i p) m := by
  refine ⟨ok.rep,ok.distinct,?_,spare.bound⟩
  intro r
  dsimp only [late,next,replace]
  split
  · exact spare.fresh r
  · unfold Operands.install
    split
    · exact spare.distinct
    · exact spare.fresh r

theorem sameReads {q : BankState} {p : Cell} {i j : Issue}
    (safe : independent i j) :
    fetch (sources (early q i p)) j.lane j.word =
      fetch (sources {q with spare := p}) j.lane j.word := by
  have same (r : Reg) (h : d i.word ≠ r) : (early q i p).map r = q.map r := by
    dsimp only [early,late,next,replace]
    split
    · rfl
    · exact if_neg h
  have tags : names (sources (early q i p)).tags j.word =
      names (sources {q with spare := p}).tags j.word := by
    rw [Operands.lookup,Operands.lookup]
    dsimp only [sources]
    rw [unpack,unpack,same _ safe.1,same _ safe.2]
  unfold fetch
  rw [tags]
  rfl

theorem issuedEarly {q : BankState} {p : Cell} {i j : Issue} {m : Machine}
    (ok : Aligned q m) (spare : Spare q p) (safe : independent i j)
    (later : Aligned (late q i p) (commitWord m
      (event 0 m.pc i.word (d i.word) (wb q i).2.2))) :
    wb (early q i p) j = wb (late q i p) j := by
  have before : Aligned {q with spare := p} m :=
    ⟨ok.rep,ok.distinct,spare.fresh,spare.bound⟩
  have unchanged (r : Reg) (diff : d i.word ≠ r) :
      (commitWord m (event 0 m.pc i.word (d i.word) (wb q i).2.2)).reg r = m.reg r :=
    if_neg (fun h => diff h.2)
  unfold wb fromFile
  rw [sameReads safe,fetched _ _ _ _ (input_ok before _),fetched _ _ _ _ (input_ok later _),
      unchanged _ safe.1,unchanged _ safe.2]
  rfl

theorem commute (rf : RF) (x y : Port) (sep : x.2.1 ≠ y.2.1) :
    physical (physical rf x) y = physical (physical rf y) x := by
  simp only [Operands.store_ok]
  funext r
  unfold update
  by_cases h : x.1 = 1 ∧ x.2.1 = r
  · have hy : ¬ (y.1 = 1 ∧ y.2.1 = r) := fun k => sep (h.2.trans k.2.symm)
    rw [if_neg hy,if_pos h,if_pos h]
  · simp only [if_neg h]

def seen (q : BankState) (i : Issue) (pc : Data) (n : Nat) (rf : RF) :=
  observed n pc i.word head (dispatch i.word q.spare (q.map (d i.word))) .first rf

theorem sameSlot (q : BankState) (i : Issue) (pc : Data) (n : Nat) (x y : RF)
    (same : x q.spare = y q.spare) : seen q i pc n x = seen q i pc n y := by
  have dest : (latest head.head (dispatch i.word q.spare (q.map (d i.word))) .first).extractLsb' 7 7 =
      q.spare := by
    change (0#10 ++ (d i.word).zeroExtend 6 ++ q.spare ++ q.map (d i.word)).extractLsb' 7 7 = _
    bv_decide
  unfold seen observed
  rw [fields]
  dsimp only
  rw [dest,same]

theorem storeImage {q : BankState} {m : Machine} (ok : Aligned q m) (i : Issue) :
    physical q.rf (wb q i) = (next q i).rf := by
  change physical q.rf (wb q i) = physical q.rf (1,q.spare,(wb q i).2.2)
  rw [writes_ok ok]

theorem reversed {q : BankState} {p : Cell} {i j : Issue} {m : Machine}
    (ok : Aligned q m) (spare : Spare q p) (safe : independent i j)
    (prog : Image) (words : programAt prog m.pc [i,j])
    (s : State) (init : StateOK m s) :
    let t := late q i p
    let rf := finish q p i j
    let events := [seen q i m.pc 0 rf, seen t j (m.pc+4) 1 rf]
    pair q i ∧ pair t j ∧ rf = (next t j).rf ∧
    ∃ z last, History prog m 0 events last ∧ run prog 2 s = .ok () z ∧ StateOK last z ∧
      ∀ r, rf ((next t j).map r) = last.reg r := by
  obtain ⟨fetchI,legalI,fetchJ,legalJ,_⟩ := words
  let t := late q i p
  let ev := event 0 m.pc i.word (d i.word) (wb q i).2.2
  obtain ⟨fireI,attemptI,aligned⟩ := step ok 0 i
  have ready : Aligned t (commitWord m ev) := freshAfter spare i aligned
  obtain ⟨fireJ,attemptJ,done⟩ := step ready 1 j
  have sep : (wb q i).2.1 ≠ (wb t j).2.1 := by
    rw [writes_ok ok,writes_ok ready]
    exact spare.distinct
  have order : finish q p i j = (next t j).rf := by
    unfold finish
    rw [issuedEarly ok spare safe ready,← commute q.rf (wb q i) (wb t j) sep,
        storeImage ok,← storeImage ready]
    rfl
  have first : seen q i m.pc 0 (finish q p i j) = some ev := by
    refine Eq.trans (sameSlot q i _ _ _ (physical q.rf (wb q i)) ?_) fireI
    rw [order,← storeImage ready,storeImage ok,writes_ok ready]
    change physical t.rf (1,p,_) q.spare = t.rf q.spare
    rw [Operands.store_ok]
    exact if_neg (fun h => spare.distinct h.2.symm)
  have second : seen t j (m.pc+4) 1 (finish q p i j) =
      some (event 1 (m.pc+4) j.word (d j.word) (wb t j).2.2) := by
    rw [order,← storeImage ready]
    exact fireJ
  have younger := History.retire (m := commitWord m ev) fetchJ legalJ attemptJ (.stop _ _)
  have path := History.retire fetchI legalI attemptI younger
  obtain ⟨_,z,ran,last⟩ := path.refines init
  dsimp only
  refine ⟨pairedMaps _ _,pairedMaps _ _,order,z,_,?_,ran,last,?_⟩
  · rw [first,second]
    exact path
  · intro r
    rw [order]
    exact (done.rep r).2

-- Two writers of x1. x1 is not read by either. The younger ALU
-- writes p33 first and the older ALU writes p32 last.
theorem twoWriters (x y : BoomExtra) :
    let m := {Sequence.reset with pc := 0x80000000}
    let q := initial m
    let i : Issue := ⟨0x00100093,.first,x⟩
    let j : Issue := ⟨0x00200093,.third,y⟩
    let prog : Image := [i.word,j.word]
    let rf := finish q 33 i j
    let t := late q i 33
    ∃ z last, run prog 2 (setupState m) = .ok () z ∧ StateOK last z ∧
      History prog m 0 [seen q i m.pc 0 rf,seen t j (m.pc+4) 1 rf] last ∧
      rf 33 = last.reg 1 := by
  let m := {Sequence.reset with pc := 0x80000000}
  let i : Issue := ⟨0x00100093,.first,x⟩
  let j : Issue := ⟨0x00200093,.third,y⟩
  have fresh : Spare (initial m) 33 := by
    refine ⟨by decide, ?_, by change (32#7) ≠ 33; decide⟩
    intro r
    change r.zeroExtend 7 ≠ 33
    bv_decide
  have ind : independent i j := by
    simp only [independent,i,j,d,a,b]
    decide
  have code : programAt [i.word,j.word] m.pc [i,j] := by
    refine ⟨?_,?_,?_,?_,trivial⟩
    · simp only [m,i,j]; decide
    · simp only [i,Mixed.legal,valid,validI,validW]; decide
    · simp only [m,i,j]; decide
    · simp only [j,Mixed.legal,valid,validI,validW]; decide
  obtain ⟨_,_,_,z,last,h,ran,state,agree⟩ := reversed (reset_ok m (fun _ => 0)).2
    fresh ind _ code _ (setupState_ok _ rfl)
  have cell : (next (late (initial m) i 33) j).map 1 = 33 := by
    dsimp only [next,late,replace,i,j,d]
    rw [if_neg (by decide)]
    exact if_pos (by decide)
  have one := agree 1
  rw [cell] at one
  exact ⟨z,last,ran,state,h,one⟩

end SailBridge.Retirement.BoomReach
