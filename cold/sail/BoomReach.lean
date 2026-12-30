import SpecMap

/-! A constructive schedule at the BOOM cuts. One integer instruction is in
flight, its response writes an unused physical register, and retirement
exposes it through bank zero. No externally supplied per-instruction file,
map, ROB destination, architectural result, or matching hypothesis. -/
noncomputable section
namespace SailBridge.Retirement.BoomReach
open IntegerHW RetireHW Operands Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

structure BankState where
  map : Reg → Cell
  spare : Cell
  rf : RF

structure Aligned (q : BankState) (m : Machine) : Prop where
  rep : represents m q.map q.rf
  distinct : ∀ i j, q.map i = q.map j → i = j
  free : ∀ i, q.map i ≠ q.spare
  bound : q.spare < 100

def initial (m : Machine) : BankState :=
  ⟨fun i => i.zeroExtend 7, 32, fun p => m.reg (p.extractLsb' 0 5)⟩

theorem reset_ok (m : Machine) (old : Reg → Cell) :
    start old = image (initial m).map ∧ Aligned (initial m) m := by
  refine ⟨start_ok old, ?_, ?_, ?_, by change 32#7 < 100; decide⟩
  · intro i
    have low : (i.zeroExtend 7).extractLsb' 0 5 = i := by bv_decide
    dsimp only [initial]
    rw [low]
    exact ⟨by bv_decide,rfl⟩
  · intro i j; dsimp only [initial]; bv_decide
  · intro i; dsimp only [initial]; bv_decide

def pack (f : Reg → Cell) : Table :=
  f 31 ++ f 30 ++ f 29 ++ f 28 ++ f 27 ++ f 26 ++ f 25 ++ f 24 ++
  f 23 ++ f 22 ++ f 21 ++ f 20 ++ f 19 ++ f 18 ++ f 17 ++ f 16 ++
  f 15 ++ f 14 ++ f 13 ++ f 12 ++ f 11 ++ f 10 ++ f 9 ++ f 8 ++
  f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0

theorem unpack (f : Reg → Cell) : entry (pack f) = f := by
  funext i
  have cases :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by bv_decide
  rcases cases with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold entry pack <;> bv_decide

def off : RetireHW.ALU := ⟨0,0,0,0⟩
def sources (q : BankState) : Sources :=
  ⟨pack q.map, q.rf, ⟨(0,0,0),off,off,off⟩, fun _ => (0,0)⟩

theorem input_ok {q : BankState} {m : Machine} (ok : Aligned q m) (w : Word) :
    Operands.ready (sources q) m w := by
  dsimp only [Operands.ready,sources]
  rw [unpack]
  refine ⟨ok.rep,?_,?_⟩ <;>
    simp [exclusive,hits,port,RetireHW.write,RetireViews.boomWrite,select,off]


-- Swap one unused physical tag with the previous destination. A discarded
-- result (rd = 0) may overwrite the spare but changes no live mapping.
def replace (q : BankState) (rd : Reg) (v : Data) : BankState :=
  ⟨if rd = 0 then q.map else Operands.install q.map rd q.spare,
   if rd = 0 then q.spare else q.map rd, physical q.rf (1,q.spare,v)⟩

def commitPins (q : BankState) (rd : Reg) :=
  if rd = 0 then idle q.map rd q.spare else edge q.map rd q.spare

theorem swap {q : BankState} {m : Machine} (ok : Aligned q m) (rd : Reg) (v : Data) :
    commitPins q rd = image (replace q rd v).map ∧
    Aligned (replace q rd v) (Registers.write m rd v) := by
  by_cases nz : rd = 0
  · simp only [commitPins,replace,if_pos nz,idle_ok,true_and]
    refine ⟨?_,ok.distinct,ok.free,ok.bound⟩
    dsimp only
    rw [Operands.store_ok]
    intro i
    have no : ¬ (i ≠ 0 ∧ rd = i) := fun h => h.1 (h.2.symm.trans nz)
    simpa only [update,Registers.write,no,Ne.symm (ok.free i),and_false,if_false] using ok.rep i
  · simp only [commitPins,replace,if_neg nz,edge_ok,true_and]
    refine ⟨preserved m _ _ ok.rep rd _ v nz ok.bound (fun i _ => ok.free i),
      ?_, ?_, (ok.rep rd).1⟩
    · intro i j h
      dsimp only [Operands.install] at h
      split at h <;> split at h
      · exact ‹rd = i›.symm.trans ‹rd = j›
      · exact False.elim (ok.free _ h.symm)
      · exact False.elim (ok.free _ h)
      · exact ok.distinct i j h
    · intro i
      dsimp only [Operands.install]
      split
      · exact Ne.symm (ok.free rd)
      · exact fun h => ‹¬rd = i› (ok.distinct rd i h.symm)

def head : Rob :=
  let empty : Bank := ⟨0,0,0,0⟩
  ⟨0,1,0,0,0,0,{empty with valid := 1},empty,empty⟩

def dispatch (w : Word) (p old : Cell) : Bypasses :=
  let empty : Recent := ⟨0,0,0⟩
  let row := 0#10 ++ (d w).zeroExtend 6 ++ p ++ old
  ⟨⟨0,1,row⟩,empty,empty,empty,empty,empty,0⟩

structure Issue where
  word : Word
  lane : Lane
  env : BoomExtra

def wb (q : BankState) (i : Issue) : Port :=
  let (x,y,z) := place i.lane (fromFile i.lane i.env i.word (sources q) q.spare) off off
  RetireHW.write x y z i.lane

theorem writes_ok {q : BankState} {m : Machine} (ok : Aligned q m) (i : Issue) :
    wb q i = (1,q.spare,Mixed.alu (.boomUnit i.env) i.word m) := by
  unfold wb
  rw [sampled _ _ _ _ _ _ (input_ok ok _),response_ok]
  let a : RetireHW.ALU := ⟨1,0,q.spare,Mixed.alu (.boomUnit i.env) i.word m⟩
  have atLane (x y z : RetireHW.ALU) (h : select i.lane x y z = a) :
      RetireHW.write x y z i.lane = (1,a.dest,a.data) := by
    obtain ⟨en,dst,data⟩ := writes x y z i.lane
    rw [h] at en dst data
    exact Prod.ext (en.mpr ⟨rfl,rfl⟩) (Prod.ext dst data)
  have proof : let (x,y,z) := place i.lane a off off
               RetireHW.write x y z i.lane = (1,a.dest,a.data) := by
    have selected := placed i.lane a off off
    generalize place i.lane a off off = group at *
    rcases group with ⟨x,y,z⟩
    exact atLane x y z selected
  exact proof

def sample (q : BankState) (pc : Data) (n : Nat) (i : Issue) :=
  observed n pc i.word head (dispatch i.word q.spare (q.map (d i.word))) .first
    (physical q.rf (wb q i))

theorem step {q : BankState} {m : Machine} (ok : Aligned q m) (n : Nat) (i : Issue) :
    let v := (wb q i).2.2
    let ev := event n m.pc i.word (d i.word) v
    sample q m.pc n i = some ev ∧ Attempt m n i.word (some ev) ∧
      Aligned (replace q (d i.word) v) (commitWord m ev) := by
  let row := dispatch i.word q.spare (q.map (d i.word))
  have atHead : latest head.head row .first =
      0#10 ++ (d i.word).zeroExtend 6 ++ q.spare ++ q.map (d i.word) := rfl
  have same : (latest head.head row .first).extractLsb' 7 7 = q.spare := by
    rw [atHead]; bv_decide
  have reg : (latest head.head row .first).extractLsb' 14 6 = (d i.word).zeroExtend 6 := by
    rw [atHead]; bv_decide
  have kind : (latest head.head row .first).extractLsb' 20 2 = 0 := by
    rw [atHead]; bv_decide
  have ret : (slot head .first).2 = 1 := (slots head .first).2.mpr (by
    simp [architectural,RetireHW.ready,good,RetireHW.bit,select,head])
  have port : wb q i = (1,q.spare,(wb q i).2.2) := by rw [writes_ok ok]
  have emit : sample q m.pc n i = some (event n m.pc i.word (d i.word) (wb q i).2.2) := by
    have small : ((d i.word).zeroExtend 6).extractLsb' 0 5 = d i.word := by bv_decide
    change observed n m.pc i.word head row .first _ = _
    unfold observed
    rw [fields,reg,same,kind,ret]
    dsimp only
    rw [small,Operands.store_ok,port]
    simp only [and_self,if_true,update]
  refine ⟨emit,?_,?_⟩
  · rw [← emit]
    unfold sample
    rw [Operands.store_ok]
    have a := Attempt.fromBoomOperands m n i.word i.env head row .first i.lane q.spare
      off off q.rf [] (sources q) (input_ok ok _) same reg kind (by intro p h; cases h)
    cases i with
    | mk w j e => cases j <;> exact a
  · have h := (swap ok (d i.word) (wb q i).2.2).2
    by_cases zero : d i.word = 0
    · have sameRegs : ∀ x y, Registers.write m 0 x = Registers.write m 0 y := by
        intro x y
        simp [Registers.write]
        funext r
        split
        · rename_i eq; exact False.elim (eq.1 eq.2.symm)
        · rfl
      rw [zero,sameRegs _ 0] at h
      simp only [event,zero]
      exact ⟨h.rep,h.distinct,h.free,h.bound⟩
    · simp only [event,if_neg zero]
      exact ⟨h.rep,h.distinct,h.free,h.bound⟩

def next (q : BankState) (i : Issue) := replace q (d i.word) (wb q i).2.2

def runFile (q : BankState) (xs : List Issue) := xs.foldl next q

def emissions (q : BankState) (pc : Data) (n : Nat) : List Issue → List (Option RVFI.Event)
  | [] => []
  | i :: is => sample q pc n i :: emissions (next q i) (pc+4) (n+1) is

-- The maps can disagree between rename and retirement. Follow two
-- distinct edges with the same physical destination. No assumptions on
-- checkpoint contents at either edge are required in the clean schedule.
def pair (q : BankState) (i : Issue) :=
  let rd := d i.word
  let en : Bit := if rd = 0 then 0 else 1
  let target := (next q i).map
  (∀ s, spec q.map q.map s 0 0 0 0 en rd q.spare = image target) ∧
  idle q.map rd q.spare = image q.map ∧
  (∀ s, spec target q.map s 0 0 0 0 0 rd q.spare = image target) ∧
  commitPins q rd = image target

theorem pairedMaps (q : BankState) (i : Issue) : pair q i := by
  dsimp only [pair]
  refine ⟨fun s => ?_,idle_ok _ _ _,fun s => ?_,?_⟩
  · rw [speculative]
    by_cases zero : d i.word = 0 <;> simp [next,replace,zero]
  · rw [speculative,if_neg (by decide)]
  · dsimp only [commitPins,next,replace]
    split <;> first | apply idle_ok | apply edge_ok

def mapEdges (q : BankState) : List Issue → Prop
  | [] => True
  | i :: is => pair q i ∧ mapEdges (next q i) is

def programAt (prog : Image) (pc : Data) : List Issue → Prop
  | [] => True
  | i :: is => Sequence.lookup prog pc = some i.word ∧ Mixed.legal i.word ∧
      programAt prog (pc+4) is

theorem reach (prog : Image) (q : BankState) (m : Machine) (ok : Aligned q m)
    (n : Nat) (xs : List Issue) (words : programAt prog m.pc xs) :
    mapEdges q xs ∧ ((emissions q m.pc n xs).filterMap id).length = xs.length ∧
    ∃ last, History prog m n (emissions q m.pc n xs) last ∧ Aligned (runFile q xs) last := by
  induction xs generalizing q m n with
  | nil => exact ⟨trivial,rfl,m,.stop _ _,ok⟩
  | cons i is ih =>
    obtain ⟨fetch,legal,tail⟩ := words
    obtain ⟨emit,attempt,ok'⟩ := step ok n i
    obtain ⟨edges,len,last,hist,lastOk⟩ := ih (next q i) _ ok' (n+1) tail
    refine ⟨⟨pairedMaps q i,edges⟩, ?_,last,?_,lastOk⟩
    · rw [emissions,emit,List.filterMap_cons_some (by rfl),List.length_cons,List.length_cons]
      exact congrArg Nat.succ len
    · rw [emissions,emit]
      exact History.retire fetch legal attempt hist

-- All source data is generated from the original file and older writes.
-- The map correspondence is part of the conclusion, not a trace premise.
theorem refines (prog : Image) (m : Machine) (zero : m.reg 0 = 0)
    (old : Reg → Cell) (xs : List Issue) (words : programAt prog m.pc xs) :
    let q := initial m
    let last := runFile q xs
    start old = image q.map ∧ (∀ prior s, spec prior old s 1 0 0 0 0 0 0 = image q.map) ∧
    mapEdges q xs ∧
    ((emissions q m.pc 0 xs).filterMap id).map RVFI.Event.order = List.range' 0 xs.length ∧
    ∃ z final, run prog xs.length (setupState m) = .ok () z ∧ StateOK final z ∧
      ∀ r, last.rf (last.map r) = final.reg r := by
  obtain ⟨rst,ok⟩ := reset_ok m old
  obtain ⟨edges,len,final,hist,rep⟩ := reach prog _ _ ok 0 xs words
  obtain ⟨orders,z,ran,state⟩ := hist.refines (setupState_ok m zero)
  rw [len] at orders ran
  exact ⟨rst,fun prior s => specReset prior old s,edges,orders,z,final,ran,state,fun r => (rep.rep r).2⟩

end SailBridge.Retirement.BoomReach
