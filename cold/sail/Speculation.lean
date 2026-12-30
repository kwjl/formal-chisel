import FreeList
import Checkpoint
import BoomReorder

/-! A speculative window before any older architectural write. Connect
the integer free list, checkpoint bank and physical data path. Payloads
of discarded instructions need not be legal or match the static image. -/
noncomputable section
namespace SailBridge.Retirement.Speculation
open Sequence RetireHW IntegerHW BoomReach Operands
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

-- A blocked unresolved head cannot authorize a younger retirement,
-- even when both of the other banks are valid and ready.
def blocked (b c : Bank) : Rob :=
  {head with a := ⟨1,1,0,0⟩, b := b, c := c}

theorem noCommit (b c : Bank) (j : Lane) : (slot (blocked b c) j).2 ≠ 1 := by
  intro h
  have yes := (slots _ _).2.mp h
  cases j <;>
    simp [architectural,RetireHW.ready,blocked,head,bit,select,RetireHW.clear,good] at yes

-- The physical write address does not depend on the operand data or
-- on whether the eventual instruction will match the program image.
theorem address (q : BankState) (i : Issue) : (wb q i).2.1 = q.spare := by
  unfold wb
  let out := fromFile i.lane i.env i.word (sources q) q.spare
  have dst : out.dest = q.spare := by
    unfold out fromFile
    generalize fetch _ _ _ = vals
    rcases vals with ⟨x,y⟩
    generalize i.lane = lane
    cases lane <;> rfl
  have eq : let (x,y,z) := place i.lane out BoomReach.off BoomReach.off
            (RetireHW.write x y z i.lane).2.1 = q.spare := by
    have here := placed i.lane out BoomReach.off BoomReach.off
    generalize place i.lane out BoomReach.off BoomReach.off = bundle at *
    rcases bundle with ⟨x,y,z⟩
    obtain ⟨_,pin,_⟩ := writes x y z i.lane
    exact pin.trans ((congrArg RetireHW.ALU.dest here).trans dst)
  exact eq

structure Window where
  pool : FreeList.State
  maps : Checkpoint.State
  rf : RF

def bank (w : Window) : BankState := ⟨w.maps.m,w.pool.a.2,w.rf⟩

def request (w : Window) (i : Issue) : Bit :=
  if w.pool.a.1 = 1 ∧ d i.word ≠ 0 then 1 else 0

def rename (w : Window) (i : Issue) : Checkpoint.Input :=
  ⟨⟨0,0,request w i,d i.word,w.pool.a.2⟩,0,0,0,0,0,0⟩

def advance (w : Window) (i : Issue) : Window :=
  ⟨(FreeList.tick w.pool {req := request w i}).new, Checkpoint.tick w.maps (rename w i),
    if request w i = 1 then physical w.rf (wb (bank w) i) else w.rf⟩

def runWindow (w : Window) (xs : List Issue) := xs.foldl advance w

-- For each discarded attempt sample every architectural-valid pin.
-- The first bank has a busy valid head. Other banks and observation
-- metadata can vary independently at each clock.
structure HeadInputs where
  b : Bank
  c : Bank
  taps : Lane → Bypasses
  pc : Lane → Data
  word : Lane → Word

def monitor (h : HeadInputs) (rf : RF) (j : Lane) :=
  observed 0 (h.pc j) (h.word j) (blocked h.b h.c) (h.taps j) j rf

theorem quiet (h : HeadInputs) (rf : RF) (j : Lane) : monitor h rf j = none := by
  unfold monitor observed
  generalize destination _ _ _ = taps
  rcases taps with ⟨d,p,k⟩
  exact if_neg (fun enabled => noCommit _ _ _ enabled.1)

def discarded (drives : Nat → HeadInputs) (t : Nat) (w : Window) :
    List Issue → List (Option RVFI.Event)
  | [] => []
  | i :: xs =>
    let w' := advance w i
    let sample := monitor (drives t) w'.rf
    sample .first :: sample .second :: sample .third :: discarded drives (t+1) w' xs

theorem silent (drives : Nat → HeadInputs) (t : Nat) (w : Window) (xs : List Issue) :
    (discarded drives t w xs).filterMap id = [] := by
  induction xs generalizing w t with
  | nil => rfl
  | cons i xs ih => simp [discarded,quiet,ih]

def trace (w : Window) : List Issue → List Checkpoint.Input
  | [] => []
  | i :: xs => rename w i :: trace (advance w i) xs

theorem keeps (w : Window) (xs : List Issue) (tag : Checkpoint.Tag) :
    (runWindow w xs).maps = Checkpoint.path w.maps (trace w xs) ∧
    ∀ k ∈ trace w xs, ¬ Checkpoint.hits k.lane tag := by
  induction xs generalizing w with
  | nil => exact ⟨rfl,by simp [trace]⟩
  | cons i xs ih =>
    obtain ⟨path,safe⟩ := ih (advance w i)
    refine ⟨path,?_⟩
    simp only [trace,List.mem_cons]
    intro k h
    rcases h with rfl|rest
    · simp [rename,Checkpoint.hits]
    · exact safe k rest

theorem untouched (w : Window) (xs : List Issue) (init : FreeList.clean w.pool) :
    FreeList.clean (runWindow w xs).pool ∧
    ∀ r : Reg, (runWindow w xs).rf (r.zeroExtend 7) = w.rf (r.zeroExtend 7) := by
  induction xs generalizing w with
  | nil => exact ⟨init,fun _ => rfl⟩
  | cons i xs ih =>
    have clean : FreeList.clean (advance w i).pool :=
      FreeList.safe w.pool {req := request w i} init rfl rfl
    obtain ⟨done,held⟩ := ih _ clean
    refine ⟨done,fun r => (held r).trans ?_⟩
    dsimp only [advance]
    split
    · rename_i req
      have live : w.pool.a.1 = 1 := by
        unfold request at req
        split at req
        · exact (by assumption : w.pool.a.1 = 1 ∧ d i.word ≠ 0).1
        · contradiction
      have bound := (init.2.1 live).1
      have different : w.pool.a.2 ≠ r.zeroExtend 7 := by bv_decide
      rw [Operands.store_ok]
      exact if_neg (fun h => different ((address _ _).symm.trans h.2))
    · rfl


def enter (m : Machine) (s : Snapshots) (tag : Checkpoint.Tag) (old : FreeList.State) : Window :=
  let q := initial m
  let alloc := (FreeList.tick old {reset := 1}).new
  ⟨(FreeList.tick alloc {mark := 1, tag := tag}).new,
    Checkpoint.tick ⟨q.map,q.map,s⟩ (Checkpoint.mark tag),q.rf⟩

def resume (w : Window) (tag : Checkpoint.Tag) : BankState :=
  let port := (FreeList.tick w.pool {redirect := 1, tag := tag}).new.a
  ⟨(Checkpoint.tick w.maps (Checkpoint.flush tag)).m,port.2,w.rf⟩

theorem aligned (m : Machine) (s : Snapshots) (tag : Checkpoint.Tag) (old : FreeList.State)
    (bad : List Issue) (grant : (runWindow (enter m s tag old) bad).pool.a.1 = 1) :
    let w := enter m s tag old
    let q := initial m
    let changes := Checkpoint.mark tag :: (trace w bad ++ [Checkpoint.flush tag])
    Checkpoint.edges ⟨q.map,q.map,s⟩ changes ∧
    Aligned (resume (runWindow w bad) tag) m := by
  let w := enter m s tag old
  let q := initial m
  have start : FreeList.clean w.pool := FreeList.safe _
    {mark := 1, tag := tag} (FreeList.reset old) rfl rfl
  obtain ⟨pool,held⟩ := untouched w bad start
  obtain ⟨path,safe⟩ := keeps w bad tag
  obtain ⟨pins,back⟩ := Checkpoint.recover q.map q.map s tag (trace w bad) safe
  have restore : (resume (runWindow w bad) tag).map = q.map := by
    change (Checkpoint.tick (runWindow w bad).maps (Checkpoint.flush tag)).m = q.map
    rw [path]
    unfold Checkpoint.path at back
    rw [List.foldl_cons,List.foldl_append] at back
    exact back
  have spare : (resume (runWindow w bad) tag).spare = (runWindow w bad).pool.a.2 :=
    congrArg Prod.snd (FreeList.held _ tag grant)
  obtain ⟨bound,valid⟩ := pool.2.1 grant
  have idMap := (reset_ok m q.map).2
  refine ⟨pins, ?_, ?_, ?_, by rw [spare]; exact valid⟩
  · intro r
    rw [restore]
    exact ⟨(idMap.rep r).1,(held r).trans (idMap.rep r).2⟩
  · rw [restore]
    exact idMap.distinct
  · intro r
    rw [restore,spare]
    change r.zeroExtend 7 ≠ (runWindow w bad).pool.a.2
    bv_decide

-- No bound on the number of wrong-path attempts and no legality
-- hypothesis on any of those words. Only the surviving prefix is
-- fetched from the image. A fresh valid port is needed for resumption.
theorem refines (prog : Image) (m : Machine) (zero : m.reg 0 = 0) (s : Snapshots)
    (tag : Checkpoint.Tag) (old : FreeList.State) (bad good : List Issue)
    (grant : (runWindow (enter m s tag old) bad).pool.a.1 = 1)
    (words : programAt prog m.pc good) :
    let q := resume (runWindow (enter m s tag old) bad) tag
    let out := runFile q good
    mapEdges q good ∧
    (∀ drives, ((discarded drives 0 (enter m s tag old) bad ++
      emissions q m.pc 0 good).filterMap id).map RVFI.Event.order = List.range' 0 good.length) ∧
    ∃ z final, run prog good.length (setupState m) = .ok () z ∧ StateOK final z ∧
      ∀ r, out.rf (out.map r) = final.reg r := by
  have ok := (aligned m s tag old bad grant).2
  obtain ⟨edges,len,last,hist,endOk⟩ := reach prog _ _ ok 0 good words
  obtain ⟨orders,z,ran,state⟩ := hist.refines (setupState_ok m zero)
  rw [len] at orders ran
  refine ⟨edges,?_,z,last,ran,state,fun r => (endOk.rep r).2⟩
  intro drives
  rw [List.filterMap_append,silent,List.nil_append]
  exact orders

end SailBridge.Retirement.Speculation
