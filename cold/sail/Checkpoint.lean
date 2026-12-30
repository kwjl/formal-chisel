import CheckpointHW

noncomputable section
namespace SailBridge.Retirement.Checkpoint
open RetireHW Operands
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

structure State where
  m : Map
  c : Map
  s : Snapshots

structure Input where
  lane : Lane
  miss : Bit
  branch : Tag
  rb : Bit
  commit : Bit
  rd : Reg
  p : Cell

def off : Lane := ⟨0,0,0,0,0⟩
def mark (tag : Tag) : Input := ⟨{off with valid := 1, tag := tag},0,0,0,0,0,0⟩
def flush (tag : Tag) : Input := ⟨off,1,tag,0,0,0,0⟩
def undo : Input := ⟨off,0,0,1,0,0,0⟩

def tick (q : State) (i : Input) : State :=
  ⟨if i.miss = 1 then q.s i.branch else if i.rb = 1 then q.c else remap q.m i.lane,
   if i.commit = 1 then install q.c i.rd i.p else q.c,
   save q.m q.s i.lane off off⟩

def pins (q : State) (i : Input) (q' : State) :=
  spec q.m q.c q.s 0 i.miss (if i.miss = 1 then i.branch else 0) i.rb
    i.lane.en i.lane.rd i.lane.p = image q'.m ∧
  applyMap q.c 0 i.commit i.rd i.p = image q'.c ∧
  ∀ t, capture q.m q.s i.lane off off t = image (q'.s t)

def path (q : State) (xs : List Input) := xs.foldl tick q
def edges (q : State) : List Input → Prop
  | [] => True
  | i :: xs => pins q i (tick q i) ∧ edges (tick q i) xs

theorem renamed (m : Map) (x : Lane) :
    remap m x = if x.en = 1 then install m x.rd x.p else m := by
  funext r
  by_cases h : x.en = 1 <;> simp only [h,remap,install,if_pos,if_false,true_and,false_and]

theorem emitted (q : State) (i : Input) : pins q i (tick q i) := by
  refine ⟨?_,?_,fun t => capture_ok _ _ _ _ _ _⟩
  · dsimp only [tick]
    by_cases miss : i.miss = 1
    · rw [if_pos miss,if_pos miss,miss]
      exact mispredict _ _ _ _ _ _ _ _
    rw [if_neg miss,if_neg miss]
    have zero : i.miss = 0 := (BitVec.eq_zero_or_eq_one i.miss).resolve_right miss
    rw [zero]
    by_cases rb : i.rb = 1
    · rw [if_pos rb,rb]; exact rollback _ _ _ _ _ _
    have low : i.rb = 0 := (BitVec.eq_zero_or_eq_one i.rb).resolve_right rb
    rw [if_neg rb,low,renamed]
    exact speculative _ _ _ _ _ _
  · dsimp only [tick]
    split
    · rename_i h
      rw [h]
      exact edge_ok _ _ _
    · rename_i h
      have zero : i.commit = 0 := (BitVec.eq_zero_or_eq_one i.commit).resolve_right h
      rw [zero]
      exact idle_ok _ _ _

theorem traced (q : State) (xs : List Input) : edges q xs := by
  induction xs generalizing q with
  | nil => trivial
  | cons i xs ih => exact ⟨emitted q i,ih _⟩

theorem kept (q : State) (tag : Tag) (xs : List Input) (safe : ∀ i ∈ xs, ¬ hits i.lane tag) :
    (path q xs).s tag = q.s tag := by
  induction xs generalizing q with
  | nil => rfl
  | cons i xs ih =>
    change (path (tick q i) xs).s tag = _
    rw [ih _ (fun k hk => safe k (.tail _ hk))]
    have keep := safe i (.head _)
    funext r
    simp only [tick,save,if_neg keep]
    simp [off,hits]

theorem recover (m c : Map) (s : Snapshots) (tag : Tag) (xs : List Input)
    (safe : ∀ i ∈ xs, ¬ hits i.lane tag) :
    let seq := mark tag :: (xs ++ [flush tag])
    edges ⟨m,c,s⟩ seq ∧ (path ⟨m,c,s⟩ seq).m = m := by
  refine ⟨traced _ _,?_⟩
  let q := tick ⟨m,c,s⟩ (mark tag)
  have start : q.s tag = m := by
    funext r
    simp [q,tick,mark,save,hits,remap,off]
  change (path q (xs ++ [flush tag])).m = _
  unfold path
  rw [List.foldl_append]
  change (path q xs).s tag = m
  exact (kept q tag xs safe).trans start

theorem restore (q : State) (xs : List Input) :
    edges q (xs ++ [undo]) ∧ (path q (xs ++ [undo])).m = (path q xs).c := by
  refine ⟨traced _ _,?_⟩
  unfold path
  rw [List.foldl_append]
  rfl

end SailBridge.Retirement.Checkpoint
