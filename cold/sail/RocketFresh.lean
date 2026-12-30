import Lean
import RocketFreshViews

/-! Last-writer semantics of the synchronous Rocket data and tag RAMs.
Descending packed indices are reversed in the imported SV declarations. -/
noncomputable section
namespace SailBridge.RocketFresh
open RocketFreshViews
set_option maxHeartbeats 16000000
set_option maxRecDepth 40000
section
open Lean Meta Elab Tactic
-- Keep a name for each masked update so BV normalization cannot expand
-- both unchanged slices recursively. Generalization records each equation.
elab "rocket_share_updates" : tactic => do
  let mut g ← getMainGoal
  for i in [:32] do
    let target ← g.getType
    let some e := target.find? fun x => x.isAppOfArity ``cond 4 && !(x.appFn!.appArg!.isAppOf ``cond) && !(x.appArg!.isAppOf ``cond)
      | throwError "No more updates {i}"
    g ← g.withContext do
      withLocalDeclD `word (mkApp (mkConst ``BitVec) (mkNatLit 256)) fun w => do
        let t := target.replace fun x => if x == e then some w else none
        let goal ← mkFreshExprSyntheticOpaqueMVar (← mkForallFVars #[w] (← mkArrow (← mkEq w e) t))
        g.assign (mkApp2 goal e (← mkEqRefl e))
        return (← goal.mvarId!.introNP 2).2
  replaceMainGoal [g]

end
private theorem selectApply {α β : Type} (b : Bool) (f g : α → β) (x : α) :
    (bif b then f else g) x = (bif b then f x else g x) := by cases b <;> rfl

def atByte (w : BitVec 256) (l : BitVec 5) : BitVec 8 := (w >>> (l ++ 0#3)).extractLsb' 0 8
theorem localCell (r : BitVec 8) (en mode : BitVec 1) (d : BitVec 256) (mask : BitVec 32)
    (a : BitVec 8) (old oldmode : BitVec 1) (m : BitVec 8 → BitVec 256) (k : BitVec 8) (l : BitVec 5) :
    let ram := data r en mode d mask a old oldmode m
    atByte (ram.2.2.2.2 (255#8-k)) l =
      if k = r ∧ en = 1 ∧ mode = 1 ∧ (mask >>> l).getLsbD 0 = true then atByte d l
      else atByte (m (255#8-k)) l := by
  by_cases same : k = r
  · subst k
    simp (config := {maxSteps := 500000}) only [data, selectApply, beq_self_eq_true, Bool.cond_true, atByte]
    rocket_share_updates
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
  · have diff : (255#8-k == 255#8-r) = false := by bv_decide
    simp only [data, selectApply, diff, Bool.cond_false, same]
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

abbrev Row := BitVec 8
abbrev Way := BitVec 2
abbrev Half := BitVec 1
abbrev Lane := BitVec 3
abbrev Beat := BitVec 128
abbrev Bus := BitVec 256
abbrev Byte := BitVec 8
abbrev Word := BitVec 64

structure Request where
  valid : Half
  addr : BitVec 12
  wr : Half
  payload : Beat
  words : BitVec 2
  mask : Byte
  ways : BitVec 4

structure Port where
  addr : Row
  enable : Half
  wr : Half
  payload : Bus
  mask : BitVec 32

def port (u : Request) (h : Half) : Port :=
  let (a,b,c,d,e,f,g,i,j,k) := pins u.valid u.addr u.wr u.payload u.words u.mask u.ways
  if h = 0 then ⟨a,b,c,d,e⟩ else ⟨f,g,i,j,k⟩

structure Bank where
  addr : Row
  valid : Half
  wr : Half
  mem : Row → Bus

def tick (s : Bank) (p : Port) : Bus × Bank :=
  let v := data p.addr p.enable p.wr p.payload p.mask s.addr s.valid s.wr s.mem
  (v.1,⟨v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2⟩)

abbrev Cache := Half → Bank
def step (s : Cache) (u : Request) : Cache := fun h => (tick (s h) (port u h)).2

structure Cell where
  row : Row
  way : Way
  half : Half
  lane : Lane

def pick (s : Cache) (k : Cell) :=
  atByte ((s k.half).mem (255 - k.row)) (k.way ++ k.lane)

def enables {n w} (v : BitVec n) (i : BitVec w) := (v >>> i).getLsbD 0

def writes (u : Request) (k : Cell) :=
  u.valid == 1 && u.wr == 1 && u.addr.extractLsb' 4 8 == k.row &&
  enables u.words k.half && enables u.ways k.way && enables u.mask k.lane

def sent (u : Request) (k : Cell) : Byte :=
  (u.payload >>> (k.half ++ k.lane ++ 0#3)).extractLsb' 0 8

theorem connected (u : Request) (k : Cell) :
    let p := port u k.half
    let i := k.way ++ k.lane
    (writes u k = true ↔ k.row = p.addr ∧ p.enable = 1 ∧ p.wr = 1 ∧ enables p.mask i = true) ∧
    atByte p.payload i = sent u k := by
  dsimp only [writes,port,pins,sent,atByte,enables,Half,Way,Row,Byte,Lane,Beat,Bus]
  bv_decide

private theorem if_congr {a b : Prop} [Decidable a] [Decidable b] {x y z t : Byte}
    (e : a ↔ b) (h : x = y) (s : z = t) : (if a then x else z) = (if b then y else t) := by
  by_cases p : a <;> simp [← e, p,h,s]

theorem updated (u : Request) (s : Cache) (k : Cell) :
    pick (step s u) k = if writes u k then sent u k else pick s k := by
  let p := port u k.half
  let b := s k.half
  have h := localCell p.addr p.enable p.wr p.payload p.mask b.addr b.valid b.wr b.mem k.row (k.way ++ k.lane)
  have iff : writes u k = true ↔ k.row = p.addr ∧ p.enable = 1 ∧ p.wr = 1 ∧
       (p.mask >>> (k.way ++ k.lane)).getLsbD 0 = true := (connected u k).1
  exact h.trans (if_congr iff.symm (connected u k).2 rfl)

def latest (k : Cell) (xs : List Request) (start : Byte) : Byte :=
  xs.foldl (fun old u => if writes u k then sent u k else old) start

theorem history (s : Cache) (xs : List Request) (k : Cell) :
    pick (xs.foldl step s) k = latest k xs (pick s k) := by
  induction xs generalizing s with
  | nil => rfl
  | cons u xs ih =>
    rw [List.foldl_cons,ih,updated]
    rfl

theorem overwritten (k : Cell) (s : Cache) (xs ys : List Request) (u : Request)
    (st : writes u k = true) (keep : ∀ a ∈ ys, writes a k = false) :
    pick ((xs ++ u :: ys).foldl step s) k = sent u k := by
  rw [List.foldl_append,List.foldl_cons,history,updated,if_pos st]
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    unfold latest
    simp only [List.foldl_cons,keep a (.head _),Bool.false_eq_true,if_false]
    exact ih fun x h => keep x (.tail _ h)

theorem wrongHigh :
    let original := pins 1 0 1 (1#64 ++ 0#64) 2 255 1
    let changed := wrongBank 1 0 1 (1#64 ++ 0#64) 2 255 1
    original.2.2.2.2.2.2.2.2.1 ≠ changed.2.2.2.2.2.2.2.2.1 := by decide

end SailBridge.RocketFresh
