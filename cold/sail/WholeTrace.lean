import Whole

/-! Integer refinement of the connected clock stream. The remaining cut
conditions are on code and tag lifetimes. There is no scheduler-action
path, supplied retirement mask, architectural data or readiness oracle. -/
noncomputable section
namespace SailBridge.Whole
open RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def word (u : Stream) (t : Nat) (j : Lane) := (dispatch u t j).word
def dst (u : Stream) (t : Nat) (j : Lane) := (metadata u t j).phys

structure Cursor where
  tags : Tags
  pc : Data
  n : Nat

def remap (c : Cursor) (rd : Operands.Reg) (p : Cell) :=
  if rd = 0 then c.tags else Operands.install c.tags rd p

def transfer (c : Cursor) (rd : Operands.Reg) (p : Cell) : Cursor :=
  ⟨remap c rd p,c.pc + 4,c.n+1⟩

def pins (c : Cursor) (rd : Operands.Reg) (p : Cell) :=
  Operands.applyMap c.tags 0 (if rd = 0 then 0 else 1) rd p

theorem connected (c : Cursor) (rd : Operands.Reg) (p : Cell) :
    pins c rd p = Operands.image (transfer c rd p).tags := by
  dsimp only [pins,transfer,remap]
  split
  · exact Operands.idle_ok _ _ _
  · exact Operands.edge_ok _ _ _

-- These are pin and noninterference checks, independent of the result.
structure Match (u : Stream) (c : Cursor) (t : Nat) (j : Lane) (s : Nat) (l : Lane) : Prop where
  after : born u t j < s
  op : ((u.cycle s).exec l).word = word u t j
  dest : (grant u s l).dst = dst u t j
  left : (grant u s l).src = c.tags (a (word u t j))
  right : (grant u s l).rhs = c.tags (b (word u t j))
  first : unchanged u (grant u s l).src s t
  second : unchanged u (grant u s l).rhs s t
  unique : Retirement.survives (dst u t j) (suffix u s l)
  later : unchanged u (dst u t j) (s+1) t

structure Guard (prog : Image) (u : Stream) (c : Cursor) (t : Nat) (j : Lane) : Prop where
  pc : (dispatch u t j).pc = c.pc
  fetch : Sequence.lookup prog c.pc = some (word u t j)
  legal : Mixed.legal (word u t j)
  reg : (metadata u t j).dst = (d (word u t j)).zeroExtend 6
  int : (metadata u t j).kind = 0
  plain : (input u (born u t j)).fence j = 0
  plainI : (metadata u t j).fencei = 0
  bound : dst u t j < 100
  other : ∀ s, born u t j ≤ s → s < t → ¬foreign u j t s
  lifetime : ∀ s l, born u t j ≤ s+1 → s+1 < t → active u t j s l → Match u c t j s l

theorem completion {prog u c t j} (yes : fire u t j) (ok : Guard prog u c t j) :
    ∃ s l, born u t j < s ∧ s+1 < t ∧ active u t j s l ∧ Match u c t j s l ∧
      (grant u s l).valid = 1 ∧ (grant u s l).rob = code u t j ∧
      Issue.requests ((banks u s).banks (position l)).slots ≠ 0 := by
  rcases (classify yes).2.2.2 ok.plain ok.plainI with ⟨s,lo,hi,ext⟩ | ⟨s,l,lo,hi,hit⟩
  · exact False.elim (ok.other s lo hi ext)
  · have h := ok.lifetime s l lo hi hit
    exact ⟨s,l,h.after,hi,hit,h,won hit⟩

-- Only the two producer tags have to survive to the observed edge.
-- No data hypothesis is needed for speculative mappings in other rows.
theorem reads (e : Exec) (g : Issue.Issued) (f : RF) (m : Machine) (l : Lane)
    (agree : a e.word = b e.word → g.src = g.rhs)
    (left : f g.src = m.reg (a e.word)) (right : f g.rhs = m.reg (b e.word)) :
    Operands.fetch (sources g e f) l e.word = (m.reg (a e.word),m.reg (b e.word)) := by
  let map := fun r => if r = a e.word then g.src else g.rhs
  have aeq : map (a e.word) = g.src := if_pos rfl
  have beq : map (b e.word) = g.rhs := by
    unfold map
    split
    · exact agree (Eq.symm (by assumption))
    · rfl
  have different : Operands.index l true ≠ Operands.index l false := by cases l <;> decide
  unfold Operands.fetch sources
  rw [Operands.lookup]
  change (let (p,q) := (Operands.entry (BoomReach.pack map) (a e.word),
    Operands.entry (BoomReach.pack map) (b e.word)); _) = _
  rw [BoomReach.unpack,aeq,beq]
  dsimp only [BoomOperandViews.requestHW]
  rw [Operands.read_ok _ _ l false (by simp only [if_true]; rfl),
      Operands.read_ok _ _ l true (by simp only [if_neg different,if_true]; rfl)]
  simp only [if_true,if_neg different]
  rw [← left,← right]
  rfl

structure Related (u : Stream) (t : Nat) (c : Cursor) (m : Machine) : Prop where
  pc : c.pc = m.pc
  regs : Operands.represents m c.tags (file u t)

theorem operands {u c t j s l m} (ok : Related u t c m) (h : Match u c t j s l)
    (early : s+1 < t) :
    let g := grant u s l
    let e := (u.cycle s).exec l
    Operands.fetch (sources g e (file u s)) l e.word =
      (m.reg (a (word u t j)),m.reg (b (word u t j))) := by
  have left := stable (by omega : s ≤ t) h.first
  have right := stable (by omega : s ≤ t) h.second
  rw [h.left] at left
  rw [h.right] at right
  rw [(ok.regs _).2] at left right
  have agree (eq : a ((u.cycle s).exec l).word = b ((u.cycle s).exec l).word) :
      (grant u s l).src = (grant u s l).rhs := by
    rw [h.op] at eq
    rw [h.left,h.right,eq]
  dsimp only
  rw [reads _ _ _ m l agree (by rw [h.op,h.left,left]) (by rw [h.op,h.right,right]),h.op]

theorem value {u c t j s l m} (ok : Related u t c m) (h : Match u c t j s l)
    (early : s+1 < t) (yes : (grant u s l).valid = 1) :
    let al := Mixed.alu (.boomUnit ((u.cycle s).exec l).env) (word u t j) m
    WindowRTL.writePort (output u s) l = (1,dst u t j,al) ∧
    file u t (dst u t j) = al := by
  let g := grant u s l
  let e := (u.cycle s).exec l
  have evaluated : fromFile l e.env e.word (sources g e (file u s)) g.dst =
      response l e.env (word u t j) m (dst u t j) := by
    have read := operands ok h early
    change Operands.fetch (sources g e (file u s)) l e.word = _ at read
    unfold fromFile
    rw [read,show e.word = word u t j from h.op,show g.dst = dst u t j from h.dest]
    rfl
  rw [Retirement.response_ok] at evaluated
  have issued : (unit u s (file u s) l).alu =
      (⟨1,0,dst u t j,Mixed.alu (.boomUnit e.env) (word u t j) m⟩ : RetireHW.ALU) := by
    change alu l g e (file u s) = _
    unfold alu
    rw [evaluated,show g.valid = 1 from yes]
    simp
  have selected : select l (output u s).x.alu (output u s).y.alu (output u s).z.alu =
      (unit u s (file u s) l).alu := by cases l <;> rfl
  have p := RetireHW.writes (output u s).x.alu (output u s).y.alu (output u s).z.alu l
  dsimp only at p
  rw [selected,issued] at p
  have port : WindowRTL.writePort (output u s) l =
      (1,dst u t j,Mixed.alu (.boomUnit e.env) (word u t j) m) :=
    Prod.ext (p.1.mpr ⟨rfl,rfl⟩) (Prod.ext p.2.1 p.2.2)
  exact ⟨port,(stable (Nat.le_of_lt early) h.later).trans (captured port h.unique)⟩

end SailBridge.Whole

namespace SailBridge.Whole
open RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def sample (u : Stream) (t : Nat) (c : Cursor) (j : Lane) :=
  observed c.n (dispatch u t j).pc (word u t j) (rob u t) (bypass u t) j (file u t)

def destination (u : Stream) (t : Nat) (j : Lane) :=
  RetireHW.destination (rob u t).head (bypass u t) j

def move (u : Stream) (t : Nat) (c : Cursor) (j : Lane) :=
  let (rd,p,_) := destination u t j
  transfer c (rd.extractLsb' 0 5) p

theorem info {prog u c t j} (yes : fire u t j) (g : Guard prog u c t j) :
    destination u t j = ((d (word u t j)).zeroExtend 6,dst u t j,0) := by
  have info := (classify yes).2.2.1
  rw [g.reg,g.int] at info
  exact info

theorem low (r : Operands.Reg) : (r.zeroExtend 6).extractLsb' 0 5 = r := by bv_decide

theorem eventAt {prog u c t j} (yes : fire u t j) (g : Guard prog u c t j) :
    sample u t c j = some (event c.n c.pc (word u t j)
      (d (word u t j)) (file u t (dst u t j))) := by
  unfold sample Retirement.observed
  have h := info yes g
  unfold destination at h
  unfold fire at yes
  rw [h]
  simp only [yes,low,g.pc,and_self,if_true]

theorem attempt {prog u c t j m} (ok : Related u t c m) (yes : fire u t j)
    (g : Guard prog u c t j) :
    Attempt m c.n (word u t j) (sample u t c j) := by
  obtain ⟨s,l,_,early,_,matched,enabled,_⟩ := completion yes g
  obtain ⟨hit,data⟩ := value ok matched early enabled
  have info := info yes g
  unfold destination at info
  rw [fields] at info
  simp only [Prod.mk.injEq] at info
  let x := (output u s).x.alu
  let y := (output u s).y.alu
  let z := (output u s).z.alu
  have same : update (file u t) (RetireHW.write x y z l) = file u t := by
    change update _ (WindowRTL.writePort (output u s) l) = _
    rw [hit,← data]
    funext k
    unfold update
    split
    · exact congrArg (file u t) (by assumption : (1#1) = 1 ∧ dst u t j = k).2
    · rfl
  have stage := RetireHW.writes x y z l
  dsimp only at stage
  change RetireHW.write x y z l = _ at hit
  rw [hit] at stage
  obtain ⟨valid,kind⟩ := stage.1.mp rfl
  have good : Attempt m c.n (word u t j)
      (observed c.n m.pc (word u t j) (rob u t) (bypass u t) j
        (update (file u t) (RetireHW.write x y z l))) :=
    .boom ((u.cycle s).exec l).env _ _ j l x y z (file u t) [] valid kind
      stage.2.2.symm (info.2.1.trans stage.2.1) info.1 info.2.2 (by intro _ h; cases h)
  rw [same] at good
  unfold sample
  rw [g.pc,ok.pc]
  exact good

theorem shifted {prog u c t j m} (ok : Related u t c m) (yes : fire u t j)
    (g : Guard prog u c t j) :
    Related u t (move u t c j) (commitWord m (event c.n c.pc (word u t j)
      (d (word u t j)) (file u t (dst u t j)))) := by
  unfold move
  rw [info yes g]
  simp only [low]
  refine ⟨congrArg (· + 4) ok.pc,?_⟩
  let r := d (word u t j)
  intro k
  by_cases eq : r = k
  · subst k
    by_cases z : r = 0
    · simpa only [transfer,remap,commitWord,Registers.write,event,r,
        show d (word u t j) = 0 from z,ne_eq,not_true_eq_false,false_and,if_true,if_false]
        using ok.regs r
    · simp only [transfer,remap,commitWord,Registers.write,event,r,
        show d (word u t j) ≠ 0 from z,ne_eq,not_false_eq_true,true_and,if_true,if_false,
        Operands.install]
      exact ⟨g.bound,trivial⟩
  · have h : d (word u t j) ≠ k := eq
    simp only [transfer,remap,commitWord,Registers.write,event,h,and_false,if_false]
    split
    · exact ok.regs k
    · simp only [Operands.install,h,if_false]
      exact ok.regs k

end SailBridge.Whole
