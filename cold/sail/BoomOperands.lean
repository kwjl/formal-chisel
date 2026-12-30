import BoomOperandViews
import RetireLanes

noncomputable section
namespace SailBridge.Retirement
open IntegerHW Sequence RetireHW BoomOperandViews

namespace Operands
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

abbrev Row := BitVec 6
abbrev Reg := BitVec 5
abbrev Mask := BitVec 6
abbrev Table := BitVec 224

def entry (t : Table) (r : Reg) : Cell :=
  (t >>> ((r.zeroExtend 8) * 7)).extractLsb' 0 7

def names (t : Table) (w : Word) :=
  let e := fun i => t.extractLsb' (i*7) 7
  renameHW ((a w).zeroExtend 6) ((b w).zeroExtend 6)
    (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7)
    (e 8) (e 9) (e 10) (e 11) (e 12) (e 13) (e 14) (e 15)
    (e 16) (e 17) (e 18) (e 19) (e 20) (e 21) (e 22) (e 23)
    (e 24) (e 25) (e 26) (e 27) (e 28) (e 29) (e 30) (e 31)

theorem lookup (t : Table) (w : Word) :
    names t w = (entry t (a w), entry t (b w)) := by
  let e := fun i => t.extractLsb' (i*7) 7
  let joined : Table :=
      e 31 ++ e 30 ++ e 29 ++ e 28 ++ e 27 ++ e 26 ++ e 25 ++ e 24 ++
      e 23 ++ e 22 ++ e 21 ++ e 20 ++ e 19 ++ e 18 ++ e 17 ++ e 16 ++
      e 15 ++ e 14 ++ e 13 ++ e 12 ++ e 11 ++ e 10 ++ e 9 ++ e 8 ++
      e 7 ++ e 6 ++ e 5 ++ e 4 ++ e 3 ++ e 2 ++ e 1 ++ e 0
  have reassemble : joined = t := by
    simp [joined,e]
    bv_decide
  have small (r : Reg) : (r.zeroExtend 6).extractLsb' 0 5 = r := by bv_decide
  dsimp only [names,renameHW,entry]
  unfold joined e at reassemble
  rw [reassemble,small,small]

-- Each bank compacts ten requests to six RAM ports and registers the
-- one-hot return masks on the same edge as the corresponding addresses.
structure Routes where
  mask : Lane → Bool → Mask
  r0 : Row
  r1 : Row
  r2 : Row
  r3 : Row
  r4 : Row
  r5 : Row

def schedule (q : Nat → Bit × Row) : Routes :=
  let (s0,s1,s2,s3,s4,s5,r0,r1,r2,r3,r4,r5) :=
    scheduleHW (q 0).1 (q 0).2 (q 1).1 (q 1).2 (q 2).1 (q 2).2
      (q 3).1 (q 3).2 (q 4).1 (q 4).2 (q 5).1 (q 5).2
      (q 6).1 (q 6).2 (q 7).1 (q 7).2 (q 8).1 (q 8).2 (q 9).1 (q 9).2
  ⟨fun lane rhs => if rhs then select lane s1 s3 s5 else select lane s0 s2 s4,
    r0,r1,r2,r3,r4,r5⟩

def routed (r : Routes) (mask : Mask) (addr : Row) :=
  (mask = 1 ∧ r.r0 = addr) ∨ (mask = 2 ∧ r.r1 = addr) ∨
  (mask = 4 ∧ r.r2 = addr) ∨ (mask = 8 ∧ r.r3 = addr) ∨
  (mask = 16 ∧ r.r4 = addr) ∨ (mask = 32 ∧ r.r5 = addr)

def index (j : Lane) (rhs : Bool) : Nat :=
  if rhs then select j 1 3 5 else select j 0 2 4

theorem scheduled (q : Nat → Bit × Row) (j : Lane) (rhs : Bool)
    (v : (q (index j rhs)).1 = 1) :
    routed (schedule q) ((schedule q).mask j rhs) (q (index j rhs)).2 := by
  have allPorts :
      let r := schedule q
      ((q 0).1 = 1 → routed r (r.mask .first false) (q 0).2) ∧
      ((q 1).1 = 1 → routed r (r.mask .first true) (q 1).2) ∧
      ((q 2).1 = 1 → routed r (r.mask .second false) (q 2).2) ∧
      ((q 3).1 = 1 → routed r (r.mask .second true) (q 3).2) ∧
      ((q 4).1 = 1 → routed r (r.mask .third false) (q 4).2) ∧
      ((q 5).1 = 1 → routed r (r.mask .third true) (q 5).2) := by
    dsimp only [routed,schedule,scheduleHW,select,Bool.false_eq_true,if_false,if_true]
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := allPorts
  cases j <;> cases rhs
  · exact h0 v
  · exact h1 v
  · exact h2 v
  · exact h3 v
  · exact h4 v
  · exact h5 v

-- The two 50x64 memories are cut at the RAM interface. The physical
-- file is total, but clients must only allocate tags below 100.
def bankRead (rf : RF) (bank : Bit) (q : Nat → Bit × Row) (j : Lane) (rhs : Bool) :=
  let r := schedule q
  let rd := fun x => if (rowHW x).2 = 1 then rf ((rowHW x).1 ++ bank) else 0
  muxHW (r.mask j rhs) (rd r.r0) (rd r.r1) (rd r.r2) (rd r.r3) (rd r.r4) (rd r.r5)

theorem bank_read (rf : RF) (bank : Bit) (q : Nat → Bit × Row) (j : Lane) (rhs : Bool)
    (v : (q (index j rhs)).1 = 1) :
    bankRead rf bank q j rhs = rf ((q (index j rhs)).2 ++ bank) := by
  have h := scheduled q j rhs v
  dsimp only [bankRead,rowHW]
  rcases h with ⟨s,a⟩|⟨s,a⟩|⟨s,a⟩|⟨s,a⟩|⟨s,a⟩|⟨s,a⟩ <;>
    rw [s,a] <;> simp [muxHW]

def addr (r : Row) (bank : Bit) : Cell := r ++ bank

abbrev Request := Bit × Cell

def even (x : Request) : Bit × Row :=
  let (en,addr,_,_,_) := chooseBankHW x.1 x.2
  (en,addr)
def odd (x : Request) : Bit × Row :=
  let (_,_,en,addr,_) := chooseBankHW x.1 x.2
  (en,addr)
def selector (x : Request) := (chooseBankHW x.1 x.2).2.2.2.2

def read (rf : RF) (q : Nat → Request) (j : Lane) (rhs : Bool) :=
  mergeBankHW (selector (q (index j rhs))) (bankRead rf 0 (even ∘ q) j rhs)
    (bankRead rf 1 (odd ∘ q) j rhs)

theorem read_ok (rf : RF) (q : Nat → Request) (j : Lane) (rhs : Bool)
    (v : (q (index j rhs)).1 = 1) :
    read rf q j rhs = rf (q (index j rhs)).2 := by
  have route (x : Request) (en : x.1 = 1) :
      ((even x).1 = 1 ∧ selector x = 1 ∧ addr (even x).2 0 = x.2) ∨
      ((odd x).1 = 1 ∧ selector x = 2 ∧ addr (odd x).2 1 = x.2) := by
    dsimp only [even,odd,selector,addr,chooseBankHW]
    bv_decide
  unfold read
  rcases route _ v with ⟨e,s,a⟩|⟨e,s,a⟩
  · rw [s,bank_read rf 0 (even ∘ q) j rhs e]
    simp [mergeBankHW]
    exact congrArg rf a
  · rw [s,bank_read rf 1 (odd ∘ q) j rhs e]
    simp [mergeBankHW]
    exact congrArg rf a

-- All five write channels traverse this same netlist, in reverse
-- order at the RAM interface. Each write is directed to one bank.
def physical (rf : RF) (p : Port) : RF :=
  let (l,a,x,h,b,y) := storeHW p.1 p.2.1 p.2.2
  update (update rf (l,a ++ 0#1,x)) (h,b ++ 1#1,y)

theorem store_ok (rf : RF) (p : Port) : physical rf p = update rf p := by
  funext k
  dsimp only [physical,update,storeHW]
  bv_decide

structure Bus where
  load : Port
  x : RetireHW.ALU
  y : RetireHW.ALU
  z : RetireHW.ALU

def hits (k : Cell) (p : Port) := p.1 = 1 ∧ p.2.1 = k

def port (b : Bus) (j : Lane) := RetireHW.write b.x b.y b.z j

def exclusive (b : Bus) (k : Cell) :=
  let l := hits k b.load
  let x := hits k (port b .first)
  let y := hits k (port b .second)
  let z := hits k (port b .third)
  ¬(l ∧ (x ∨ y ∨ z)) ∧ ¬(x ∧ (y ∨ z)) ∧ ¬(y ∧ z)

def forward (rf : RF) (b : Bus) : RF :=
  [b.load,port b .first,port b .second,port b .third].foldl update rf

def operands (b : Bus) (p q : Cell) (x y : Data) :=
  operandHW p q 0 0 x y b.load.1 b.load.2.1 b.load.2.2
    b.x.valid b.x.kind b.x.dest b.x.data b.y.valid b.y.kind b.y.dest b.y.data
    b.z.valid b.z.kind b.z.dest b.z.data

theorem forwarded (b : Bus) (rf : RF) (p q : Cell)
    (left : exclusive b p) (right : exclusive b q) :
    operands b p q (rf p) (rf q) = (forward rf b p, forward rf b q) := by
  simp only [operands,operandHW,forward,List.foldl_cons,List.foldl_nil,update,
    exclusive,hits,port,RetireHW.write,RetireViews.boomWrite,select,Prod.mk.injEq] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

structure Sources where
  tags : Table
  ram : RF
  bus : Bus
  others : Nat → Request

def represents (m : Machine) (map : Reg → Cell) (rf : RF) :=
  ∀ r, map r < 100 ∧ rf (map r) = m.reg r

-- The source map is the scheduling snapshot for this instruction, not
-- a prediction that every speculative mapping already holds its value.
def ready (s : Sources) (m : Machine) (w : Word) :=
  represents m (entry s.tags) (forward s.ram s.bus) ∧
  exclusive s.bus (entry s.tags (a w)) ∧ exclusive s.bus (entry s.tags (b w))

def fetch (s : Sources) (j : Lane) (w : Word) :=
  let (p,q) := names s.tags w
  let (v0,a0,v1,a1,r0,r1,_,_) := requestHW 1 p q 0 0 0 0
  let req := fun i =>
    if i = index j false then (v0,a0)
    else if i = index j true then (v1,a1)
    else s.others i
  operands s.bus r0 r1 (read s.ram req j false) (read s.ram req j true)

theorem fetched (s : Sources) (m : Machine) (w : Word) (j : Lane)
    (ok : ready s m w) : fetch s j w = (m.reg (a w), m.reg (b w)) := by
  obtain ⟨agreement,left,right⟩ := ok
  have different : index j true ≠ index j false := by cases j <;> decide
  unfold fetch
  rw [lookup]
  dsimp only [requestHW]
  rw [read_ok _ _ j false (by simp only [if_true]; rfl),
      read_ok _ _ j true (by simp only [if_neg different,if_true]; rfl)]
  simp only [if_true,if_neg different]
  rw [forwarded s.bus s.ram _ _ left right,(agreement _).2,(agreement _).2]

-- Feeding x0 through a physical port yields zero on the same invariant.
theorem zero (s : Sources) (m : Machine) (w : Word) (j : Lane)
    (ok : ready s m w) (z : m.reg 0 = 0) (source : a w = 0) :
    (fetch s j w).1 = 0 := by rw [fetched s m w j ok,source]; exact z

-- A fresh destination changes only rd. This includes a change of
-- physical tag for an architectural register used as a source.
theorem preserved (m : Machine) (map : Reg → Cell) (rf : RF)
    (rep : represents m map rf) (rd : Reg) (p : Cell) (v : Data)
    (nz : rd ≠ 0) (valid : p < 100) (fresh : ∀ i, i ≠ rd → map i ≠ p) :
    represents (Registers.write m rd v) (fun i => if rd = i then p else map i)
      (physical rf (1,p,v)) := by
  rw [store_ok]
  intro i
  by_cases hit : rd = i
  · subst i
    simp [update,Registers.write]
    exact ⟨valid,fun zero => False.elim (nz zero)⟩
  have diff := (fresh i (Ne.symm hit)).symm
  simpa [update,Registers.write,hit,diff] using rep i

-- Bundling each committed row makes reset and single-destination
-- architectural updates observable at all 32 real next-state outputs.
def image (map : Reg → Cell) :=
  (map 0,map 1,map 2,map 3,map 4,map 5,map 6,map 7,
   map 8,map 9,map 10,map 11,map 12,map 13,map 14,map 15,
   map 16,map 17,map 18,map 19,map 20,map 21,map 22,map 23,
   map 24,map 25,map 26,map 27,map 28,map 29,map 30,map 31)

def install (map : Reg → Cell) (rd : Reg) (p : Cell) : Reg → Cell :=
  fun i => if rd = i then p else map i

def applyMap (map : Reg → Cell) (rst enable : Bit) (rd : Reg) (p : Cell) :=
  committedHW rst enable (rd.zeroExtend 6) p 0 0 0 0 0 0
    (map 0) (map 1) (map 2) (map 3) (map 4) (map 5) (map 6) (map 7)
    (map 8) (map 9) (map 10) (map 11) (map 12) (map 13) (map 14) (map 15)
    (map 16) (map 17) (map 18) (map 19) (map 20) (map 21) (map 22) (map 23)
    (map 24) (map 25) (map 26) (map 27) (map 28) (map 29) (map 30) (map 31)

def edge (map : Reg → Cell) (rd : Reg) (p : Cell) := applyMap map 0 1 rd p
def start (map : Reg → Cell) := applyMap map 1 0 0 0

def idle (map : Reg → Cell) (rd : Reg) (p : Cell) := applyMap map 0 0 rd p

theorem idle_ok (map : Reg → Cell) (rd : Reg) (p : Cell) :
    idle map rd p = image map := by
  simp only [idle,applyMap,committedHW,image,Prod.mk.injEq]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem start_ok (map : Reg → Cell) :
    start map = image (fun r => r.zeroExtend 7) := rfl

theorem edge_ok (map : Reg → Cell) (rd : Reg) (p : Cell) :
    edge map rd p = image (install map rd p) := by
  simp only [edge,applyMap,committedHW,image,install,Prod.mk.injEq]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

end Operands

def fromFile (j : Lane) (ex : BoomExtra) (w : Word) (s : Operands.Sources) (p : Cell) :=
  let (x,y) := Operands.fetch s j w
  let run := select j RetireViews.boomLane0 RetireViews.boomLane1 RetireViews.boomLane2
  let (dw,fn,l,r,_,_,_,mov,sel,ip,k) := IntegerViews.boomD w 0 0
  let (dw,fn,l,r,mov,rvc,sfb,k,sel) := IntegerViews.boomRead dw fn l r mov 0 0 k sel
  let (dw,fn,l,r,mov,rvc,sfb,k,i) :=
    IntegerViews.boomTransfer dw fn l r mov rvc sfb k sel (ip.zeroExtend 64)
  let (valid,dst,kind,value) := run l r dw fn x y i mov rvc sfb ex.br ex.pred ex.alias
    ex.pc ex.lob ex.edge k ex.prs1 1 1 p 0
  RetireHW.ALU.mk valid kind dst value

theorem sampled (j : Lane) (ex : BoomExtra) (w : Word) (s : Operands.Sources)
    (p : Cell) (m : Machine) (ok : Operands.ready s m w) :
    fromFile j ex w s p = response j ex w m p := by
  unfold fromFile
  rw [Operands.fetched s m w j ok]
  rfl

theorem Attempt.fromBoomOperands (m : Machine) (n : Nat) (w : Word)
    (e : BoomExtra) (r : Rob) (b : Bypasses) (lane exec : Lane)
    (p : Cell) (u v : RetireHW.ALU) (rf : RF) (ws : List Port)
    (src : Operands.Sources) (operands : Operands.ready src m w)
    (same : (latest r.head b lane).extractLsb' 7 7 = p)
    (reg : (latest r.head b lane).extractLsb' 14 6 = (d w).zeroExtend 6)
    (kind : (latest r.head b lane).extractLsb' 20 2 = 0)
    (live : survives p ws) :
    let (x,y,z) := place exec (fromFile exec e w src p) u v
    Attempt m n w (observed n m.pc w r b lane
      (ws.foldl update (update rf (RetireHW.write x y z exec)))) := by
  rw [sampled exec e w src p m operands]
  exact Attempt.fromExe m n w e r b lane exec p u v rf ws same reg kind live

end SailBridge.Retirement
