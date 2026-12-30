import Advance

/-! Fetch PC conservation through S1, S2, replay and the fetch queue.
A redirect can supersede a pending response at any of these locations. -/
namespace SailBridge.Advance
open IntegerHW RetireHW Reach Connected
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

structure Stages where
  first : Bit
  a : PC
  second : Bit
  b : PC
  retry : Bit
  enabled : Bit

structure Pins where
  valid : Bit
  data : Word
  tlb : Bit
  idx : Bit
  page : Bit
  access : Bit
  prediction : BitVec 39
  taken : Bit
  branch : Bit
  kill : Bit
  miss : Bit
  suffix : Bit
  redo : Bit
  again : Bit

structure Source where
  reset : Bit
  inlet : Response
  next : Stages

def fetch (f : Stages) (q : Queue) (u : Pins) (req : Bit × PC)
    (rst : Bit) (base : Word) : Source :=
  let (flush,v,pc,w,t,i,r,x,a,y,b,h,e) := AdvanceViews.front
    f.first f.a f.second f.b f.retry f.enabled req.1 req.2 (~~~q.v4) (mask q)
    u.valid u.data u.tlb u.idx u.page u.access rst base
    u.prediction u.taken u.branch u.kill u.miss u.suffix u.redo u.again
  ⟨flush,⟨v,pc,w,t,i,r⟩,⟨x,a,y,b,h,e⟩⟩

def restart (vector : Word) : PC := 0#8 ++ vector.extractLsb' 1 31 ++ 0#1

-- One of the PC registers that will supply the first response.
-- The retry case includes reset and a replay pending from S2.
def waiting (f : Stages) (pc : PC) :=
  pc.getLsbD 0 = false ∧
  ((f.second = 0 ∧ f.retry = 1 ∧ f.b = pc) ∨
   (f.second = 0 ∧ f.retry = 0 ∧ f.first = 1 ∧ f.a = pc) ∨
   (f.second = 1 ∧ f.retry = 0 ∧ f.enabled = 1 ∧ f.b = pc))

def owed (f : Stages) (q : Queue) (pc : PC) :=
  (q.v0 = 1 ∧ q.p0.pc = pc) ∨ (empty q ∧ waiting f pc)

theorem initial (f : Stages) (q : Queue) (u : Pins) (req : Bit × PC) (vector : Word) :
    let z := fetch f q u req 1 vector
    z.reset = 1 ∧ waiting z.next (restart vector) := by
  simp only [waiting,restart,fetch,AdvanceViews.front,Bit]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem redirect (f : Stages) (q : Queue) (u : Pins) (pc : PC) (vector : Word) :
    let z := fetch f q u (1,pc) 0 vector
    z.reset = 1 ∧ waiting z.next (pc.extractLsb' 1 39 ++ 0#1) := by
  simp only [waiting,fetch,AdvanceViews.front,Bit]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem advance (f : Stages) (q : Queue) (u : Pins) (req : Bit × PC) (vector : Word)
    (pc : PC) (free : empty q) (watch : waiting f pc) (no : req.1 ≠ 1)
    (absent : (fetch f q u req 0 vector).inlet.valid ≠ 1) :
    waiting (fetch f q u req 0 vector).next pc := by
  simp only [waiting,fetch,AdvanceViews.front,empty,mask,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem shows (f : Stages) (q : Queue) (u : Pins) (req : Bit × PC) (vector : Word)
    (pc : PC) (watch : owed f q pc)
    (valid : (present q (fetch f q u req 0 vector).inlet).valid = 1) :
    (present q (fetch f q u req 0 vector).inlet).data.pc = pc := by
  rcases watch with ⟨v,word⟩ | ⟨free,pending⟩
  · rw [present,if_pos v]
    exact word
  · have e : q.v0 ≠ 1 := by rw [free.1]; decide
    rw [present,if_neg e] at valid ⊢
    simp only [waiting,fetch,AdvanceViews.front,Bit] at *
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem gap (q : Pipe) (i : Input) (resp : Bit)
    (ok : benign i) (wire : (i.target,i.redirect) = Recovery.resolve q i resp)
    (quiet : i.redirect ≠ 1) (none : i.valid ≠ 1) (idle : resp ≠ 1)
    (x : q.x.valid ≠ 1) : q.m.valid ≠ 1 := by
  simp only [benign,Reach.clear,Recovery.resolve,RecoveryViews.resolve,Prod.mk.injEq,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

structure Hardware where
  f : Stages
  q : Queue
  b : Buffer

structure Clock where
  pins : Pins
  vector : Word
  req : Bit × PC
  wb : Bit
  mem : Bit
  stall : Bit

def source (a : Hardware) (k : Clock) (rst : Bit) :=
  fetch a.f a.q k.pins k.req rst k.vector

def offered (a : Hardware) (k : Clock) (rst : Bit) := present a.q (source a k rst).inlet

def sink (a : Hardware) (k : Clock) (rst : Bit) :=
  let control := AdvanceViews.control k.stall k.wb k.mem
  decode a.b rst control.1 control.2 (offered a k rst)

def edge (a : Hardware) (k : Clock) (rst : Bit) : Hardware :=
  let z := source a k rst
  let b := sink a k rst
  ⟨z.next,(transfer a.q z.reset b.ready z.inlet).next,b.next⟩

-- Even with a fall-through response and a simultaneous dequeue,
-- the two pre-edge functions used to break that combinational loop
-- agree with the actual outputs on the connected clock.
theorem consistent (a : Hardware) (k : Clock) (rst : Bit) :
    let z := source a k rst
    let b := sink a k rst
    let port := transfer a.q z.reset b.ready z.inlet
    let p := port.out.data
    let seen := offered a k rst
    port.ready = ~~~a.q.v4 ∧ port.mask = mask a.q ∧
    AdvanceViews.link port.out.valid p.pc p.word p.taken p.idx p.replay b.ready =
      (seen.valid,seen.data.pc,seen.data.word,seen.data.taken,seen.data.idx,seen.data.replay,b.ready) := by
  intro z b port p seen
  obtain ⟨ready,status,resp⟩ := head a.q z.reset b.ready z.inlet
  have eq : port.out = seen := resp
  unfold p
  rw [eq]
  exact ⟨ready,status,rfl⟩

def valid (P : Packet → Prop) (a : Hardware) := carries P a.q ∧ a.b.valid = 0

theorem reset (a : Hardware) (k : Clock) (P : Packet → Prop) :
    valid P (edge a k 1) ∧ owed (edge a k 1).f (edge a k 1).q (restart k.vector) := by
  obtain ⟨clr,pc⟩ := initial a.f a.q k.pins k.req k.vector
  have e : empty (edge a k 1).q := by
    simp only [edge,source,clr]
    exact flush _ _ _
  exact ⟨⟨cleared P e,resetBuffer _ _ _ _⟩,.inr ⟨e,pc⟩⟩

theorem ordinary (a : Hardware) (k : Clock)
    (none : a.b.valid = 0) (word : accepts full (offered a k 0).valid (offered a k 0).data) :
    let z := sink a k 0
    z.valid = (offered a k 0).valid ∧ z.pc = (offered a k 0).data.pc ∧
      z.replay = 0 ∧ (edge a k 0).b.valid = 0 ∧
      (z.valid = 1 → z.word = (offered a k 0).data.word ∧ z.short = 0 ∧ z.ready = ~~~k.stall) := by
  simp only [sink,edge,controls]
  obtain ⟨v,pc,r,nxt,w⟩ := expand a.b (k.wb ||| k.mem) (~~~k.stall) (offered a k 0) none word
  exact ⟨v,pc,r,nxt,fun h => w (v.symm.trans h)⟩

theorem canceled (a : Hardware) (k : Clock) (send : k.req.1 = 1) :
    owed (edge a k 0).f (edge a k 0).q (k.req.2.extractLsb' 1 39 ++ 0#1) := by
  have eq : k.req = (1,k.req.2) := Prod.ext send rfl
  obtain ⟨rst,pc⟩ := redirect a.f a.q k.pins k.req.2 k.vector
  have line : (source a k 0).reset = 1 ∧
      waiting (source a k 0).next (k.req.2.extractLsb' 1 39 ++ 0#1) := by
    unfold source
    rw [eq]
    exact ⟨rst,pc⟩
  refine .inr ⟨?_,line.2⟩
  simp only [edge,line.1]
  exact flush _ _ _

theorem blocked (a : Hardware) (k : Clock) (no : k.req.1 ≠ 1)
    (pop : (sink a k 0).ready = 0) (live : (offered a k 0).valid = 1) (pack : packed a.q) :
    owed (edge a k 0).f (edge a k 0).q (offered a k 0).data.pc := by
  have clr : (source a k 0).reset = 0 := by
    simp only [source,fetch,AdvanceViews.front,Bit] at no ⊢
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
  have retain := stalled a.q (source a k 0).inlet pack live
  refine .inl ?_
  simp only [edge,pop,clr]
  exact ⟨retain.1,congrArg Packet.pc retain.2⟩

theorem missed (a : Hardware) (k : Clock) (pc : PC) (watch : owed a.f a.q pc) (no : k.req.1 ≠ 1)
    (silent : (offered a k 0).valid ≠ 1) : owed (edge a k 0).f (edge a k 0).q pc := by
  rcases watch with ⟨yes,_⟩ | ⟨free,pc'⟩
  · simp [offered,present,yes] at silent
  · have clr : (source a k 0).reset = 0 := by
      simp only [source,fetch,AdvanceViews.front,Bit] at no ⊢
      bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
    have absent : (source a k 0).inlet.valid ≠ 1 := by
      have v : a.q.v0 ≠ 1 := by rw [free.1]; decide
      simpa only [offered,present,if_neg v] using silent
    refine .inr ⟨?_,advance _ _ _ _ _ pc free pc' no absent⟩
    simp only [edge,clr]
    exact idle _ _ _ free silent

namespace Example

def seed : Hardware :=
  let p : Packet := ⟨0x100,0,1,1,1⟩
  ⟨⟨1,0x100,1,0x100,0,1⟩,⟨1,1,1,1,1,p,p,p,p,p⟩,⟨1,0x100,0,1⟩⟩

def drive (n : Nat) : Clock :=
  let pins : Pins := ⟨if n ≥ 6 then 1 else 0,0x00100093,0,0,0,0,0,0,0,0,0,0,0,0⟩
  ⟨pins,0x80000000,if n = 8 then (1,0x80000008) else (0,0),
    0,if n = 8 then 1 else 0,if n = 6 then 1 else 0⟩

def step : Nat → Hardware
  | 0 => edge seed (drive 0) 1
  | n+1 => edge (step n) (drive n) 0

def bus (n : Nat) := sink (step n) (drive n) 0

-- Stale queue contents and a partial IBuf word are cleared on reset.
-- S2 misses twice. One response is stalled and retried from slot zero.
-- A subsequent redirect flushes that queue before PC 0x80000008 arrives.
theorem exercise :
    mask (step 0).q = 0 ∧ (step 0).b.valid = 0 ∧
    (step 2).f.second = 1 ∧ (bus 2).valid = 0 ∧
    (step 4).f.second = 1 ∧ (bus 4).valid = 0 ∧
    (bus 6).valid = 1 ∧ (bus 6).ready = 0 ∧ (bus 6).pc = 0x80000000 ∧
    mask (step 7).q = 1 ∧ (bus 7).valid = 1 ∧ (bus 7).ready = 1 ∧
    (bus 7).pc = 0x80000000 ∧ (bus 7).word = 0x00100093 ∧
    mask (step 8).q = 1 ∧ mask (step 9).q = 0 ∧ (bus 9).valid = 0 ∧
    (bus 10).valid = 1 ∧ (bus 10).ready = 1 ∧ (bus 10).pc = 0x80000008 := by
  decide +kernel

end Example

end SailBridge.Advance
