import BoomFresh

/-! Continuous sliding window of the three store ages and the older
SRAM sample. Each step advances memory, issues the next masked write
and may accept an unrelated refill. -/
noncomputable section
namespace SailBridge.BoomFresh
open NativeSystem Data Load
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

structure Pipe where
  ram : Memory
  s5 : Writes
  s4 : Writes
  s3 : Writes

def Pipe.image (p : Pipe) := tick p.ram p.s5
def Pipe.latestRam (p : Pipe) := tick (tick p.image p.s4) p.s3
def row (a : Addr) := a.extractLsb' 4 8
def readWord (l : Line) (m : Memory) :=
  let b := m l.way (row l.addr)
  if l.addr.getLsbD 3 then b.extractLsb' 64 64 else b.extractLsb' 0 64

def overlay (l : Line) (w : Writes) (old : Word) :=
  if w.store = 1 ∧ same l w.addr then w.word else old

def Routed (l : Line) (w : Writes) :=
  (w.store = 1 → (selected w.ways l.way = true ∧
    w.addr.extractLsb' 3 9 = l.addr.extractLsb' 3 9 ↔ same l w.addr)) ∧
  (w.store ≠ 1 → w.refill = 1 → selected w.fillWays l.way = true → w.fillAddr.extractLsb' 4 8 = row l.addr → False)

def Good (l : Line) (p : Pipe) := Routed l p.s5 ∧ Routed l p.s4 ∧ Routed l p.s3

theorem updated (l : Line) (w : Writes) (m : Memory) (ok : Routed l w) :
    readWord l (tick m w) = overlay l w (readWord l m) := by
  dsimp only [readWord,tick]
  rw [(write_step _ _ _ _).2]
  generalize m l.way (row l.addr) = b
  dsimp only [overlay,Routed,row,applyWrite,merged,same] at *
  bv_decide -structures -enums -fixedInt -embeddedConstraintSubst -andFlattening

def sample (p : Pipe) (u : Access) : Beat :=
  let data := fun k => p.image k (row u.q.addr)
  s3DataHW u.q.addr p.s3.store p.s3.addr p.s3.word p.s4.store p.s4.addr p.s4.word
    p.s5.store p.s5.addr p.s5.word u.meta.1
    (data 0) (data 1) (data 2) (data 3) (data 4) (data 5) (data 6) (data 7)

-- The SRAM sample is two clocks old. The coincidence on the oldest edge
-- affects both the SRAM word and S5, but applying that write twice is inert.
theorem fresh (l : Line) (p : Pipe) (u : Access)
    (ok : Good l p) (normal : u.r.kind = 4)
    (here : same l u.q.addr) (live : resident l u.tags) :
    (sample p u).extractLsb' 0 64 = readWord l p.latestRam := by
  have addr : row u.q.addr = row l.addr ∧ u.q.addr.getLsbD 3 = l.addr.getLsbD 3 := by
    unfold same at here; unfold row; bv_decide
  unfold sample
  dsimp only
  rw [selectedData,chooses l u normal here live]
  have chosen := one_hot_data l.way (fun k => p.image k (row u.q.addr))
  unfold mux at chosen
  unfold same at here
  rw [chosen,bypass,addr.1,addr.2,here]
  have base : overlay l p.s5 (readWord l p.image) = readWord l p.image := by
    unfold Pipe.image
    rw [updated l _ _ ok.1]
    unfold overlay
    split <;> rfl
  rw [Pipe.latestRam,updated l _ _ ok.2.2,updated l _ _ ok.2.1]
  change overlay l p.s3 (overlay l p.s4 (overlay l p.s5 (readWord l p.image))) = _
  rw [base]

def issue (p : Pipe) (u : Access) : Writes :=
  let (ways,a,c,n,d,_,_,_,_,_,_) := delays u.meta.1 u.q.addr u.q.cmd u.q.size (operand u)
    p.s3.store p.s3.addr p.s3.word p.s4.store p.s4.addr p.s4.word
  ⟨u.pins.2.1,ways,a,storeHW a n c (sample p u) d,u.refill,u.fillWays,u.fillAddr,u.fillData⟩

def step (p : Pipe) (u : Access) : Pipe :=
  let (_,_,_,_,_,v4,a4,d4,v5,a5,d5) := delays u.meta.1 u.q.addr u.q.cmd u.q.size (operand u)
    p.s3.store p.s3.addr p.s3.word p.s4.store p.s4.addr p.s4.word
  ⟨p.image,{p.s4 with store := v5, addr := a5, word := d5},
    {p.s3 with store := v4, addr := a4, word := d4},issue p u⟩

theorem shifted (p : Pipe) (u : Access) :
    step p u = ⟨p.image,p.s4,p.s3,issue p u⟩ := by
  unfold step
  rw [(registerPath 0 0 _ _ _ _ _ _ _ _ _ _ _).2]

theorem enabled (u : Access) (normal : u.r.kind = 4) (st : u.q.cmd = 1) :
    u.pins.2.1 = 1 ↔ u.valid = 1 ∧ u.meta.1 ≠ 0 ∧ u.meta.2.2 = 3 ∧
      u.blocked = 0 ∧ u.nack = 0 := by
  unfold Access.pins
  rw [normal,(Permission.normal_gates _ _ _ _ _ _ _ _ _ _).2.1,st]
  dsimp only [Permission.allows,Permission.writes]
  bv_decide -structures -enums

structure Legal (l : Line) (u : Access) : Prop where
  normal : u.pins.2.1 = 1 → sameSet l u.q.addr → u.r.kind = 4
  holds : sameSet l u.q.addr → resident l u.tags
  scalar : u.pins.2.1 = 1 → same l u.q.addr → u.q.cmd = 1 ∧ aligned u.q
  protect : u.pins.2.1 ≠ 1 → u.refill = 1 → selected u.fillWays l.way = true →
    u.fillAddr.extractLsb' 4 8 ≠ row l.addr

def effect (l : Line) (v : Word) (u : Access) : Word :=
  if u.pins.2.1 = 1 ∧ same l u.q.addr then merge v u.payload (u.q.addr.zeroExtend 64) u.q.size
  else v

theorem progress (l : Line) (p : Pipe) (u : Access) (ok : Good l p) (legal : Legal l u) :
    Good l (step p u) ∧ readWord l (step p u).latestRam = effect l (readWord l p.latestRam) u := by
  have new : Routed l (issue p u) := by
    refine ⟨fun st => ?_,legal.protect⟩
    by_cases near : sameSet l u.q.addr
    · exact addressed l u (legal.normal st near) legal.holds
    change selected u.meta.1 l.way = true ∧ _ ↔ same l u.q.addr
    change selected u.meta.1 l.way = true ∧ u.q.addr.extractLsb' 3 9 = l.addr.extractLsb' 3 9 ↔ _
    unfold sameSet at near; unfold same
    bv_decide -structures -enums
  rw [shifted]
  refine ⟨⟨ok.2.1,ok.2.2,new⟩,?_⟩
  change readWord l (tick p.latestRam (issue p u)) = _
  rw [updated _ _ _ new]
  change (if u.pins.2.1 = 1 ∧ same l u.q.addr then
    storeHW u.q.addr u.q.size u.q.cmd (sample p u) (operand u) else _) = _
  unfold effect
  split
  · rename_i both
    obtain ⟨cmd,okStore⟩ := legal.scalar both.1 both.2
    have set : sameSet l u.q.addr := by
      have a := both.2
      unfold same at a; unfold sameSet; bv_decide
    rw [store _ _ okStore cmd,fresh _ _ _ ok (legal.normal both.1 set) both.2 (legal.holds set)]
  · rfl

theorem trace (l : Line) (p : Pipe) (us : List Access) (ok : Good l p)
    (legal : ∀ u ∈ us, Legal l u) :
    Good l (us.foldl step p) ∧ readWord l (us.foldl step p).latestRam =
      us.foldl (effect l) (readWord l p.latestRam) := by
  induction us generalizing p with
  | nil => exact ⟨ok,rfl⟩
  | cons u us ih =>
    obtain ⟨good,word⟩ := progress l p u ok (legal u (.head _))
    obtain ⟨done,latest⟩ := ih _ good (fun v h => legal v (.tail _ h))
    rw [List.foldl_cons,List.foldl_cons]
    exact ⟨done,latest.trans (by rw [word])⟩

def idle : Writes := ⟨0,0,0,0,0,0,0,0⟩

def beginAt (m : Memory) (w : Writes) : Pipe := ⟨tick m w,idle,idle,idle⟩

def half (a : Addr) (b : Beat) :=
  if a.getLsbD 3 then b.extractLsb' 64 64 else b.extractLsb' 0 64

-- Any prior SRAM contents, including re-use after dirty lines. Start the
-- interval with the actual refill deposit and an empty store pipeline.
theorem installed (l : Line) (m : Memory) (w : Writes)
    (idleStore : w.store = 0) (valid : w.refill = 1)
    (way : selected w.fillWays l.way = true) (which : w.fillAddr.extractLsb' 4 8 = row l.addr) :
    Good l (beginAt m w) ∧ readWord l (beginAt m w).latestRam = half l.addr w.fillData := by
  have safe : Routed l idle := by simp [Routed,idle]
  refine ⟨⟨safe,safe,safe⟩,?_⟩
  dsimp only [Pipe.latestRam,Pipe.image,beginAt]
  rw [updated _ _ _ safe,updated _ _ _ safe,updated _ _ _ safe]
  dsimp only [readWord,tick]
  rw [(write_step _ _ _ _).2]
  simp [applyWrite,overlay,idleStore,valid,way,which,idle,row,half] at *

def output (p : Pipe) (u : Access) :=
  fullPort u.r u.gate ((sample p u).extractLsb' 0 64) ((sample p u).extractLsb' 64 64)

-- A responding, aligned scalar load launched by the cache arbiters
-- must select the right physical SRAM row and return this window's value.
theorem loaded (l : Line) (p : Pipe) (u : Access) (i : Control)
    (ok : Good l p) (normal : u.r.kind = 4) (live : resident l u.tags)
    (launched : u.r = launch i) (here : same l u.q.addr)
    (rd : u.q.cmd = 0) (align : aligned u.q) (v : (output p u).1 = 1) :
    accepted i u.r ∧ u.r.enable = 1 ∧ u.r.row = row l.addr ∧
    (output p u).2.1 = u.q.ldq ∧ (output p u).2.2 = decode u.q (readWord l p.latestRam) := by
  obtain ⟨send,_,_,id,reply⟩ := format_full u.r u.gate _ _ v
  have arb : u.r.send = 1 → accepted i u.r ∧ u.r.enable = 1 ∧
      u.r.row = row u.q.addr ∧ u.r.metaRead = 1 ∧ u.r.idx = u.q.addr.extractLsb' 6 6 := by
    unfold Access.q; rw [launched]; exact arbitration i
  have eq : row u.q.addr = row l.addr := by unfold same at here; unfold row; bv_decide
  obtain ⟨src,en,r,_⟩ := arb send
  refine ⟨src,en,r.trans eq,id,?_⟩
  rw [← fresh l p u ok normal here live]
  exact reply (.inl rd) align

end SailBridge.BoomFresh
