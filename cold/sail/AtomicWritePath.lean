import AtomicWrite

/-! Relate the update at an AtomStage observation to BOOM SRAM
and to the eight Rocket pending-store registers. -/
noncomputable section
namespace SailBridge.AtomicWrite
open AtomStage AtomSchedule
open NativeSystem.Data
open AtomicWriteViews
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

abbrev B := BitVec 1
abbrev Ways := BitVec 8

def issue (q : AtomCounter.State) (p : Input) (packet : Word) (notify : B) :=
  AtomicWriteViews.boom p.addr p.size p.cmd packet p.enabled notify q.count q.line p.mode
    (AtomStageViews.latch p.priorNack).2.2 p.data p.hit (stage true q p).bus.w

theorem starts (q : AtomCounter.State) (p : Input) (packet : Word) (notify : B)
    (cmd : rmw p.cmd) (accepted : fire true q p) (hit : p.hit = 1) :
    issue q p packet notify = (p.addr,p.size,p.cmd,p.data,packet,1) := by
  simp only [issue,AtomicWriteViews.boom,AtomStageViews.latch,fire,AtomCounter.accepted,
    stage,AtomStageViews.boom,if_true,rmw,Prod.mk.injEq,true_and] at *
  bv_decide

def store (q : AtomCounter.State) (p : Input) (packet : Word) (notify : B)
    (ways : Ways) (other : Writes) : Writes :=
  let (a,s,c,o,d,en) := issue q p packet notify
  {other with store := en, ways := ways, addr := a, word := storeHW a s c o d}

theorem put (ways : Ways) (addr : Addr) (v : Word) (other : Writes)
    (k : Way) (before : Beat) (enabled : selected ways k = true) :
    update {other with store := 1, ways := ways, addr := addr, word := v}
      k (addr.extractLsb' 4 8) before = (0,merged addr v before) := by
  have eq := write_step {other with store := 1, ways := ways, addr := addr, word := v}
    k (addr.extractLsb' 4 8) before
  apply Prod.ext
  · exact eq.1.trans (show ~~~(1#1) = 0 by decide)
  · refine eq.2.trans ?_
    simp [applyWrite,enabled]

-- The old SRAM beat may differ from the forwarded S2 input. The
-- other 64-bit lane is retained from SRAM. Refill is backpressured.
theorem bankStep (q : File) (i : Inputs) (t : Ticket) {f} (packet : Word) (notify : B)
    (ways : Ways) (other : Writes) (k : Way) (before : Beat)
    (cmd : (observe ReservationNet.boom q i t).kind = .amo f)
    (go : fire true (q t.hart) (i t.hart)) (hit : (i t.hart).hit = 1)
    (sz : wide (i t.hart).size) (al : aligned (i t.hart).addr (i t.hart).size)
    (pos : positioned (i t.hart).addr (i t.hart).size packet t.operand)
    (enabled : selected ways k = true) :
    let p := i t.hart
    let next := update (store (q t.hart) p packet notify ways other) k (p.addr.extractLsb' 4 8) before
    let value := AtomOrder.value (observe ReservationNet.boom q i t)
    next = (0, merged p.addr (merge p.addr p.size (p.data.extractLsb' 0 64) value) before) := by
  dsimp only
  have knd : kind (i t.hart).cmd = .amo f := cmd
  unfold store
  rw [starts _ _ _ _ (matching knd).1 go hit]
  dsimp only
  rw [same _ _ _ _ _ sz al,data ReservationNet.boom q i t packet cmd sz al pos]
  exact put _ _ _ _ _ _ enabled

abbrev First := Addr × Ways × Cmd × Word
abbrev Second := Addr × Ways × Ways × Ways × Ways × Ways × Ways × Ways × Ways × Ways

def push (a : Addr) (s : Size) (c : Cmd) (v : Word) (m : Ways) (old : First) :=
  capture a s c v m 1 0 old.1 old.2.1 old.2.2.1 old.2.2.2

theorem captured (a : Addr) (s : Size) (c : Cmd) (v : Word) (m : Ways) (old : First)
    (cmd : rmw c) (sz : wide s) (al : aligned a s) :
    push a s c v m old = (a,mask a s,c,v) := by
  simp only [push,capture,rmw,wide,aligned,Sequence.aligned,mask,Prod.mk.injEq] at *
  bv_decide

-- No D override of the S1 lookup on this edge. The pstore keeps the
-- virtual address while S2 takes the selected physical tag.
theorem physical (a : Addr) (size : Size) (c : Cmd) (sign : B) (tag : BitVec 20)
    (d : B) (opc : BitVec 3) (ua : Addr) (us : Size) (ux : B)
    (oa : Addr) (os : Size) (oc : Cmd) (ox : B)
    (noOverride : d = 0 ∨ opc ≠ 1) :
    request a size c sign 1 0 tag d opc ua us ux oa os oc ox =
      (0#8 ++ tag ++ a.extractLsb' 0 12,size,c,sign) := by
  simp only [request,Prod.mk.injEq]
  bv_decide

def advanceTo (held can : B) (q : AtomCounter.State) (p : Input) (full drain : B)
    (a : Addr) (m : Ways) (d : Word) (old : Second) :=
  let (x,y,b0,b1,b2,b3,b4,b5,b6,b7) := old
  advance held can p.cmd p.addr q.count q.line full drain a m d x y b0 b1 b2 b3 b4 b5 b6 b7

def packed (a : Addr) (m : Ways) (v : Word) : Second :=
  (a,m,v.extractLsb' 0 8,v.extractLsb' 8 8,v.extractLsb' 16 8,v.extractLsb' 24 8,
   v.extractLsb' 32 8,v.extractLsb' 40 8,v.extractLsb' 48 8,v.extractLsb' 56 8)

theorem advances (held : B) (q : AtomCounter.State) (p : Input) (full drain : B)
    (a : Addr) (m : Ways) (d : Word) (old : Second)
    (cmd : rmw p.cmd) (go : fire false q p) (space : full = drain) :
    advanceTo held (stage false q p).bus.d q p full drain a m d old = packed a m d := by
  simp only [advanceTo,advance,packed,rmw,fire,AtomCounter.accepted,stage,AtomStageViews.rocket,
    Bool.false_eq_true,if_false,Prod.mk.injEq] at *
  bv_decide

theorem page (a b : Addr) (s : Size) (low : a.extractLsb' 0 12 = b.extractLsb' 0 12) :
    aligned b s → aligned a s ∧ mask a s = mask b s := by
  simp only [aligned,Sequence.aligned,mask,Size]
  bv_decide

abbrev bigRocket : Tiles := fun _ => false

def pipe (q : AtomCounter.State) (p : Input) (a : Addr) (packet : Word) (m : Ways)
    (prev : First) (old : Second) (held full drain : B) :=
  let (va,wm,c,d) := push a p.size p.cmd packet m prev
  let word := rocket wm c (p.data.extractLsb' 0 64) d
  advanceTo held (stage false q p).bus.d q p full drain va wm word old

theorem pending (q : File) (i : Inputs) (t : Ticket) {f} (packet : Word) (m : Ways)
    (a : Addr) (prev : First) (old : Second) (held full drain : B)
    (cmd : (observe bigRocket q i t).kind = .amo f)
    (go : fire false (q t.hart) (i t.hart)) (space : full = drain)
    (low : a.extractLsb' 0 12 = (i t.hart).addr.extractLsb' 0 12)
    (sz : wide (i t.hart).size) (al : aligned (i t.hart).addr (i t.hart).size)
    (pos : positioned (i t.hart).addr (i t.hart).size packet t.operand) :
    let p := i t.hart
    pipe (q t.hart) p a packet m prev old held full drain =
      packed a (mask p.addr p.size) (merge p.addr p.size (p.data.extractLsb' 0 64)
        (AtomOrder.value (observe bigRocket q i t))) := by
  dsimp only
  have knd : kind (i t.hart).cmd = .amo f := cmd
  obtain ⟨al',eq⟩ := page _ _ _ low al
  unfold pipe
  rw [captured _ _ _ _ _ _ (matching knd).1 sz al',eq]
  dsimp only
  rw [advances _ _ _ _ _ _ _ _ _ (matching knd).1 go space,
    data bigRocket q i t packet cmd sz al pos]

end SailBridge.AtomicWrite
