import ParallelOrder
import AtomicWritePath

/-! At any event cut, use the observed S2 result, controller decision
and masked ALU value with the generated Sail actions on one RAM. -/
noncomputable section
namespace SailBridge.Parallel
open NativeSystem.FabricRTL (Network)
open AtomOrder AtomSchedule Memory Memory.Scalar
open LeanRV64D LeanRV64D.Functions
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

variable {z : Network} {c : Chip} {m : RVWMO.RAM} {n : Nat} {e : Event} {pre post : List Event}

theorem source (mem : e ∈ c.issued n) :
    c.Active e.clock e.hart ∧ c.event e.clock e.hart = e := by
  induction n with
  | zero => simp [Chip.issued] at mem
  | succ n ih =>
    rw [Chip.issued,List.mem_append] at mem
    rcases mem with old|new
    · exact ih old
    obtain ⟨h,a,rfl⟩ := c.members.mp new
    exact ⟨a,rfl⟩

def updateWord (p : AtomStage.Input) (boom : Bool) (packet : Word) :=
  if boom then NativeSystem.Data.storeHW p.addr p.size p.cmd p.data packet
  else AtomicWriteViews.rocket (AtomicWrite.mask p.addr p.size) p.cmd (p.data.extractLsb' 0 64) packet

variable (p : Ports z c)
include p

theorem masked {fn} (mem : e ∈ c.issued n) (op : e.kind = .amo fn) (packet : Word)
    (pos : AtomicWrite.positioned (c.i e.clock e.hart).addr e.size packet e.operand) :
    let i := c.i e.clock e.hart
    updateWord i (c.b e.hart) packet =
      AtomicWrite.merge i.addr i.size (i.data.extractLsb' 0 64) (value e) := by
  obtain ⟨a,eq⟩ := source mem
  generalize time : e.clock = t at *
  generalize id : e.hart = h at *
  subst e
  have ok := (shape p (n := t) (e := c.event t h) (c.members.mpr ⟨h,a,rfl⟩)).1
  simp only [well,op,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  have sz : AtomicWrite.wide (c.i t h).size := ok.1.1
  have al : AtomicWrite.aligned (c.i t h).addr (c.i t h).size := p.aligned _ _ a
  have raw := AtomicWrite.data c.b (c.q t) (c.i t) ⟨h,t,t,c.arg t h⟩ packet op sz al pos
  intro i
  unfold updateWord
  split
  · rw [AtomicWrite.same _ _ _ _ _ sz al]
    exact raw
  exact raw

variable (s : Storage c m) (pairs : Exact c)
include s pairs

theorem amo {fn} (cut : c.issued n = pre ++ e :: post) (op : e.kind = .amo fn) (ctx : State)
    {rs1 rs2 rd aq rl pb}
    (port : SailAtom.AMOPort (state m (c.issued n) pre ctx) rs1 rs2 rd e.addr e.operand e.size
      (SailAtom.operation fn) aq rl pb) (packet : Word)
    (pos : AtomicWrite.positioned (c.i e.clock e.hart).addr e.size packet e.operand) :
    let i := c.i e.clock e.hart
    execute_AMO (SailAtom.operation fn) aq rl rs2 rs1 (width e.size) rd (state m (c.issued n) pre ctx) =
      commit rd e.result (state m (c.issued n) (pre ++ [e]) ctx) ∧
    updateWord i (c.b e.hart) packet =
      AtomicWrite.merge i.addr i.size (i.data.extractLsb' 0 64) (value e) :=
  ⟨AtomOrder.amo (order p s pairs n) cut op ctx port,
    masked p (n := n) (by rw [cut]; simp) op packet pos⟩

theorem lr (cut : c.issued n = pre ++ e :: post) (op : e.kind = .lr) (ctx : State)
    {rs1 rd aq rl} (port : SailAtom.LRPort (state m (c.issued n) pre ctx) rs1 e.addr e.size aq rl) :
    execute_LOADRES aq rl rs1 (width e.size) rd (state m (c.issued n) pre ctx) =
      commit rd e.result (state m (c.issued n) (pre ++ [e]) ctx) :=
  AtomOrder.lr (order p s pairs n) cut op ctx port

open SailAtom (SCBus storeWith scPortWith executeSCWith)

theorem sc (cut : c.issued n = pre ++ e :: post) (op : e.kind = .sc) (ctx : State)
    {rs1 rs2 rd aq rl}
    (port : SCBus (state m (c.issued n) pre ctx) rs1 rs2 e.addr e.operand e.size aq rl) :
    let q := c.q e.clock
    storeWith (lookup q e) aq rl rs2 rs1 (width e.size) rd (state m (c.issued n) pre ctx) =
      commit rd e.result (state m (c.issued n) (pre ++ [e]) ctx) ∧
    (hit q e = true → ∃ a r mid, Pair m pre e a r mid) := by
  obtain ⟨take,eq⟩ := source (e := e) (n := n) (c := c) (by rw [cut]; simp)
  have response := Chip.scResult p.toPinsOK take (by rw [eq]; exact op)
  dsimp only at response
  rw [eq] at response
  intro q
  constructor
  · let t := state m (c.issued n) pre ctx
    have route := scPortWith (lookup q e) (win := hit q e) port rfl
    have step := executeSCWith (rd := rd) port.wide route (Memory.Scalar.write t e.addr e.operand e.size)
    change storeWith (lookup q e) aq rl rs2 rs1 (width e.size) rd t =
      commit rd (if hit q e then 0 else 1)
        (if hit q e then putN t e.addr.toNat (payload e.operand e.size) (width e.size) else t) at step
    change e.result = if hit q e then 0 else 1 at response
    rw [← response] at step
    rw [step,following]
    cases live : hit q e <;> simp [live] at response <;>
      simp [RVWMO.advance,effect,writes,value,op,response,t]
  intro live
  exact pairing p s pairs cut (by simp [success,op,response,show hit (c.q e.clock) e = true from live])

end SailBridge.Parallel
