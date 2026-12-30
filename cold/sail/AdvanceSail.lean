import AdvanceTrace

/-! Derive both the pending-address delivery rule and instruction
selection in Connected.Inputs. Only responses at the upstream ICache
interface are matched to the immutable image. -/
noncomputable section
namespace SailBridge.Advance
open IntegerHW RetireHW Reach Reach.Recovery Connected Sequence
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

structure Frontend where
  seed : Hardware
  boot : Clock
  input : Nat → Pins

def clock (d : Design) (e : Frontend) (n : Nat) : Clock :=
  let q := pipe d n
  let i := bus d n
  ⟨e.input n,e.boot.vector,request q i (d.side n),(tick q i).redirect,i.redirect,i.stall⟩

def state (d : Design) (e : Frontend) : Nat → Hardware
  | 0 => edge e.seed e.boot 1
  | n+1 => edge (state d e n) (clock d e n) 0

def wordOK (prog : Image) (a : PC) (w : Word) :=
  lookup prog (a.signExtend 64) = some w ∧ Mixed.legal w ∧
    a ≠ 0x7ffffffffe ∧ a ≠ 0x7ffffffffc

def authentic (prog : Image) (p : Packet) := full p ∧ wordOK prog p.pc p.word

-- Ordinary predicted streams can have taken branches at the end of the
-- fetch group. Neither a split instruction nor a replay token is used.
def ordinaryPins (f : Stages) (p : Pins) :=
  f.second = 1 → f.enabled = 1 →
  p.kill = 0 ∧ p.miss = 0 ∧ p.redo = 0 ∧ p.again = 0 ∧
  (p.taken = 1 → p.idx = 1) ∧ (p.branch = 1 → p.suffix = 0)

def memory (prog : Image) (f : Stages) (p : Pins) :=
  f.second = 1 → f.enabled = 1 → p.valid = 1 →
    f.b.extractLsb' 0 2 = 0 ∧ p.data.extractLsb' 0 2 = 3 ∧ wordOK prog f.b p.data

theorem admission {prog : Image} {a : Hardware} {k : Clock}
    (clean : ordinaryPins a.f k.pins) (code : memory prog a.f k.pins) :
    let v := (source a k 0).inlet
    accepts (authentic prog) v.valid v.data := by
  intro v yes
  have fields : a.f.second = 1 ∧ a.f.enabled = 1 ∧ k.pins.valid = 1 ∧
      (v.data.taken = 0 ∨ v.data.idx = 1) ∧ v.data.replay = 0 := by
    simp only [v,source,fetch,AdvanceViews.front,ordinaryPins,Bit] at clean yes ⊢
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
  obtain ⟨x,y,z,t,r⟩ := fields
  obtain ⟨pc,low,good⟩ := code x y z
  exact ⟨⟨pc,low,t,r⟩,good⟩

-- The four outputs that drive the pipeline and the valid signal
-- independently routed to the MEM prediction comparator.
def sockets (d : Design) (e : Frontend) (n : Nat) :=
  let a := state d e n
  let k := clock d e n
  let z := sink a k 0
  (bus d n).valid = z.valid ∧ (bus d n).pc = z.pc ∧
  (bus d n).insn = z.word ∧ (bus d n).replay = z.replay ∧
  d.resp n = (offered a k 0).valid

structure Boundary (d : Design) (e : Frontend) (prog : Image) : Prop where
  entry : d.base = restart e.boot.vector
  stable : ∀ n, benign {bus d n with replay := 0}
  free : ∀ n, isolated (d.u n)
  connected : ∀ n, sockets d e n
  metadata : ∀ n, ordinaryPins (state d e n).f (e.input n)
  image : ∀ n, memory prog (state d e n).f (e.input n)

variable {d : Design} {e : Frontend} {prog : Image}

theorem stored (h : Boundary d e prog) (n : Nat) :
    valid (authentic prog) (state d e n) := by
  induction n with
  | zero => exact (reset e.seed e.boot _).1
  | succ n ih =>
    let a := state d e n
    let k := clock d e n
    have incoming := admission (a := a) (k := k) (h.metadata n) (h.image n)
    have live := output ih.1 incoming
    have one : accepts full (offered a k 0).valid (offered a k 0).data := fun v => (live v).1
    exact ⟨contents _ _ ih.1 incoming,(ordinary a k ih.2 one).2.2.2.1⟩

theorem window (h : Boundary d e prog) (n : Nat) :
    let z := sink (state d e n) (clock d e n) 0
    let p := offered (state d e n) (clock d e n) 0
    let i := bus d n
    i.valid = p.valid ∧ i.pc = p.data.pc ∧ i.replay = 0 ∧ d.resp n = i.valid ∧
      (i.valid = 1 → wordOK prog i.pc i.insn ∧ z.ready = ~~~i.stall ∧ z.short = 0) := by
  intro z p i
  let a := state d e n
  let k := clock d e n
  obtain ⟨q,b⟩ := stored h n
  have incoming := admission (a := a) (k := k) (h.metadata n) (h.image n)
  have good : accepts (authentic prog) p.valid p.data := output q incoming
  obtain ⟨v,pc,r,_,data⟩ := ordinary a k b (fun h => (good h).1)
  obtain ⟨valid,addr,word,replay,response⟩ := h.connected n
  have fire : i.valid = p.valid := valid.trans v
  have loc : i.pc = p.data.pc := addr.trans pc
  refine ⟨fire,loc,replay.trans r,response.trans fire.symm,?_⟩
  intro issued
  obtain ⟨value,normal,ready⟩ := data (valid.symm.trans issued)
  have insn : i.insn = p.data.word := word.trans value
  rw [loc,insn]
  exact ⟨(good (fire.symm.trans issued)).2,ready,normal⟩

theorem stable (h : Boundary d e prog) (n : Nat) : benign (bus d n) := by
  have replay := (window h n).2.2.1
  have clean := h.stable n
  dsimp only [benign,Reach.clear] at clean ⊢
  rw [replay]
  exact clean

theorem reachable (h : Boundary d e prog) (n : Nat) : good (pipe d n) := by
  induction n with
  | zero =>
    obtain ⟨norm,x,m,w⟩ := d.init
    exact ⟨norm,fun v => (x v).elim,fun v => (m v).elim,fun v => (w v).elim⟩
  | succ n ih =>
    exact preserve _ _ ih (stable h n) (fun ack => ((window h n).2.2.2.2 ack.1).1.2.1)

theorem room (h : Boundary d e prog) (n : Nat) (v : (pipe d n).m.valid = 1) :
    (pipe d n).m.pc ≠ 0x7ffffffffe ∧ (pipe d n).m.pc ≠ 0x7ffffffffc := by
  have prior (k : Nat) (mv : (pipe d (k+1)).m.valid = 1) :=
    let ok := (reachable h (k+1)).1
    exStep (pipe d k) (bus d k) ⟨mv,ok.1,ok.2.1,ok.2.2.1⟩
  match n with
  | 0 => exact (d.init.2.2.1 v).elim
  | 1 => exact (d.init.2.1 (prior 0 v).1).elim
  | k+2 =>
    have ex := prior (k+1) v
    have id := idStep (pipe d k) (bus d k)
    have fire := (id.1.mp ex.1).1
    rw [show (pipe d (k+2)).m.pc = (bus d k).pc from ex.2.2.1.trans (id.2.2 ex.1).2]
    exact ((window h k).2.2.2.2 fire).1.2.2

-- A request can replace every pending address. If neither stage
-- retains a token then fetch is waiting for the required address.
theorem outstanding (h : Boundary d e prog) (n : Nat)
    (m : (pipe d n).m.valid ≠ 1) (x : (pipe d n).x.valid ≠ 1) :
    owed (state d e n).f (state d e n).q (debt d n) := by
  induction n with
  | zero =>
    rw [debt,h.entry]
    exact (reset e.seed e.boot (authentic prog)).2
  | succ n ih =>
    let q := pipe d n
    let i := bus d n
    let a := state d e n
    let k := clock d e n
    change owed (edge a k 0).f (edge a k 0).q (hold q i (d.side n) (d.resp n) (debt d n))
    have req : k.req = request q i (d.side n) := rfl
    by_cases yes : (request q i (d.side n)).1 = 1
    · rw [hold,if_pos yes]
      have addr : capture q i (d.side n) = (k.req.2.extractLsb' 1 39 ++ 0#1) := by
        dsimp only [capture]
        rw [req,yes]
        rfl
      rw [addr]
      exact canceled a k yes
    rw [hold,if_neg yes]
    obtain ⟨v,loc,_,response,good⟩ := window h n
    obtain ⟨_,_,_,wb,xv,mv⟩ := motion q i (reachable h n).1 (stable h n)
    have no : i.redirect ≠ 1 := by
      rw [(priority q i (d.side n)).1,wb] at yes
      simpa using yes
    have nx : (tick q i).next.x.valid ≠ 1 := x
    have nm : (tick q i).next.m.valid ≠ 1 := m
    rw [xv] at nx
    rw [mv,if_neg no] at nm
    by_cases live : i.valid = 1
    · have stalled : i.stall = 1 := by
        apply Decidable.byContradiction
        intro run
        rw [if_neg (not_or.mpr ⟨no,run⟩)] at nx
        exact nx live
      have stopped : (sink a k 0).ready = 0 := by
        have z : (sink a k 0).ready = ~~~i.stall := (good live).2.1
        rw [z,stalled]
        rfl
      rw [if_pos (Or.inl live),show i.pc = (offered a k 0).data.pc from loc]
      exact blocked a k yes stopped (v.symm.trans live) (stored h n).1.1
    · have absent : d.resp n ≠ 1 := fun r => live (response.symm.trans r)
      have idle := gap q i (d.resp n) (stable h n)
        (redirectWire d.seed d.u d.f d.old d.resp n) no live absent nm
      rw [if_neg (not_or.mpr ⟨live,absent⟩)]
      exact missed a k _ (ih idle nm) yes (fun fire => live (v.trans fire))

theorem delivery (h : Boundary d e prog) (n : Nat) :
    delivered (pipe d n) (bus d n) (d.resp n) (debt d n) := by
  intro m x seen
  obtain ⟨v,pc,_,resp,_⟩ := window h n
  have fire : (bus d n).valid = 1 := seen.elim id (fun r => resp.symm.trans r)
  exact pc.trans (shows _ _ _ _ _ _ (outstanding h n m x) (v.symm.trans fire))

theorem close (h : Boundary d e prog) : Connected.Inputs d prog :=
  ⟨stable h,h.free,delivery h,fun n ack =>
    let code := ((window h n).2.2.2.2 ack.1).1
    ⟨code.1,code.2.1⟩,room h⟩

theorem refines (h : Boundary d e prog) (n : Nat) :
    let m : Machine := {Sequence.reset with
      pc := d.base.signExtend 64
      reg := Retirement.RocketOperands.read d.f}
    ∃ z last, run prog (count d.seed (bus d) 0 n) (setupState m) = .ok () z ∧ StateOK last z ∧
      ∀ r, Retirement.RocketOperands.read (stateAt d.seed d.u d.f d.old d.resp (n+3)).rf r =
        last.reg r :=
  Connected.refines (close h) n

end SailBridge.Advance
