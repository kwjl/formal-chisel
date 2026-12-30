import Connected

/-! Derive the sequential program-counter premise in Recovery.refines.
Address delivery mentions only the oldest unconsumed request. Nothing
selects which PCs reach retirement or predicts their rank. -/
noncomputable section
namespace SailBridge.Connected
open IntegerHW RetireHW Reach Reach.Recovery Sequence Retirement.RocketOperands
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

structure Design where
  seed : Pipe
  init : cold seed
  u : Stream
  f : File
  old : Nat → Pending
  resp : Nat → Bit
  side : Nat → Side
  base : PC
  even : base.getLsbD 0 = false

def bus (d : Design) := wired d.seed d.u d.f d.old d.resp
def pipe (d : Design) := atCycle d.seed (bus d)

def debt (d : Design) : Nat → PC
  | 0 => d.base
  | n+1 => hold (pipe d n) (bus d n) (d.side n) (d.resp n) (debt d n)

def cursor (d : Design) (n : Nat) := oldest (pipe d n) (debt d n)

structure Inputs (d : Design) (prog : Image) : Prop where
  stable : ∀ n, benign (bus d n)
  free : ∀ n, isolated (d.u n)
  response : ∀ n, delivered (pipe d n) (bus d n) (d.resp n) (debt d n)
  code : ∀ n, acceptedID (pipe d n) (bus d n) →
    lookup prog ((bus d n).pc.signExtend 64) = some (bus d n).insn ∧ Mixed.legal (bus d n).insn
  range : ∀ n, (pipe d n).m.valid = 1 → (pipe d n).m.pc ≠ 0x7ffffffffe ∧
    (pipe d n).m.pc ≠ 0x7ffffffffc

variable {d : Design} {prog : Image}

theorem preserved (h : Inputs d prog) (n : Nat) : good (pipe d n) := by
  induction n with
  | zero =>
    obtain ⟨norm,x,m,w⟩ := d.init
    exact ⟨norm,fun v => (x v).elim,fun v => (m v).elim,fun v => (w v).elim⟩
  | succ n ih =>
    exact preserve _ _ ih (h.stable n) (fun ack => (h.code n ack).2)

theorem follows (h : Inputs d prog) (n : Nat) (aligned : (cursor d n).getLsbD 0 = false) :
    cursor d (n+1) = if (pipe d n).m.valid = 1 then cursor d n + 4 else cursor d n :=
  step _ _ _ (d.side n) _ (preserved h n) (h.stable n)
    (redirectWire d.seed d.u d.f d.old d.resp n) aligned (h.response n)

theorem base (d : Design) : cursor d 0 = d.base := by
  change oldest d.seed d.base = d.base
  rw [oldest,if_neg d.init.2.2.1,if_neg d.init.2.1]

theorem aligned (h : Inputs d prog) (n : Nat) : (cursor d n).getLsbD 0 = false := by
  induction n with
  | zero => rw [base]; exact d.even
  | succ n ih =>
    rw [follows h n ih]
    split
    · generalize cursor d n = pc at ih ⊢
      bv_decide
    · exact ih

theorem promote (pc : PC) (even : pc.getLsbD 0 = false)
    (safe : pc ≠ 0x7ffffffffe ∧ pc ≠ 0x7ffffffffc) :
    (pc + 4#40).signExtend 64 = pc.signExtend 64 + 4#64 := by bv_decide

theorem waiting (h : Inputs d prog) :
    (pipe d 1).m.valid ≠ 1 ∧ cursor d 2 = d.base := by
  obtain ⟨_,_,_,_,_,mv⟩ := motion _ _ (preserved h 0).1 (h.stable 0)
  have no : (pipe d 1).m.valid ≠ 1 := by
    change (tick (pipe d 0) (bus d 0)).next.m.valid ≠ 1
    rw [mv]
    split
    · decide
    · exact d.init.2.1
  refine ⟨no,?_⟩
  rw [follows h 1 (aligned h 1),if_neg no,follows h 0 (aligned h 0),if_neg (show (pipe d 0).m.valid ≠ 1 from d.init.2.2.1),base]

theorem active (h : Inputs d prog) (t : Nat) :
    (pins d.seed (bus d) (t+1)).retire = (pipe d t).m.valid := by
  obtain ⟨_,_,ret,_⟩ := motion _ _ (preserved h (t+1)).1 (h.stable (t+1))
  exact ret.trans (motion _ _ (preserved h t).1 (h.stable t)).2.1

theorem sourcePC (h : Inputs d prog) (t : Nat)
    (fire : (pins d.seed (bus d) (t+3)).retire = 1) :
    cursor d (t+2) = (bus d t).pc ∧
    (cursor d (t+3)).signExtend 64 = (cursor d (t+2)).signExtend 64 + 4 := by
  have mv := (active h (t+2)).symm.trans fire
  have atM : cursor d (t+2) = (pipe d (t+2)).m.pc := by simp [cursor,oldest,mv]
  have wb := (wbStep (pipe d (t+3)) (bus d (t+3)) fire).1
  have pc := (memStep (pipe d (t+2)) (bus d (t+2)) wb).2.2.1
  refine ⟨atM.trans (pc.symm.trans (source _ _ _ fire).2.2.1),?_⟩
  rw [follows h (t+2) (aligned h _),if_pos mv]
  exact promote _ (aligned h _) (atM.symm ▸ h.range _ mv)

theorem fetched (h : Inputs d prog) (t n : Nat) :
    imageOK prog d.seed (bus d) t n ((cursor d (t+2)).signExtend 64) := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    rw [imageOK]
    split
    · rename_i fire
      obtain ⟨pc,next⟩ := sourcePC h t fire
      obtain ⟨code,legal⟩ := h.code t (source _ _ _ fire).1
      refine ⟨by rw [pc],by rw [pc]; exact code,legal,?_⟩
      rw [← next]
      exact ih (t+1)
    · rename_i silent
      have no : (pipe d (t+2)).m.valid ≠ 1 := fun v => silent ((active h (t+2)).trans v)
      have same := follows h (t+2) (aligned h _)
      rw [if_neg no] at same
      rw [← same]
      exact ih (t+1)

theorem refines (h : Inputs d prog) (n : Nat) :
    let m : Machine := {reset with pc := d.base.signExtend 64, reg := Retirement.RocketOperands.read d.f}
    ∃ z last, run prog (count d.seed (bus d) 0 n) (setupState m) = .ok () z ∧ StateOK last z ∧
      ∀ r, Retirement.RocketOperands.read (stateAt d.seed d.u d.f d.old d.resp (n+3)).rf r =
        last.reg r := by
  have code := fetched h 0 n
  rw [(waiting h).2] at code
  have empty : Reach.empty d.seed :=
    ⟨d.init.2.1,fun m => d.init.2.2.1 m.1,d.init.2.2.2⟩
  exact Recovery.refines _ _ empty h.free _ _ _ _ _ _ code


namespace Example

-- Force a wrong-path ALU instruction to enter EX and an additional
-- arbitrary word to be offered on the misprediction edge. The previous
-- Recovery witness supplies the control facts for those observations.
def bad : Word := 0x00100113
def program : Image := 0x00108093 :: 0x00108093 :: List.replicate 1023 bad

def machine (f : File) (old : Nat → Pending) (s : Nat → Side) (poison : Word) : Design :=
  ⟨Overlap.emptyPipe, by simp [cold,Overlap.emptyPipe,normal],
    Witness.diverted bad poison, f, old, fun _ => 0, s, 0x80000000, by decide⟩

variable (f : File) (old : Nat → Pending) (s : Nat → Side) (poison : Word)

local notation "D" => machine f old s poison

theorem redirects :
    (bus D 2).redirect = 1 ∧ (bus D 2).target = 0x40000002 ∧
    (pins (D).seed (bus D) 3).retire = 1 ∧ (pins (D).seed (bus D) 4).retire ≠ 1 ∧
    (pins (D).seed (bus D) 5).retire ≠ 1 ∧ (pins (D).seed (bus D) 6).retire = 1 := by
  obtain ⟨_,_,r,t,_,a,b,c,e⟩ := Witness.redirect bad poison f old (fun _ => 0)
  exact ⟨r,t,a,b,c,e⟩

theorem clean (n : Nat) : benign (bus D n) := by
  have off (k : Nat) : (bus D k).retry = 0 := by
    change (Witness.diverted bad poison k).retry = 0
    match k with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  have replayOff : (bus D n).mreplay = 0 := by
    cases n with
    | zero => rfl
    | succ k => exact (wiring (D).seed (D).u f old (D).resp k).1.trans (Witness.replayOff _ _ (off k))
  have raw : benign {(D).u n with mreplay := 0} := by
    match n with
    | 0 | 1 | 2 | 3 | _+4 => simp [machine,benign,Reach.clear,Witness.diverted,Overlap.issue]
  dsimp only [benign,Reach.clear] at *
  rw [replayOff]
  exact raw

theorem normalAt (n : Nat) : normal (pipe D n) := by
  induction n with
  | zero => exact (D).init.1
  | succ k ih => exact (motion _ _ ih (clean f old s poison k)).1

theorem corrected : capture (pipe D 2) (bus D 2) (s 2) = 0x80000004 ∧ debt D 3 = 0x80000004 := by
  obtain ⟨r,t,_⟩ := redirects f old s poison
  have off := (motion _ _ (normalAt f old s poison 2) (clean f old s poison 2)).2.2.2.1
  obtain ⟨send,pc,_⟩ := priority (pipe D 2) (bus D 2) (s 2)
  have v := pc off r
  rw [t] at v
  rw [off,r] at send
  rw [debt,hold,if_pos (show (request (pipe D 2) (bus D 2) ((D).side 2)).1 = 1 from send)]
  exact ⟨v,v⟩

theorem memory (n : Nat) (ack : acceptedID (pipe D n) (bus D n)) :
    lookup program ((bus D n).pc.signExtend 64) = some (bus D n).insn ∧ Mixed.legal (bus D n).insn := by
  change lookup program ((Witness.diverted bad poison n).pc.signExtend 64) =
    some (Witness.diverted bad poison n).insn ∧ Mixed.legal (Witness.diverted bad poison n).insn
  match n with
  | 0 | 1 | 3 =>
    refine ⟨?_,?_⟩
    · simp only [Witness.diverted,Overlap.issue,program,lookup]
      decide
    · simp only [Mixed.legal,valid,validI,validW,Witness.diverted,Overlap.issue,bad]
      decide
  | 2 =>
    have on := (redirects f old s poison).1
    exact absurd (on.symm.trans ack.2.2.2.2.1) (by decide)
  | k+4 =>
    have off : (bus D (k+4)).valid = 0 := rfl
    exact absurd (off.symm.trans ack.1) (by decide)

theorem ready : Inputs D program := by
  refine ⟨clean f old s poison,Witness.isolatedAll bad poison,?_,memory f old s poison,?_⟩
  · intro n m x present
    match n with
    | 0 => rfl
    | 1 =>
      have empty : (pipe D 0).m.valid ≠ 1 := (D).init.2.2.1
      have no := (congrArg Prod.snd (redirectWire (D).seed (D).u f old (D).resp 0)).trans
        (Witness.noRedirect _ _ _ empty)
      have v := (motion _ _ (D).init.1 (clean f old s poison 0)).2.2.2.2.1
      change (bus D 0).redirect = 0 at no
      rw [no, if_neg (by change ¬(0#1 = 1 ∨ (0#1) = 1); decide)] at v
      exact (x v).elim
    | 2 =>
      have v := (Witness.redirect bad poison f old (fun _ => 0)).1
      exact (x v).elim
    | 3 => exact (corrected f old s poison).2.symm
    | k+4 =>
      change (0#1 = 1 ∨ 0#1 = 1) at present
      exact absurd present (by decide)
  · intro n v
    have step (k : Nat) (mv : (pipe D (k+1)).m.valid = 1) :=
      let h := normalAt f old s poison (k+1)
      exStep (pipe D k) (bus D k) ⟨mv,h.1,h.2.1,h.2.2.1⟩
    match n with
    | 0 => exact ((D).init.2.2.1 v).elim
    | 1 => exact ((D).init.2.1 (step 0 v).1).elim
    | k+2 =>
      have ex := step (k+1) v
      have id := (idStep (pipe D k) (bus D k)).2.2 ex.1
      rw [show (pipe D (k+2)).m.pc = (bus D k).pc from ex.2.2.1.trans id.2]
      change (Witness.diverted bad poison k).pc ≠ _ ∧ (Witness.diverted bad poison k).pc ≠ _
      match k with
      | 0 | 1 | 2 | 3 | _+4 =>
        simp only [Witness.diverted,Overlap.issue]
        decide

theorem two :
    let m : Machine := {reset with pc := 0x80000000, reg := Retirement.RocketOperands.read f}
    ∃ z last, run program 2 (setupState m) = .ok () z ∧ StateOK last z ∧
      ∀ r, Retirement.RocketOperands.read (stateAt (D).seed (D).u f old (D).resp 7).rf r = last.reg r := by
  obtain ⟨_,_,a,b,c,e⟩ := redirects f old s poison
  have n : count (D).seed (bus D) 0 4 = 2 := by simp only [count,if_pos a,if_neg b,if_neg c,if_pos e]
  have h := refines (ready f old s poison) 4
  dsimp only at h
  rw [n] at h
  exact h

end Example
end SailBridge.Connected
