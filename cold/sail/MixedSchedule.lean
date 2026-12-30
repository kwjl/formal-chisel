import Interleave

/-! Independent schedules that include speculative integer execution,
outstanding reads, deferred writes and aligned LD/SD retirements. -/
noncomputable section
namespace SailBridge.InFlight.Interleave
open Sequence RVFI LeanRV64D Retirement Reach Reach.Recovery
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

-- The log indexes only the mapping obligations. No load result or
-- post-state is supplied by the environment.
inductive Block where
  | integer (n : Nat)
  | access (m : Machine) (e : Event)

def Block.size : Block → Nat
  | .integer n => n
  | .access .. => 1

def Block.allowed (s : State) : Block → Prop
  | .integer _ => True
  | .access m e => Flat m s e

def length (xs : List Block) := (xs.map Block.size).sum

def permits (prog : Image) (s : State) : List Block → Prop
  | [] => True
  | x :: xs => x.allowed s ∧ ∀ t, run prog x.size s = .ok () t → permits prog t xs

inductive Step (prog : Image) : {b : Bool} → Core → Backend b → Block → Core → Backend b → Prop
  | silent {b u v} (f : Backend b) (h : Quiet u v) : Step prog u f (.integer 0) v f
  | jobs (u : Core) {q xs es z zs} (p : Schedule.Path prog q xs es z zs) :
    Step prog u (.boom q xs) (.integer (es.filterMap id).length)
      (boomNext u z (es.filterMap id).length) (.boom z zs)
  | cycles (u : Core) (f : RocketOperands.File) (seed : Pipe) (a : Stream)
      (old : Nat → RocketOperands.Pending) (resp : Nat → BitVec 1)
      (init : Reach.empty seed) (free : ∀ k, isolated (a k))
      (n : Nat) (code : imageOK prog seed (wired seed a f old resp) 0 n u.pc) :
    Step prog u (.rocket f) (.integer (count seed (wired seed a f old resp) 0 n))
      (rocketNext u (fileAt seed (wired seed a f old resp) f (n+3))
        (count seed (wired seed a f old resp) 0 n))
      (.rocket (fileAt seed (wired seed a f old resp) f (n+3)))
  | access {b u e} {f z : Backend b} (emit : Emit b u e)
      (op : decode e.insn = .ld ∨ decode e.insn = .st) (dec : Decoded e.insn)
      (fetch : lookup prog u.pc = some e.insn) (write : Delivery u e f z) :
    Step prog u f (.access (view u) e) (after u e) z

theorem one {prog : Image} {b : Bool} {u v : Core} {f z : Backend b} {x : Block}
    (h : Step prog u f x v z) {s : State} (g : Good u f s) (allow : x.allowed s) :
    v.count = u.count + x.size ∧ ∃ t, run prog x.size s = .ok () t ∧ Good v z t := by
  cases h with
  | silent _ h =>
    exact ⟨(InFlight.quiet g.tags h).2.2.2,s,rfl,silence g h⟩
  | jobs _ p => exact ⟨rfl,boom g p⟩
  | cycles _ _ seed a old resp init free n code =>
    exact ⟨rfl,rocket g seed a old resp init free n code⟩
  | access emit op dec fetch write => exact ⟨rfl,memory g emit op dec fetch write allow⟩

inductive Path (prog : Image) {b : Bool} :
    Core → Backend b → List Block → Core → Backend b → Prop
  | stop (u f) : Path prog u f [] u f
  | more {u f x v w xs z r} : Step prog u f x v w → Path prog v w xs z r →
    Path prog u f (x :: xs) z r

theorem refines {prog : Image} {b : Bool} {u v : Core} {f z : Backend b} {xs : List Block}
    (p : Path prog u f xs v z) {s : State} (g : Good u f s) (flat : permits prog s xs) :
    v.count = u.count + length xs ∧ ∃ t, run prog (length xs) s = .ok () t ∧ Good v z t := by
  induction p generalizing s with
  | stop => exact ⟨rfl,s,rfl,g⟩
  | @more u f x v w xs z r h _ ih =>
    rw [permits] at flat
    obtain ⟨count,t,ran,ok⟩ := one h g flat.1
    obtain ⟨next,y,rest,done⟩ := ih ok (flat.2 t ran)
    have len : length (x :: xs) = x.size + length xs := by simp [length]
    rw [len,run_add,bind_ok ran]
    exact ⟨by rw [next,count,Nat.add_assoc],y,rest,done⟩

-- Equal retirement counts suffice. The number of blocks, number of
-- clocks, speculatively sampled addresses and drain order can differ.
theorem agree {prog : Image} (m : Machine) (s : State) (ok : StateOK m s) (keys : List Key)
    (file : RocketOperands.File) (initialFile : ∀ i, RocketOperands.read file i = m.reg i)
    {u v : Core} {xs ys : List Block} {q : Schedule.Core} {jobs : List Schedule.Job}
    {r : RocketOperands.File}
    (left : Path prog (start m (· ∈ keys)) (.boom (Schedule.startCore m) []) xs u (.boom q jobs))
    (right : Path prog (start m (· ∈ keys)) (.rocket file) ys v (.rocket r))
    (lram : permits prog (Memory.seed s m keys) xs)
    (rram : permits prog (Memory.seed s m keys) ys)
    (same : u.count = v.count) :
    q.pc = v.pc ∧ (∀ i, q.rf (q.committed i) = RocketOperands.read r i) ∧
    ∀ k, u.known k ∨ v.known k → StoreBuffer.read u.q k = StoreBuffer.read v.q k := by
  obtain ⟨state,ram,full⟩ := Memory.seed_ok s m keys ok
  obtain ⟨lc,z,lrun,l⟩ := refines left
    ⟨⟨Schedule.init m,rfl⟩,state,ram,full,initial m _⟩ lram
  obtain ⟨rc,t,rrun,h⟩ := refines right ⟨initialFile,state,ram,full,initial m _⟩ rram
  rw [lc,rc] at same
  rw [Nat.add_left_cancel same] at lrun
  have eq : z = t := by
    have e := lrun.symm.trans rrun
    cases e
    rfl
  subst t
  obtain ⟨inv,_⟩ := l.file
  refine ⟨inv.pc.trans (Option.some.inj (l.state.pc.symm.trans h.state.pc)),?_,?_⟩
  · intro i
    exact (inv.released_ok.2.2 i trivial).trans
      ((Option.some.inj ((l.state.regs i).symm.trans (h.state.regs i))).trans (h.file i).symm)
  · intro k hk
    exact Memory.agree l.ram h.ram k (hk.elim (l.known k) (h.known k))

end SailBridge.InFlight.Interleave
