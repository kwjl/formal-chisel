import MemoryTrace
import Schedule
import Recovery

/-! Composition at integer/memory boundaries.
The physical register files, buffered writes and speculative samples
persist across blocks. A BOOM block can end with pending jobs, but
memory retirement requires an empty integer window. A Rocket block
starts with an empty integer pipe and can contain redirects and retries.
-/
noncomputable section
namespace SailBridge.InFlight.Interleave
open Sequence RVFI LeanRV64D Retirement Schedule
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

inductive Backend : Bool → Type
  | boom (q : Schedule.Core) (xs : List Job) : Backend true
  | rocket (f : RocketOperands.File) : Backend false

def represents (u : InFlight.Core) : {b : Bool} → Backend b → Prop
  | _, .boom q xs => Invariant q xs (view u) ∧ q.order = u.count
  | _, .rocket f => ∀ r, RocketOperands.read f r = u.regs r

structure Good {b : Bool} (u : InFlight.Core) (f : Backend b) (s : State) : Prop where
  file : represents u f
  state : StateOK (view u) s
  ram : Memory.Coherent (view u) s
  known : Initialized u s
  tags : valid u

def resume (u : InFlight.Core) (pc : Data) (read : BitVec 5 → Data) (n : Nat) :=
  {u with pc, regs := read, count := u.count + n}

theorem resume_ok {b : Bool} {u : InFlight.Core} {f : Backend b} {s : State} (g : Good u f s)
    {last : Machine} {t : State} (done : StateOK last t) (mem : last.mem = (view u).mem)
    (bytes : t.mem = s.mem) (n : Nat) (pc : Data) (read : BitVec 5 → Data)
    (p : pc = last.pc) (r : ∀ i, read i = last.reg i) (z : Backend b)
    (rep : represents (resume u pc read n) z) :
    Good (resume u pc read n) z t := by
  have eq : view (resume u pc read n) = last := by
    change Machine.mk pc read (view u).mem = last
    rw [p,funext r,← mem]
  refine ⟨rep,eq.symm ▸ done,?_,?_,g.tags⟩
  · intro k i hi x h
    rw [bytes] at h
    exact g.ram k i hi x h
  · intro k key i hi
    rw [bytes]
    exact g.known k key i hi

def boomNext (u : InFlight.Core) (z : Schedule.Core) (n : Nat) :=
  resume u z.pc (fun i => z.rf (z.committed i)) n

theorem boom {u : InFlight.Core} {q : Schedule.Core} {xs : List Job} {s : State}
    (g : Good u (.boom q xs) s) {prog : Image} {es : List (Option Event)}
    {z : Schedule.Core} {zs : List Job} (path : Schedule.Path prog q xs es z zs) :
    let n := (es.filterMap id).length
    ∃ t, run prog n s = .ok () t ∧ Good (boomNext u z n) (.boom z zs) t := by
  obtain ⟨init,ord⟩ := g.file
  obtain ⟨len,last,hist,ok⟩ := historyOf path init
  obtain ⟨_,t,ran,done,mem,bytes⟩ := hist.frame g.state
  have visible : ((es.filterMap id).map some).filterMap id = es.filterMap id := by
    rw [List.filterMap_map]
    exact List.filterMap_some
  rw [visible] at ran
  have read : ∀ r, z.rf (z.committed r) = last.reg r := fun r => ok.released_ok.2.2 r trivial
  refine ⟨t,ran,resume_ok g done mem bytes _ _ _ ok.pc read _ ?_⟩
  refine ⟨?_,len.trans (by rw [ord]; rfl)⟩
  have eq : view (boomNext u z (es.filterMap id).length) = last := by
    change Machine.mk z.pc (fun i => z.rf (z.committed i)) (view u).mem = last
    rw [ok.pc,funext read,← mem]
  exact eq.symm ▸ ok

open Reach Reach.Recovery

def rocketNext (u : InFlight.Core) (f : RocketOperands.File) (n : Nat) :=
  resume u (increment u.pc n) (RocketOperands.read f) n

theorem rocket {u : InFlight.Core} {f : RocketOperands.File} {s : State}
    (g : Good u (.rocket f) s) (seed : Pipe) (a : Stream) (old : Nat → RocketOperands.Pending)
    (resp : Nat → BitVec 1) (init : Reach.empty seed) (free : ∀ k, isolated (a k))
    {prog : Image} (n : Nat) (code : imageOK prog seed (wired seed a f old resp) 0 n u.pc) :
    let v := wired seed a f old resp
    let k := count seed v 0 n
    let out := fileAt seed v f (n+3)
    ∃ t, run prog k s = .ok () t ∧ Good (rocketNext u out k) (.rocket out) t := by
  let v := wired seed a f old resp
  obtain ⟨a0,a1,a2⟩ := startup seed v 0 init
  have prev : known seed v 0 := ⟨fun h => (a1 h).elim,fun h => (a2 h).elim⟩
  have regs (r : BitVec 5) : RocketOperands.read (fileAt seed v f 3) r = (view u).reg r := by
    rw [stutter seed v f 2 (free 2) a2,stutter seed v f 1 (free 1) a1,stutter seed v f 0 (free 0) a0]
    exact g.file r
  obtain ⟨z,last,ran,done,mem,bytes,p,rf⟩ :=
    Recovery.frame seed v f old (wiring seed a f old resp) (fun k => free k)
      prog 0 n (view u) code prev regs _ g.state
  rw [Nat.zero_add] at rf
  exact ⟨z,ran,resume_ok g done mem bytes _ _ _ p.symm rf _ (fun _ => rfl)⟩


-- Only a fresh physical register can receive a BOOM load. A store or
-- load to x0 bypasses allocation entirely.
def replaceAt (q : Schedule.Core) (tag : Cell) (e : Event) (pc : Data) : Schedule.Core :=
  let z := BoomReach.replace ⟨q.committed,tag,q.rf⟩ e.rd e.value
  ⟨z.map,z.rf,pc,q.order+1⟩

inductive Delivery (u : InFlight.Core) (e : Event) : {b : Bool} → Backend b → Backend b → Prop
  | load (q : Schedule.Core) (tag : Cell) (nz : e.rd ≠ 0) (free : fresh q.committed tag) :
    Delivery u e (.boom q []) (.boom (replaceAt q tag e (after u e).pc) [])
  | skip (q : Schedule.Core) (zero : e.rd = 0) :
    Delivery u e (.boom q []) (.boom {q with pc := (after u e).pc, order := q.order+1} [])
  | rocket (f : RocketOperands.File) :
    Delivery u e (.rocket f)
      (.rocket (RocketOperands.store f (BitVec.ofBool (e.rd != 0)) (~~~e.rd) e.value))

theorem delivered {b : Bool} {u : InFlight.Core} {e : Event} {f z : Backend b}
    (rep : represents u f) (d : Delivery u e f z) : represents (after u e) z := by
  cases d with
  | load q tag _ free =>
    obtain ⟨ok,ord⟩ := rep
    have aligned : BoomReach.Aligned ⟨q.committed,tag,q.rf⟩ (view u) :=
      ⟨fun r => ⟨ok.released_ok.1 r,ok.released_ok.2.2 r trivial⟩,ok.released_ok.2.1,free.2,free.1⟩
    have swap := (BoomReach.swap aligned e.rd e.value).2
    exact ⟨⟨rfl,⟨fun r => (swap.rep r).1,swap.distinct,fun r _ => (swap.rep r).2⟩,
      by simp [safe],trivial⟩,congrArg Nat.succ ord⟩
  | skip q zero =>
    obtain ⟨ok,ord⟩ := rep
    refine ⟨⟨rfl,⟨ok.released_ok.1,ok.released_ok.2.1,?_⟩,by simp [safe],trivial⟩,congrArg Nat.succ ord⟩
    intro r _
    change q.rf (q.committed r) = if r ≠ 0 ∧ e.rd = r then e.value else (view u).reg r
    rw [if_neg (fun h => h.1 (h.2.symm.trans zero))]
    exact ok.released_ok.2.2 r trivial
  | rocket f =>
    intro r
    rw [RocketOperands.written,rep r]
    rfl

theorem silence {b : Bool} {u v : InFlight.Core} {f : Backend b} {s : State}
    (g : Good u f s) (h : Quiet u v) : Good v f s := by
  obtain ⟨same,live,keys,orders⟩ := InFlight.quiet g.tags h
  refine ⟨?_,same.symm ▸ g.state,same.symm ▸ g.ram,?_,live⟩
  · cases f with
    | boom =>
      obtain ⟨inv,ord⟩ := g.file
      exact ⟨same.symm ▸ inv,ord.trans orders.symm⟩
    | rocket =>
      intro r
      exact (g.file r).trans (congrArg (fun m => m.reg r) same.symm)
  · unfold Initialized
    rw [keys]
    exact g.known

-- Only the memory alternatives of Emit can enter this transition.
-- Decoding a memory word does not require the entire image to use
-- the smaller Sequence integer subset.
theorem memory {b : Bool} {u : InFlight.Core} {f z : Backend b} {s : State}
    (g : Good u f s) {prog : Image} {e : Event} (emit : Emit b u e)
    (op : decode e.insn = .ld ∨ decode e.insn = .st) (dec : Decoded e.insn)
    (fetch : lookup prog u.pc = some e.insn) (write : Delivery u e f z)
    (flat : Flat (view u) s e) :
    ∃ t, run prog 1 s = .ok () t ∧ Good (after u e) z t := by
  obtain ⟨_,legal,access⟩ := output emit g.tags
  obtain ⟨t,staged,coherent,keep,wrote⟩ :=
    Memory.preserve g.state g.ram legal (access s g.state g.known flat)
  have same : action e (decode e.insn) = withALU (fun _ _ _ _ => 0) e (decode e.insn) := by
    rcases op with h|h <;> rw [h] <;> rfl
  have hd := Sequence.retireDecoded dec same g.state fetch legal staged
  have st := hd.after
  rw [← projected] at st coherent
  refine ⟨_,?_,delivered g.file write,st,coherent,?_,preserved u e g.tags⟩
  · rw [run, bind_ok hd.executed]; rfl
  · intro k member
    rcases member with old|⟨we,rfl⟩
    · exact keep _ (g.known _ old)
    · exact wrote we

theorem run_add (prog : Image) (n m : Nat) :
    run prog (n+m) = (run prog n >>= fun _ => run prog m) := by
  induction n with
  | zero => rw [Nat.zero_add,run,pure_bind]
  | succ n ih => simp only [Nat.succ_add,run,ih,bind_assoc]

end SailBridge.InFlight.Interleave
