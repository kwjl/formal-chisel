import RVWMOBuffer
import Competing

/-! A global-order witness for the two BOOM harts. Observation and order
selection use independent streams. The sorting key never reads load data. -/
namespace SailBridge.Litmus
open RVWMO
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

structure CPU where
  rank : Nat := 0
  clock : Nat := 0
  rev : List Op := []
  exit : Bool := false
  regs : Nat → Nat := fun _ => 0

-- All three RAM instructions in this program have a zero offset.
def baseReg (a : Nat) : Nat := if a == Competing.main then 5 else 6

def encoding (e : Op) : BitVec 32 :=
  if e.store then
    if e.addr.toNat == Competing.main then 0x00b2a023 else 0x00b32023
  else
    if e.addr.toNat == Competing.main then 0x0002a583 else 0x00032583

-- Keep retirement rank gaps between memory instructions. Reject an
-- unexpected opcode, address, width or MMIO access instead of hiding it.
def tick (hart : Nat) (q : CPU) (row : String) : Option CPU := do
  let [t,r,pc,insn,rd,data,ld,st,addr,sz,w] ← (row.splitOn " ").mapM String.toNat? | none
  guard (q.rank == r && q.clock ≤ t && t ≤ 1067 && t ≥ 25 && pc % 4 == 0 &&
    data < 2^64 && w < 2^64 && rd < 32)
  let file := fun i => if rd != 0 && rd == i then data else q.regs i
  let next := { q with rank := r+1, clock := t, regs := file }
  if ld == 0 && st == 0 then
    guard (addr == 0 && sz == 0 && w == 0 &&
      [0x00100293,0x01f29293,0x00028067,0xf1402573,0x00002297,0xffc28293,0x00001337,
       0x00628333,0x020006b7,0xfea59ee3,0x00158593,0x0330000f,0x00250513,0x13,0x6f].contains insn)
    return next
  guard (sz == 2 && !q.exit)
  if addr == 0x02000000 then
    guard (hart == 0 && insn == 0x00b6a023 && ld == 0 && st == 1 && rd == 0 &&
      w == 8 && q.regs 13 == addr && q.regs 11 == w)
    return { next with exit := true }
  guard (q.regs (baseReg addr) == addr)
  if ld == 1 then
    guard (st == 0 && addr == Competing.main && rd == 11 && w == 0)
  else
    guard (ld == 0 && st == 1 && rd == 0 && data == 0 && q.regs 11 == w &&
      (addr == Competing.main || addr == Competing.aliasLine))
  let event : Op := ⟨hart,r,t,BitVec.ofNat 64 addr,2,st == 1,BitVec.ofNat 64 (if ld == 1 then data else w)⟩
  guard ((encoding event).toNat == insn)
  return { next with rev := event :: q.rev }

def cpu (h : Nat) (s : String) := (s.splitOn "\n").foldlM (tick h) ({} : CPU)

structure Release where
  hart : Nat
  clock : Nat
  addr : Nat
  data : Nat
  deriving DecidableEq, Repr

-- Reuse the checked C burst counters. Emit the first beat of each
-- watched line, the only sector addressed by the retired words.
def publication (state : Competing.Ledger × List Release) (row : String) :
    Option (Competing.Ledger × List Release) := do
  let (q,xs) := state
  let q' ← Competing.observe q row
  let "C" :: fields := row.splitOn " " | return (q',xs)
  let [h,a,v] ← fields.mapM String.toNat? | none
  let n := if a == Competing.main then q.primary else q.aliases
  if n % 4 != 0 then return (q',xs)
  return (q', ⟨h,q.clock,a,v⟩ :: xs)

def releases (s : String) : Option (List Release) := do
  let (_,rev) ← (s.splitOn "\n").foldlM publication ({},[])
  return rev.reverse

def belongs (e : Op) (r : Release) : Bool :=
  e.store && e.hart == r.hart && e.addr.toNat == r.addr && e.clock < r.clock

def matchesStore (es : List Op) (r : Release) :=
  match (es.filter (fun e => belongs e r)).getLast? with
  | some e => e.data.toNat == r.data
  | none => false

-- Assign each turn's two stores to that hart's next primary-line
-- release. This is a witness, not a claim that all stores linearize
-- on C. A reader may observe a value before a delayed alias eviction.
def stamp (rs : List Release) (e : Op) :=
  if e.store then
    ((rs.find? fun r => r.hart == e.hart && r.addr == Competing.main &&
      e.clock < r.clock).map Release.clock).getD 0
  else e.clock

def cmp (time : Op → Nat) (a b : Op) :=
  if time a != time b then decide (time a < time b)
  else if a.hart != b.hart then decide (a.hart < b.hart)
  else decide (a.rank ≤ b.rank)

structure Evidence where
  ops : List Op
  sent : List Release

def collect (p0 p1 bus : String) : Option Evidence := do
  let l ← cpu 0 p0
  let r ← cpu 1 p1
  let rs ← releases bus
  guard (Competing.check bus && l.rank == 66 && r.rank == 54 && l.exit && !r.exit)
  return ⟨l.rev.reverse ++ r.rev.reverse,rs⟩

def globalOrder (x : Evidence) := x.ops.mergeSort (cmp (stamp x.sent))
def retirement (x : Evidence) := x.ops.mergeSort (cmp Op.clock)
def zero : RAM := fun _ => 0

def outstanding (x : Evidence) :=
  x.ops.filter fun e => e.store && !(x.sent.any (belongs e))

def word (e : Op) :=
  e.size == 2 && (e.store || RVFI.extend e.data e.size false == e.data)

def check (x : Evidence) : Bool :=
  x.ops.length == 42 && (x.ops.filter Op.store).length == 16 &&
  x.sent.length == 15 && x.sent.all (matchesStore x.ops) &&
  x.ops.all (fun e => !e.store || e.clock < stamp x.sent e) &&
  (match outstanding x with
   | [e] => e.hart == 1 && e.addr.toNat == Competing.aliasLine && e.data == 8
   | _ => false) &&
  !accept zero (retirement x) && accept zero (globalOrder x) && (globalOrder x).all word

def audit (p0 p1 bus : String) :=
  match collect p0 p1 bus with
  | some x => check x
  | none => false

theorem published {es r} (ok : matchesStore es r = true) :
    ∃ pre e, es.filter (fun op => belongs op r) = pre ++ [e] ∧
      e ∈ es ∧ e.store ∧ e.hart = r.hart ∧ e.addr.toNat = r.addr ∧ e.clock < r.clock ∧
      e.data.toNat = r.data := by
  unfold matchesStore at ok
  split at ok
  next e last =>
    have mem := List.mem_filter.mp (List.mem_of_getLast? last)
    have fields := mem.2
    simp only [belongs,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fields
    obtain ⟨pre,cut⟩ := List.getLast?_eq_some_iff.mp last
    exact ⟨pre,e,cut,mem.1,fields.1.1.1,fields.1.1.2,fields.1.2,fields.2,beq_iff_eq.mp ok⟩
  next => contradiction

def Refines (p0 p1 bus : String) : Prop :=
    ∃ x, collect p0 p1 bus = some x ∧ (globalOrder x).Perm x.ops ∧
      Witness zero (globalOrder x) ∧ (∀ era, Buffer.check era zero (globalOrder x) = true) ∧
      accept zero (retirement x) = false ∧
      (∀ r ∈ x.sent, ∃ pre e, x.ops.filter (fun op => belongs op r) = pre ++ [e] ∧
        e ∈ x.ops ∧ e.store ∧ e.hart = r.hart ∧ e.addr.toNat = r.addr ∧ e.clock < r.clock ∧
        e.data.toNat = r.data) ∧
      ∃ e, outstanding x = [e] ∧ e.hart = 1 ∧ e.addr.toNat = Competing.aliasLine ∧ e.data = 8

theorem sound {p0 p1 bus} (ok : audit p0 p1 bus = true) : Refines p0 p1 bus := by
  unfold audit at ok
  split at ok
  next x h =>
    simp only [check,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at ok
    obtain ⟨ok,_⟩ := ok
    refine ⟨x,h,List.mergeSort_perm _ _,certify ok.2,Buffer.stronger ok.2,ok.1.2,?_,?_⟩
    · intro r hr
      exact published (ok.1.1.1.1.2 _ hr)
    · have residue := ok.1.1.2
      split at residue
      next e eq =>
        simp only [Bool.and_eq_true,beq_iff_eq] at residue
        exact ⟨e,eq,residue.1.1,residue.1.2,residue.2⟩
      next => contradiction
  next => contradiction

end SailBridge.Litmus
