import Reach

/-! Decode a sampled Rocket pipeline at one rising edge and chain the
entire translated EX/MEM/WB projection across successive snapshots. -/
namespace SailBridge.ClockPipe
open Reach
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

deriving instance DecidableEq for Stage
deriving instance DecidableEq for Pipe

structure Sample where
  q : Pipe
  i : Input

def unpack (pins : List Nat) : Option Sample := do
  let [valid,xcpt,replay,mem,rocc,wx,csr,inst,data,nack,faults,
       resp,hasData,retry,tag,response,csrData,late,dst,lateData] := pins.take 20 | none
  let [xv,xi,xp,xm,xw,xc,xf,xj,mv,mi,mp,mm,mw,mc,mf,mj,mr,md,wp,flush] :=
    (pins.drop 20).take 20 | none
  let [iv,ir,irq,ii,ip,xr,xintr,mflush,mexc,mintr,mreplay,fence,rnext,fnack,
       eret,isa,stall,redirect,exRetry,trigger,target,jal,branch,taken,rvc,alu,fp] :=
    pins.drop 40 | none
  guard ([valid,xcpt,replay,mem,rocc,wx,nack,resp,hasData,retry,late,
          xv,xm,xw,xf,xj,mv,mm,mw,mf,mj,mr,flush,iv,ir,irq,xr,xintr,mflush,mexc,mintr,
          mreplay,fence,rnext,fnack,eret,stall,redirect,exRetry,trigger,jal,branch,taken,rvc].all (· < 2))
  guard ([data,response,csrData,lateData,md,alu,fp].all (· < 2^64) &&
         [xp,mp,wp,ip].all (· < 2^40) && [inst,xi,mi,ii,isa].all (· < 2^32) &&
         [csr,xc,mc].all (· < 8) && faults < 64 && tag < 128 && dst < 32 && target < 2^39)
  let b := BitVec.ofNat 1
  let c := BitVec.ofNat 3
  let u := BitVec.ofNat 32
  let pc := BitVec.ofNat 40
  let v := BitVec.ofNat 64
  let q : Pipe :=
    ⟨⟨b xv,u xi,pc xp,b xm,b xw,c xc⟩,b xf,b xj,⟨b mv,u mi,pc mp,b mm,b mw,c mc⟩,
      b mf,b mj,b mr,v md,⟨b valid,u inst,pc wp,b mem,b wx,c csr⟩,b rocc,v data,b flush,b replay,b xcpt⟩
  let i : Input := ⟨b iv,b ir,b irq,u ii,pc ip,b xr,b xintr,b mflush,b mexc,b mintr,b mreplay,b fence,
    b rnext,b fnack,b nack,b eret,u isa,b stall,b redirect,b exRetry,b trigger,BitVec.ofNat 39 target,
    b jal,b branch,b taken,b rvc,v alu,v fp,BitVec.ofNat 6 faults,b resp,b hasData,b retry,
    BitVec.ofNat 7 tag,v response,v csrData,b late,BitVec.ofNat 5 dst,v lateData⟩
  return ⟨q,i⟩

def follows (prev : Option Pipe) (s : Sample) : Bool :=
  match prev with
  | none => s.q.x.valid == 0 && s.q.m.valid == 0 && s.q.w.valid == 0
  | some q => decide (s.q = q)

def accepts (prev : Option Pipe) : List Sample → Bool
  | [] => true
  | s :: rest => follows prev s && accepts (some (tick s.q s.i).next) rest

theorem start {s : Sample} {xs : List Sample} (h : accepts none (s::xs) = true) :
    empty s.q := by
  simp only [accepts,follows,Bool.and_eq_true,beq_iff_eq] at h
  simp [empty,liveM,h.1.1.1,h.1.1.2,h.1.2]

def run (seed : Pipe) (xs : List Sample) :=
  xs.foldl (fun q s => (tick q s.i).next) seed

-- Every sampled register is obtained by iterating the RTL from the
-- first snapshot. In particular no intermediate WB state is an oracle.
theorem reachable (front : List Sample) (seed s : Sample) (rest : List Sample)
    (h : accepts none (seed :: (front ++ s :: rest)) = true) :
    s.q = run seed.q (seed::front) := by
  have aux (p : Pipe) (xs : List Sample) (ok : accepts (some p) (xs ++ s :: rest) = true) :
      s.q = run p xs := by
    induction xs generalizing p with
    | nil =>
      simp only [List.nil_append,accepts,Bool.and_eq_true,follows,decide_eq_true_eq] at ok
      exact ok.1
    | cons x xs ih =>
      simp only [List.cons_append,accepts,Bool.and_eq_true,follows,decide_eq_true_eq] at ok
      simp only [run,List.foldl_cons]
      rw [← ok.1]
      exact ih _ ok.2
  exact aux _ front (Bool.and_eq_true_iff.mp h).2

theorem decodeSource {u : Option Pipe} {a b c d : Sample} {rest : List Sample}
    (h : accepts u (a::b::c::d::rest) = true) (valid : (tick d.q d.i).retire = 1) :
    acceptedID a.q a.i ∧ d.q.w.insn = a.i.insn ∧ d.q.w.pc = a.i.pc := by
  simp only [accepts,Bool.and_eq_true,follows,decide_eq_true_eq] at h
  obtain ⟨_,bq,cq,dq,_⟩ := h
  have wb := (wbStep d.q d.i valid).1
  rw [dq] at wb
  obtain ⟨mc,wi,wp,_⟩ := memStep c.q c.i wb
  rw [cq] at mc
  obtain ⟨xb,mi,mp,_⟩ := exStep b.q b.i mc
  rw [bq] at xb
  have id := idStep a.q a.i
  obtain ⟨xi,xp⟩ := id.2.2 xb
  exact ⟨id.1.mp xb,by rw [dq,wi,cq,mi,bq,xi],by rw [dq,wp,cq,mp,bq,xp]⟩

end SailBridge.ClockPipe

namespace SailBridge.ClockPipe
open Reach

def samples (text : String) : Option (List Sample) :=
  ((text.splitOn "\n").filter (·.startsWith "C ")).mapM fun row => do
    let fields ← ((row.splitOn " ").drop 6).mapM String.toNat?
    unpack fields

def audit (text : String) : Bool :=
  match samples text with
  | some (s :: rest) => accepts none (s::rest)
  | _ => false

def Reached (text : String) :=
  ∃ s rest, samples text = some (s::rest) ∧ empty s.q ∧
    (∀ pre t post, rest = pre ++ t::post → t.q = run s.q (s::pre)) ∧
    (∀ pre a b c d post, s::rest = pre ++ a::b::c::d::post →
      (tick d.q d.i).retire = 1 →
      acceptedID a.q a.i ∧ d.q.w.insn = a.i.insn ∧ d.q.w.pc = a.i.pc)

theorem reaches (text : String) (ok : audit text = true) : Reached text := by
  unfold audit at ok
  split at ok
  · rename_i s rest recorded
    refine ⟨s,rest,recorded,start ok,?_,?_⟩
    · intro pre t post eq
      subst rest
      exact reachable _ _ _ _ ok
    · intro pre a b c d post eq valid
      rw [eq] at ok
      have drop (xs ys : List Sample) (u : Option Pipe) (h : accepts u (xs ++ ys) = true) :
          ∃ v, accepts v ys = true := by
        induction xs generalizing u with
        | nil => exact ⟨u,h⟩
        | cons z xs ih => exact ih _ (Bool.and_eq_true_iff.mp h).2
      obtain ⟨v,accepted⟩ := drop pre _ none ok
      exact decodeSource accepted valid
  · contradiction

end SailBridge.ClockPipe
