import CIRCTDeep
import SVModule
meta import Lean.Elab.Command
meta import Init

/- Project the *same* net and D-pin vectors into every consumer. The new
   projection functions can see only a Snapshot. In particular, they do
   not get a Design, a graph evaluator or even the bank inputs. The kernel
   checks the replacement against each concrete bank group below. -/
namespace CIRCTSSA.SV
open Private Private.Ports Private.Route BoomOutputs
set_option maxRecDepth 96000
set_option maxHeartbeats 90000000

structure Snapshot where
  ports : Array Nat
  next : Array Nat
  raw : Nat → (w : Nat) → BitVec w
  cell : Nat → (w : Nat) → BitVec w
  queue : (w : Nat) → Nat → Nat → Nat → Nat → BitVec (w + w)

def pinsAt (m : Module) (s u : Array Nat) : Snapshot :=
  let a := m.tick s u
  let nets := m.wires s u
  ⟨a.1, a.2, fun i w => BitVec.ofNat w nets[i]!, fun j w => BitVec.ofNat w a.2[j]!,
    fun w r e b x => Private.Queue.frame w nets[r]! nets[e]! nets[b]! nets[x]!⟩

def present (d : Design) (f : Nat → Nat) (a : Array Nat × Array Nat) : Snapshot :=
  ⟨a.1, a.2, Logic.raw d f, Logic.cell d f, Private.Queue.read d f⟩

def atGraph (d : Design) (f : Nat → Nat) : Snapshot :=
  present d f (run d.graph (regs d f) (pins d f))

theorem next_generic {d : Design} {rs : FabricReset.Cert.Pages} (h : Next.Checked d rs) (f : Nat → Nat) :
    Next.edge d rs (regs d f) (pins d f) = run d.graph (regs d f) (pins d f) :=
  Next.exact_edge h (by simp [regs, start, Design.base]) (by simp [Ports.pins, start, Design.base])

theorem pinsCorrect (d : Design) (f : Nat → Nat) :
    pinsAt (emit d.graph) (regs d f) (pins d f) = atGraph d f := by
  rw [pinsAt, correct, allWires]
  rfl

meta section
open Lean Elab Command

-- Discard the old evaluator and all its arguments. Free variables left
-- by an unrecognized consumer cause declaration checking to fail.
def project (v body : Lean.Expr) : Lean.Expr :=
  body.replace fun e =>
    if e.isAppOfArity ``Logic.cell 2 then some (mkApp (mkConst ``Snapshot.cell) v)
    else if e.isAppOfArity ``Logic.raw 2 then some (mkApp (mkConst ``Snapshot.raw) v)
    else if e.isAppOfArity ``Private.Queue.read 2 then some (mkApp (mkConst ``Snapshot.queue) v)
    else none

def makePorts (ns : Name) : CommandElabM Unit := do
  let v := mkFVar ⟨`snapshot⟩
  let ty := mkConst ``Snapshot
  let declare := fun name result (value : Lean.Expr) => do
    let fn := Name.str (Name.str ns "Pins") name
    let body := value.abstract #[v]
    if value.hasLooseBVars then throwError "unmapped input in {fn}"
    Route.define fn (mkForall `v .default ty result) (mkLambda `v .default ty body)
  let buffer ← getConstInfo (Name.str ns "read0")
  let next := mkApp (mkConst ``Snapshot.next) v
  let b := buffer.value?.get!.bindingBody!.bindingBody!.instantiate1 next
  declare "buffer" buffer.type.bindingBody!.bindingBody! (project v b)
  let mut count := 0
  for group in ["supply", "advance", "feed"] do
    let info ← getConstInfo (Name.str ns group)
    let body := info.value?.get!.bindingBody!
    let mut bankMap : NameMap Name := {}
    for n in body.getUsedConstants do
      unless n.getPrefix == ns && n.toString.startsWith (ns.toString ++ ".from") do continue
      let bank ← getConstInfo n
      let label := n.getString!
      declare label bank.type.bindingBody! (project v bank.value?.get!.bindingBody!)
      bankMap := bankMap.insert n (Name.str (Name.str ns "Pins") label)
      count := count + 1
    let out := body.replace fun e => do
      guard e.isApp
      let n ← e.appFn!.constName?
      let name ← bankMap.find? n
      return mkApp (mkConst name) v
    declare group info.type.bindingBody! out
  unless count == 180 do throwError "expected 180 deeper banks, got {count}"
end

run_cmd makePorts `PrivateHW
run_cmd makePorts `PrivateFIRRTL

end CIRCTSSA.SV

namespace PrivateHW.Pins
open CIRCTSSA CIRCTSSA.Private CIRCTSSA.Private.Ports CIRCTSSA.SV
open BoomFullTrace BoomOutputs

noncomputable def first (v : Snapshot) : BankState :=
  (buffer v, read1 v.next, read2 v.next, read3 v.next, read4 v.next,
    read5 v.next, read6 v.next, read7 v.next)

noncomputable def project (v : Snapshot) : Observation × State :=
  (PrivateBridge.pack v.ports.toList, (first v, supply v), advance v, feed v)

noncomputable def machine (m : SV.Module) (extra : Nat → Nat) : BoomFullTrace.Circuit := fun q i =>
  let c := CIRCTSSA.Deep.inputs extra q i
  let f := sources c
  project (pinsAt m (regs tile f) (pins tile f))

set_option maxRecDepth 96000
set_option maxHeartbeats 90000000

theorem first_generic (f : Nat → Nat) (a : Array Nat × Array Nat) :
    first (present tile f a) =
      (read0 f a.2, read1 a.2, read2 a.2, read3 a.2, read4 a.2, read5 a.2, read6 a.2, read7 a.2) := by
  rfl
theorem firstEq (c : Route.Context) : first (atGraph tile (sources c)) = immediate c := by
  unfold immediate
  dsimp only
  rw [next_generic drivers]
  exact first_generic _ _

theorem frame (c : Route.Context) :
    project (atGraph tile (sources c)) =
      (sample c, (immediate c, PrivateHW.supply c), PrivateHW.advance c, PrivateHW.feed c) := by
  unfold project
  rw [firstEq]
  rfl

theorem machineEq : machine (emit tile.graph) = CIRCTSSA.Deep.native := by
  funext e q i
  simp only [machine, pinsCorrect, frame]
  rfl

end PrivateHW.Pins

namespace PrivateFIRRTL.Pins
open CIRCTSSA CIRCTSSA.Private CIRCTSSA.Private.Ports CIRCTSSA.SV
open BoomFullTrace BoomOutputs

noncomputable def first (v : Snapshot) : BankState :=
  (buffer v, read1 v.next, read2 v.next, read3 v.next, read4 v.next,
    read5 v.next, read6 v.next, read7 v.next)

noncomputable def project (v : Snapshot) : Observation × State :=
  (PrivateBridge.pack v.ports.toList, (first v, supply v), advance v, feed v)

noncomputable def machine (m : SV.Module) (extra : Nat → Nat) : BoomFullTrace.Circuit := fun q i =>
  let c := CIRCTSSA.Deep.inputs extra q i
  let f := PrivateMap.view (sources c)
  project (pinsAt m (regs tile f) (pins tile f))

set_option maxRecDepth 96000
set_option maxHeartbeats 90000000

theorem first_generic (f : Nat → Nat) (a : Array Nat × Array Nat) :
    first (present tile f a) =
      (read0 f a.2, read1 a.2, read2 a.2, read3 a.2, read4 a.2, read5 a.2, read6 a.2, read7 a.2) := by
  rfl
theorem firstEq (c : Route.Context) : first (atGraph tile (PrivateMap.view (sources c))) = immediate c := by
  unfold immediate
  dsimp only
  rw [next_generic drivers]
  exact first_generic _ _

theorem frame (c : Route.Context) :
    project (atGraph tile (PrivateMap.view (sources c))) =
      (sample c, (immediate c, PrivateFIRRTL.supply c), PrivateFIRRTL.advance c, PrivateFIRRTL.feed c) := by
  unfold project
  rw [firstEq]
  rfl

theorem machineEq : machine (emit tile.graph) = CIRCTSSA.Deep.reference := by
  funext e q i
  simp only [machine, pinsCorrect, frame]
  rfl

end PrivateFIRRTL.Pins
