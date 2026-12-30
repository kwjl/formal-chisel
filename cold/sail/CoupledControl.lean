import AdvanceSail
import CoupledViews
import PipeRTLViews

/-! Control feedback for the integer profile. The x and m side fields
are actual Rocket registers. No schedule of their values is supplied. -/
noncomputable section
namespace SailBridge.Coupled
open IntegerHW RetireHW Reach
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

structure Flags where
  replay : Bit
  interrupt : Bit
  trap : Bit
  flush : Bit
  short : Bit
  branch : Bit
  jal : Bit
  div : Bit
  loadUse : Bit
  minterrupt : Bit
  mtrap : Bit
  mflush : Bit
  mshort : Bit
  mbranch : Bit
  mjal : Bit
  sfence : Bit

def blank : Flags := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

structure Aux where
  memCmd : BitVec 5
  ready : Bit
  divReady : Bit
  writeFlush : Bit

def retry (q : Pipe) (i : Input) (u : Aux) (s : Flags) :=
  PipeRTLViews.retry q.x.valid s.replay q.x.mem s.div s.loadUse q.w.mem i.resp u.ready u.divReady

theorem noReplay (q : Pipe) (i : Input) (u : Aux) (ok : q.x.valid = 1 → q.x.mem = 0) :
    retry q i u blank = 0 := by
  simp only [retry,PipeRTLViews.retry,blank,Bit] at *
  bv_decide

-- Select the no-debug and no-fetch-fault profile of the decode logic.
-- The memory command, div and cache availability remain unconstrained.
def update (s : Flags) (q : Pipe) (i : Input) (u : Aux) (rs1 rs2 rd : BitVec 5)
    (rvc kill wb : Bit) : Flags :=
  let (a,b,c,d,e,f,g,h,j,k,l,m,n,o,p,r) :=
    CoupledViews.controls s.replay s.interrupt s.trap s.flush s.short s.branch s.jal
      s.div s.loadUse s.minterrupt s.mtrap s.mflush s.mshort s.mbranch s.mjal s.sfence
      kill i.redirect wb i.retry q.x.valid q.x.mem q.xjump q.m.valid q.m.mem q.m.write q.m.insn
      i.valid rs2 u.memCmd 0 u.writeFlush i.insn rvc i.replay 0 0 i.interrupt i.isa rs1
      0 0 0 0 0 0 0 0 0 0 0 0 0 rd
  ⟨a,b,c,d,e,f,g,h,j,k,l,m,n,o,p,r⟩

-- A killed ID token can carry any instruction. A valid MEM or EX slot
-- must be an integer instruction. An idle slot may retain stale controls.
theorem preserve (q : Pipe) (i : Input) (u : Aux) (rs1 rs2 rd : BitVec 5)
    (rvc kill wb : Bit)
    (xm : q.x.valid = 1 → q.x.mem = 0) (mm : q.m.valid = 1 → q.m.mem = 0)
    (isa : i.isa = 0x0014112d) (off : i.interrupt = 0) (replay : i.replay = 0)
    (normal : kill ≠ 1 → Mixed.legal i.insn ∧ rvc = 0) :
    update blank q i u rs1 rs2 rd rvc kill wb = blank := by
  simp only [update,blank,CoupledViews.controls,Flags.mk.injEq,Bit,Word,Mixed.legal,
    IntegerHW.valid,validI,validW,op7,top7,minor] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

end SailBridge.Coupled
