import BoomDevicesBanks
namespace BoomDevices
open CIRCTSSA BoomFabric BoomFabric.SourceGraph
open BoomFabricSource (Live)
open Gate
set_option maxHeartbeats 30000000
set_option maxRecDepth 38000

-- Claim and completion are reductions over all machine and supervisor
-- contexts. Context 127 is the most significant bit.
def enabled (i : Nat) := pin (35+contextSlot i)
def base (i : Nat) := 0x0c200000 + 4096*i
def read := both (pin 32184) (inv doWrite)
def completeWord :=
  let byte := fun i => fill 8 (we i)
  let hi := op .cat 16 8 (byte 7) (byte 6)
  let mask := op .cat 32 8 (op .cat 24 8 hi (byte 5)) (byte 4)
  hit 32 (op .band 32 0 (data 32 32) mask) 1
def claim (i : Nat) :=
  both (both (both (both read (hit 32 (pin 31367) (base i+4)))
     (pin 422)) (enabled i)) (any 3 (pin 420))
def complete (i : Nat) :=
  both (both (both (both doWrite (address (base i))) (we 4)) completeWord) (enabled i)
def vector (bitAt : Nat → Gate) : Nat → Gate
  | 0 => bitAt 127
  | i+1 => op .cat (i+2) 1 (vector bitAt i) (bitAt (126 - i))
def someBit (bitAt : Nat → Gate) := any 128 (vector bitAt 127)
theorem claims : check 37948 (someBit claim) := by decide +kernel
theorem completes : check 38599 (someBit complete) := by decide +kernel


def claimed (v : Array Nat) := (vector claim 127).eval v != 0
def completed (v : Array Nat) := (vector complete 127).eval v != 0
def raised (p : Env) (service : Nat) := (p .external_irq != 0) && !(service != 0)
def timeWrite (p : Env) :=
  write p && beat p 0x0200bff0 && (slice (p .wmask) 8 8 != 0)
def priorityWrite (p : Env) :=
  write p && beat p 0x0c000000 && strobe p 4

structure Globals where
  service : Nat
  priority : Nat
  mtime : Nat
  pending : Nat

-- Textual order of the four nonblocking assignments. A claim wins
-- over both the external interrupt and a simultaneous completion.
def next (p : Env) (q : Globals) (claiming completing : Bool) : Globals :=
  if reset p then ⟨0,0,0,0⟩ else
  ⟨if claiming then 1 else if completing then 0 else q.service,
   if priorityWrite p then slice (p .wdata) 32 3 else q.priority,
   if timeWrite p then masked p 8 q.mtime else (q.mtime+1) % 2^64,
   if claiming then 0 else if raised p q.service then 1 else q.pending⟩

def regs (v : Array Nat) : Globals := ⟨v[419]!,v[420]!,v[421]!,v[422]!⟩
def globals (v : Array Nat) := next (pins v) (regs v) (claimed v) (completed v)

def tp := both (both doWrite (address 0x0200bff0)) (any 8 (bits 8 8 (pin 31392)))
def pp := both (both doWrite (address 0x0c000000)) (we 4)
def paths :=
  let a := either (both tp go) (both (inv tp) go)
  either (both pp a) (both (inv pp) a)
def take := both (pin 37048) (pin 37948)
def skip := both (inv (pin 37948)) (pin 37048)
def running := either take skip
def serviceD :=
  let done := pin 38599
  sel 1 (either (either take (inv skip)) done)
    (either take (both (both skip (inv done)) (pin 419))) (pin 419)
def priorityD :=
  sel 3 (either (both (inv take) (inv skip)) pp)
    (sel 3 (both running pp) (data 3 32) (lit 3 0)) (pin 420)
def timeD :=
  let x := pin 421
  sel 64 running (sel 64 (inv tp) (op .add 64 0 x (lit 64 1)) (merge x 8)) (lit 64 0)
def raise := both (pin 21) (inv (pin 419))
def pendingD :=
  sel 1 (either (either take (inv skip)) raise)
    (both (both (inv take) skip) raise) (pin 422)

variable {v : Array Nat}
theorem timeEq (ok : Live v) : tp.eval v = (timeWrite (pins v)).toNat := by
  simp only [tp,bothEq,beatEq,writeEq ok,any,Gate.eval,Bin.apply,BoomBus.band]
  rfl
theorem priorityEq (ok : Live v) : pp.eval v = (priorityWrite (pins v)).toNat := by
  simp only [pp,bothEq,beatEq,writeEq ok,weEq,BoomBus.band]
  rfl
theorem pathEq (ok : Live v) : v[37048]! = (!reset (pins v)).toNat := by
  rw [sound ok _ paths (by decide +kernel)]
  simp only [paths,bothEq,eitherEq,invEq,goEq ok,timeEq ok,priorityEq ok,
    BoomBus.inv,BoomBus.band,BoomBus.bor]
  cases timeWrite (pins v) <;> cases priorityWrite (pins v) <;> cases reset (pins v) <;> rfl
theorem takeEq (ok : Live v) :
    take.eval v = (!reset (pins v) && claimed v).toNat := by
  rw [take,bothEq]
  change v[37048]! &&& v[37948]! = _
  rw [pathEq ok, sound ok _ _ claims]
  exact BoomBus.band _ _
theorem skipEq (ok : Live v) :
    skip.eval v = (!claimed v && !reset (pins v)).toNat := by
  rw [skip,bothEq,invEq]
  change (v[37948]! ^^^ 1) &&& v[37048]! = _
  rw [pathEq ok, sound ok _ _ claims]
  change ((claimed v).toNat ^^^ 1) &&& _ = _
  rw [BoomBus.inv,BoomBus.band]
theorem doneEq (ok : Live v) : (pin 38599).eval v = (completed v).toNat :=
  sound ok _ _ completes
theorem raiseEq (ok : Live v) : raise.eval v = (raised (pins v) v[419]!).toNat := by
  have a := BoomBus.bistable _ (BoomFabricSource.bit ok 21 (by decide +kernel) (by decide))
  have b := BoomBus.bistable _ (BoomFabricSource.bit ok 419 (by decide +kernel) (by decide))
  change v[21]! &&& (v[419]! ^^^ 1) = _
  conv => lhs; rw [a,b,BoomBus.inv,BoomBus.band]
  rfl
theorem serviceEq (ok : Live v) : v[driver 384]! = (globals v).service := by
  rw [sound ok _ serviceD (by decide +kernel)]
  simp only [serviceD,selEq,eitherEq,bothEq,invEq,takeEq ok,skipEq ok,doneEq ok,
    BoomBus.inv,BoomBus.band,BoomBus.bor,BoomBus.mux,globals,next,regs]
  have b := BoomFabricSource.bit ok 419 (by decide +kernel) (by decide)
  simp only [Gate.eval]
  rcases b with b|b <;> rw [b] <;>
    cases reset (pins v) <;> cases claimed v <;> cases completed v <;> rfl
theorem priorityDEq (ok : Live v) : v[driver 385]! = (globals v).priority := by
  rw [sound ok _ priorityD (by decide +kernel)]
  simp only [priorityD,running,selEq,eitherEq,bothEq,invEq,takeEq ok,skipEq ok,priorityEq ok,
    BoomBus.inv,BoomBus.band,BoomBus.bor,BoomBus.mux,globals,next,regs]
  cases reset (pins v) <;> cases claimed v <;> cases priorityWrite (pins v) <;> rfl
theorem timeDEq (ok : Live v) : v[driver 386]! = (globals v).mtime := by
  rw [sound ok _ timeD (by decide +kernel)]
  simp only [timeD,running,selEq,eitherEq,bothEq,invEq,takeEq ok,skipEq ok,timeEq ok,mergeEq ok,
    BoomBus.inv,BoomBus.band,BoomBus.bor,BoomBus.mux,globals,next,regs]
  cases reset (pins v) <;> cases claimed v <;> cases timeWrite (pins v) <;> rfl
theorem pendingEq (ok : Live v) : v[driver 387]! = (globals v).pending := by
  rw [sound ok _ pendingD (by decide +kernel)]
  simp only [pendingD,selEq,eitherEq,bothEq,invEq,takeEq ok,skipEq ok,raiseEq ok,
    BoomBus.inv,BoomBus.band,BoomBus.bor,BoomBus.mux,globals,next,regs]
  cases reset (pins v) <;> cases claimed v <;> cases raised (pins v) v[419]! <;> rfl
end BoomDevices
