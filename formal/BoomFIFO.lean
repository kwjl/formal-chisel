import BoomOriginal

/- Transition function for the five two-entry queues of BoomTile.buffer.
   Its only arguments are the unclocked input pins, current register bits
   and masked SRAM images. No graph wire, D input or command is passed in.
   The two A requesters can both be selected at arbitrary power-up.
   In particular the payload mux is a bitwise OR, not a priority choice. -/
namespace CIRCTSSA.Shell.FIFO
open Channels
open Private.Ports (regs pins)
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000

def high (f : Values) (i : Nat) := (bit f i).getLsbD 0

structure Arbiter where
  drive : Bool
  left : Bool
  right : Bool

def arbiter (f : Values) (base : Nat) : Arbiter :=
  let first := BitVec.ofNat 8 (f base) == 0#8
  let mask := BitVec.ofNat 2 (f (base+1))
  let a := valid f 57
  let b := valid f 73
  let unmasked := (BitVec.ofBool b ++ BitVec.ofBool a) &&& (mask ^^^ 3#2)
  let both := (0#1 ++ ((unmasked ++ BitVec.ofBool b) ||| (0#1 ++ unmasked))) ||| (mask ++ 0#2)
  let grants := (both.extractLsb' 2 2 &&& both.extractLsb' 0 2) ^^^ 3#2
  let left := high f (base+2)
  let right := high f (base+3)
  ⟨bif first then (a || b) else ((left && a) || (right && b)),
   bif first then (grants.getLsbD 0 && a) else left,
   bif first then (grants.getLsbD 1 && b) else right⟩

def mux (g : Arbiter) {n : Nat} (a b : BitVec n) :=
  (bif g.left then a else 0) ||| (bif g.right then b else 0)

def requestA (f : Values) (g : Arbiter) :=
  let x := Channels.read 190 f 57
  let y := Channels.read 188 f 73
  let field := fun i j n => mux g (x.extractLsb' i n) (y.extractLsb' j n)
  field 187 185 3 ++ field 184 182 3 ++ field 180 178 4 ++
    mux g (0#1 ++ x.extractLsb' 177 3) (4#3 ++ BitVec.ofBool (y.getLsbD 177)) ++
    field 145 145 32 ++ field 129 129 16 ++ field 1 1 128 ++
    BitVec.ofBool ((g.left && x.getLsbD 0) || (g.right && y.getLsbD 0))

def requestC (f : Values) :=
  let c := Channels.read 174 f 61
  c.extractLsb' 171 3 ++ c.extractLsb' 168 3 ++ c.extractLsb' 164 4 ++
    (0#1 ++ c.extractLsb' 161 3) ++ c.extractLsb' 129 32 ++
    c.extractLsb' 1 128 ++ BitVec.ofBool (c.getLsbD 0)

def routeB (f : Values) :=
  let source := (Channels.read 190 f 29).extractLsb' 177 4
  !source.getLsbD 3 && ready f 49

def routeD (f : Values) :=
  let source := (Channels.read 147 f 33).extractLsb' 134 4
  (!source.getLsbD 3 && ready f 53) || ((source == 8#4) && ready f 69)

structure Update where
  deq : BitVec 1
  enq : BitVec 1
  full : BitVec 1
  push : Bool
  address : BitVec 1

def advance (enabled fire : Bool) (p : BitVec 1) :=
  BitVec.ofBool (enabled && (bif fire then (p - 1#1).getLsbD 0 else p.getLsbD 0))

def update (f : Values) (enabled : Bool) (base : Nat) (offer accept : Bool) : Update :=
  let deq := bit f base
  let enq := bit f (base+1)
  let push := ready f base && offer
  let pop := accept && valid f base
  let change := BitVec.ofBool push != BitVec.ofBool pop
  ⟨advance enabled pop deq, advance enabled push enq,
    BitVec.ofBool (enabled && (bif change then push else high f (base+2))), push, enq⟩

-- fcClear invalidates physical storage. The holdoff resets pointers but
-- does not gate the SRAM port. The port uses the pre-edge enqueue pointer.
def packet (clear : Bool) (u : Update) {w : Nat} (data : BitVec w) :=
  bif clear then BitVec.ofNat (w+w) 0 else
    BitVec.setWidth (w+w) (bif u.push then data ++ u.address ++ 1#1 else BitVec.ofNat (w+2) 0)

def next (delay master : Nat) (f : Values) : BitVec 755 :=
  let clear := high f 28
  let enabled := !(top delay f) && !clear
  let g := arbiter f master
  let b := update f enabled 29 (high f 9) (routeB f)
  let d := update f enabled 33 (high f 19) (routeD f)
  let a := update f enabled 37 g.drive (high f 0)
  let c := update f enabled 41 (valid f 61) (high f 10)
  let e := update f enabled 45 (valid f 65) (high f 20)
  b.deq ++ b.enq ++ b.full ++ d.deq ++ d.enq ++ d.full ++
    a.deq ++ a.enq ++ a.full ++ packet clear a (requestA f g) ++
    c.deq ++ c.enq ++ c.full ++ packet clear c (requestC f) ++
    e.deq ++ e.enq ++ e.full ++ packet clear e (Channels.read 4 f 65)

theorem toggle (x : BitVec 1) : x - 1#1 = x + BitVec.ofBool true := by
  revert x
  decide +kernel

theorem packPush (b : Bool) : (BitVec.ofBool b).getLsbD 0 = b := by cases b <;> rfl

theorem native (f : Values) :
    next 42938 55541 f = PrivateHW.read0 f
      (CIRCTSSA.Private.Next.edge PrivateHW.tile PrivateHW.rows
        (regs PrivateHW.tile f) (pins PrivateHW.tile f)).2 := by
  rw [PrivateHW.bank0]
  simp only [next,update,advance,packet,requestA,requestC,routeB,routeD,arbiter,mux,
    Channels.read,select,ready,valid,high,top,toggle,reversed,invert,BoomOutputs.Bank0.hw,packPush]
  rfl

theorem reference (f : Values) :
    next 23881 35068 f = PrivateFIRRTL.read0 f
      (CIRCTSSA.Private.Next.edge PrivateFIRRTL.tile PrivateFIRRTL.rows
        (regs PrivateFIRRTL.tile f) (pins PrivateFIRRTL.tile f)).2 := by
  rw [PrivateFIRRTL.bank0, ← BoomOutputs.Bank0.equal]
  simp only [next,update,advance,packet,requestA,requestC,routeB,routeD,arbiter,mux,
    Channels.read,select,ready,valid,high,top,toggle,reversed,invert,BoomOutputs.Bank0.hw,packPush]
  rfl

end CIRCTSSA.Shell.FIFO
