import BoomDevices
namespace BoomDevices
open CIRCTSSA BoomFabric BoomFabric.SourceGraph
open BoomFabricSource (Live)
open Gate
set_option maxHeartbeats 52000000
set_option maxRecDepth 35000

def driver (j : Nat) := slot raw source j
def old (v : Array Nat) (j : Nat) := v[35+j]!
def address (a : Nat) := hit 28 (bits 28 4 (pin 31367)) (a/16)
def doWrite := both (pin 32184) (any 16 (pin 31392))
def we (i : Nat) := bits 1 i (pin 31392)
def data (w i : Nat) := bits w i (pin 32219)
def go := inv (pin 34)
def we0 := both doWrite (we 0)

-- Factor the common reset/write decoder and the two shared byte masks.
-- Each cut is checked once and substituted by the equation below.
def ctx (c : Nat) : Gate × Gate :=
  let j := contextSlot c
  let en := address (0x0c002000 + 128*c)
  let th := address (0x0c200000 + 4096*c)
  let keep := pin 32191
  let update := pin 32196
  let enabled := either (both en update) (both (inv en) update)
  let stay := both enabled (inv th)
  let send := both th enabled
  let save := both (inv keep) (either (both (inv stay) (inv send)) en)
  let set := both (both (both (inv keep) (either stay send)) en) (data 1 1)
  let held := either keep stay
  (sel 1 save set (pin (35+j)),
   sel 3 held (pin (35+(j+1))) (sel 3 (either held (inv send)) (lit 3 0) (data 3 0)))

def mask (lo : Nat) : Gate :=
  let byte := fun i => fill 8 (we (lo+i))
  (List.range 7).reverse.foldl
    (fun a i => op .cat (8*(8-i)) 8 a (byte i)) (byte 7)

def laneMask (lo : Nat) :=
  if lo = 0 then pin 35569 else if lo = 8 then pin 35617 else mask lo

def merge (x : Gate) (lo : Nat) : Gate :=
  let m := laneMask lo
  op .bor 64 0 (op .band 64 0 x (op .xor 64 0 m (lit 64 (2^64-1))))
    (op .band 64 0 (data 64 (8*lo)) m)

def hart (h : Nat) : Gate × Gate :=
  let j := hartSlot h
  let word := 4*(h%4)
  let irq := both (both (pin 32187) (address (0x02000000 + 16*(h/4)))) (we word)
  let cmp := both (pin 32187) (address (0x02004000 + 16*(h/2)))
  let enabled := either (both irq (pin 32176)) (both (inv irq) (pin 32176))
  let stay := both enabled (inv cmp)
  let send := both cmp enabled
  let save := either (both (inv stay) (inv send)) irq
  let set := both (both (either stay send) irq) (data 1 (8*word))
  let x := pin (35+j)
  (sel 64 stay x (sel 64 send (merge x (8*(h%2))) (lit 64 (2^64-1))),
   sel 1 save set (pin (35+(j+1))))

def checkedPair (j : Nat) (p : Gate × Gate) :=
  decide (j+1 < 384) && check (driver j) p.1 && check (driver (j+1)) p.2

variable {v : Array Nat}

theorem oneBit (x i : Nat) : slice x i 1 = (bit x i).toNat := by
  apply BoomBus.bistable
  unfold slice
  omega

theorem resetEq (ok : Live v) : v[34]! = (reset (pins v)).toNat :=
  BoomBus.bistable _ (BoomFabricSource.bit ok 34 (by decide +kernel) (by decide))

theorem writeEq (ok : Live v) : doWrite.eval v = (write (pins v)).toNat := by
  have b := BoomBus.bistable _ (BoomFabricSource.bit ok 32184 (by decide +kernel) (by decide))
  simp only [doWrite,both,any,Gate.eval,Bin.apply]
  rw [b,BoomBus.band]
  rfl

theorem weEq (v : Array Nat) (i : Nat) : (we i).eval v = (strobe (pins v) i).toNat :=
  oneBit _ _
theorem beatEq (v : Array Nat) (a : Nat) : (address a).eval v = (beat (pins v) a).toNat := rfl
theorem goEq (ok : Live v) : go.eval v = (!reset (pins v)).toNat := by
  simp only [go,inv,Gate.eval,Bin.apply,resetEq ok,BoomBus.inv]
theorem bothEq (v : Array Nat) (a b : Gate) :
    (both a b).eval v = a.eval v &&& b.eval v := rfl
theorem eitherEq (v : Array Nat) (a b : Gate) :
    (either a b).eval v = a.eval v ||| b.eval v := rfl
theorem invEq (v : Array Nat) (a : Gate) :
    (inv a).eval v = a.eval v ^^^ 1 := rfl
theorem selEq (v : Array Nat) (w : Nat) (a b c : Gate) :
    (sel w a b c).eval v = if a.eval v = 0 then c.eval v else b.eval v := rfl
theorem dataEq (v : Array Nat) (w i : Nat) :
    (data w i).eval v = slice (pins v .wdata) i w := rfl
theorem keepEq (ok : Live v) : (pin 32191).eval v =
    (!reset (pins v) && !(write (pins v) && strobe (pins v) 0)).toNat := by
  change v[32191]! = _
  rw [sound ok _ (both go (inv we0)) (by decide +kernel)]
  simp only [bothEq,goEq ok,invEq,we0,writeEq ok,weEq,BoomBus.band,BoomBus.inv]

theorem updateEq (ok : Live v) : (pin 32196).eval v =
    (write (pins v) && strobe (pins v) 0 && !reset (pins v)).toNat := by
  change v[32196]! = _
  rw [sound ok _ (both we0 go) (by decide +kernel)]
  simp only [bothEq,goEq ok,we0,writeEq ok,weEq,BoomBus.band]

theorem written (ok : Live v) : (pin 32187).eval v = (write (pins v)).toNat :=
  (sound ok _ doWrite (by decide +kernel)).trans (writeEq ok)

theorem released (ok : Live v) : (pin 32176).eval v = (!reset (pins v)).toNat :=
  (sound ok _ go (by decide +kernel)).trans (goEq ok)

theorem laneEq (ok : Live v) (lo : Nat) : (laneMask lo).eval v = (mask lo).eval v := by
  unfold laneMask
  split
  · subst lo; exact sound ok 35569 (mask 0) (by decide +kernel)
  · split
    · subst lo; exact sound ok 35617 (mask 8) (by decide +kernel)
    · rfl

theorem mergeEq (ok : Live v) (x : Gate) (lo : Nat) :
    (merge x lo).eval v = masked (pins v) lo (x.eval v) := by
  unfold merge masked
  simp only [Gate.eval,Bin.apply,laneEq ok]
  simp only [mask, List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.range_zero, List.foldl_cons, List.append_nil, List.nil_append, List.cons_append,
    List.foldl_nil, Gate.eval, Bin.apply, Nat.zero_mul, Nat.zero_or]
  rfl

def pairValue (v : Array Nat) (p : Gate × Gate) := (p.1.eval v,p.2.eval v)

theorem ctxEq (ok : Live v) (c : Nat) :
    pairValue v (ctx c) =
      contextNext (pins v) c (old v (contextSlot c)) (old v (contextSlot c+1)) := by
  simp only [pairValue, ctx, contextNext, bothEq, eitherEq, invEq, selEq, dataEq,
    beatEq, keepEq ok, updateEq ok, BoomBus.band, BoomBus.bor, BoomBus.inv, BoomBus.mux]
  rw [oneBit (pins v .wdata) 1]
  simp only [BoomBus.band]
  cases reset (pins v) <;> cases (write (pins v) && strobe (pins v) 0) <;>
    cases beat (pins v) (0x0c002000 + 128*c) <;>
    cases beat (pins v) (0x0c200000 + 4096*c) <;> rfl

theorem hartEq (ok : Live v) (h : Nat) :
    pairValue v (hart h) =
      hartNext (pins v) h (old v (hartSlot h)) (old v (hartSlot h+1)) := by
  simp only [pairValue, hart, hartNext, bothEq, eitherEq, invEq, selEq, dataEq, mergeEq ok,
    beatEq, written ok, released ok, weEq, BoomBus.band, BoomBus.bor, BoomBus.inv, BoomBus.mux]
  rw [oneBit (pins v .wdata) (8*(4*(h%4)))]
  simp only [BoomBus.band]
  cases reset (pins v) <;>
    cases (write (pins v) && beat (pins v) (0x02000000 + 16*(h/4)) && strobe (pins v) (4*(h%4))) <;>
    cases (write (pins v) && beat (pins v) (0x02004000 + 16*(h/2))) <;> rfl


open FabricReset.Cert (Slice splice)
def checkCtx (c : Nat) := checkedPair (contextSlot c) (ctx c)
def checkHart (i : Nat) := checkedPair (hartSlot i) (hart i)

theorem contexts0 : Slice checkCtx 0 8 := FabricReset.Cert.slice (a := 0) (n := 8) (by decide +kernel)
theorem contexts8 : Slice checkCtx 8 16 := FabricReset.Cert.slice (a := 8) (n := 8) (by decide +kernel)
theorem contexts16 : Slice checkCtx 16 24 := FabricReset.Cert.slice (a := 16) (n := 8) (by decide +kernel)
theorem contexts24 : Slice checkCtx 24 32 := FabricReset.Cert.slice (a := 24) (n := 8) (by decide +kernel)
theorem contexts32 : Slice checkCtx 32 40 := FabricReset.Cert.slice (a := 32) (n := 8) (by decide +kernel)
theorem contexts40 : Slice checkCtx 40 48 := FabricReset.Cert.slice (a := 40) (n := 8) (by decide +kernel)
theorem contexts48 : Slice checkCtx 48 56 := FabricReset.Cert.slice (a := 48) (n := 8) (by decide +kernel)
theorem contexts56 : Slice checkCtx 56 64 := FabricReset.Cert.slice (a := 56) (n := 8) (by decide +kernel)
theorem contexts64 : Slice checkCtx 64 72 := FabricReset.Cert.slice (a := 64) (n := 8) (by decide +kernel)
theorem contexts72 : Slice checkCtx 72 80 := FabricReset.Cert.slice (a := 72) (n := 8) (by decide +kernel)
theorem contexts80 : Slice checkCtx 80 88 := FabricReset.Cert.slice (a := 80) (n := 8) (by decide +kernel)
theorem contexts88 : Slice checkCtx 88 96 := FabricReset.Cert.slice (a := 88) (n := 8) (by decide +kernel)
theorem contexts96 : Slice checkCtx 96 104 := FabricReset.Cert.slice (a := 96) (n := 8) (by decide +kernel)
theorem contexts104 : Slice checkCtx 104 112 := FabricReset.Cert.slice (a := 104) (n := 8) (by decide +kernel)
theorem contexts112 : Slice checkCtx 112 120 := FabricReset.Cert.slice (a := 112) (n := 8) (by decide +kernel)
theorem contexts120 : Slice checkCtx 120 128 := FabricReset.Cert.slice (a := 120) (n := 8) (by decide +kernel)
theorem contexts : Slice checkCtx 0 128 :=
  splice contexts0 (splice contexts8 (splice contexts16 (splice contexts24 (splice contexts32 (splice contexts40 (splice contexts48 (splice contexts56 (splice contexts64 (splice contexts72 (splice contexts80 (splice contexts88 (splice contexts96 (splice contexts104 (splice contexts112 (contexts120)))))))))))))))
theorem harts0 : Slice checkHart 0 8 := FabricReset.Cert.slice (a := 0) (n := 8) (by decide +kernel)
theorem harts8 : Slice checkHart 8 16 := FabricReset.Cert.slice (a := 8) (n := 8) (by decide +kernel)
theorem harts16 : Slice checkHart 16 24 := FabricReset.Cert.slice (a := 16) (n := 8) (by decide +kernel)
theorem harts24 : Slice checkHart 24 32 := FabricReset.Cert.slice (a := 24) (n := 8) (by decide +kernel)
theorem harts32 : Slice checkHart 32 40 := FabricReset.Cert.slice (a := 32) (n := 8) (by decide +kernel)
theorem harts40 : Slice checkHart 40 48 := FabricReset.Cert.slice (a := 40) (n := 8) (by decide +kernel)
theorem harts48 : Slice checkHart 48 56 := FabricReset.Cert.slice (a := 48) (n := 8) (by decide +kernel)
theorem harts56 : Slice checkHart 56 64 := FabricReset.Cert.slice (a := 56) (n := 8) (by decide +kernel)
theorem harts : Slice checkHart 0 64 :=
  splice harts0 (splice harts8 (splice harts16 (splice harts24 (splice harts32 (splice harts40 (splice harts48 (harts56)))))))
end BoomDevices
