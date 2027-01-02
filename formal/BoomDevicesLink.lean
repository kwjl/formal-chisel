import BoomDevicesControl
namespace BoomDevices
open CIRCTSSA BoomFabric BoomFabric.SourceGraph
open BoomFabricSource (Live)
open BoomSRAM (Bytes)
open Gate
set_option maxHeartbeats 18000000
set_option maxRecDepth 25000
set_option exponentiation.threshold 1024

-- The platform's tag lookup samples the graph's lines_ext_R0_data
-- and shifted present word. The update addresses, memory handshake,
-- refill collision, masks and reset are part of this writer.
def tagMatch := both (bits 1 0 (pin 31398))
  (op .eq 1 18 (bits 18 128 (pin 31402)) (bits 18 14 (pin 31367)))
def invalidating :=
  let ram := hit 4 (bits 4 28 (pin 31367)) 8
  let wr := any 16 (pin 31392)
  let req := both (both (pin 31318) ram) (either wr (inv tagMatch))
  both (both req (pin 31414)) wr
def refill :=
  let same := op .eq 1 28 (bits 28 4 (pin 31257)) (bits 28 4 (pin 31367))
  both (pin 31285) (inv (both invalidating same))
def oneHot (i : Nat) := op .shl 1024 0 (lit 1024 1)
  (op .cat 1024 10 (lit 1014 0) (bits 10 4 (pin i)))
def retain := fill 1024 (inv (both invalidating tagMatch))
def clearMask := op .xor 1024 0 (oneHot 31367) (lit 1024 (2^1024-1))
def presentD :=
  let set := op .band 1024 0 (fill 1024 refill) (oneHot 31257)
  let keep := op .bor 1024 0 retain clearMask
  sel 1024 go (op .bor 1024 0 set (op .band 1024 0 keep (pin 1259))) (lit 1024 0)

def present (v : Array Nat) : Nat :=
  let a := retain.eval v
  let b := a ||| clearMask.eval v
  if reset (pins v) then 0 else if refill.eval v != 0 then
    (b &&& v[1259]!) ||| (oneHot 31257).eval v
  else (a ||| b) &&& v[1259]!

variable {v : Array Nat}

theorem presentEq (ok : Live v) : v[driver 1224]! = present v := by
  have b : refill.eval v = 0 ∨ refill.eval v = 1 := by
    rw [← sound ok 31422 refill (by decide +kernel)]
    exact BoomFabricSource.bit ok 31422 (by decide +kernel) (by decide)
  have n : (oneHot 31257).eval v < 2^1024 := by
    rw [← sound ok 86645 (oneHot 31257) (by decide +kernel)]
    exact ok.bound _ _ (by decide +kernel) (by decide)
  have mask (x : Nat) :
      (2^1024-1) &&& (oneHot 31257).eval v ||| x = x ||| (oneHot 31257).eval v := by
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt n,Nat.or_comm]
  rw [sound ok _ presentD (by decide +kernel)]
  simp only [presentD,selEq,goEq ok,BoomBus.mux,present]
  change (if !reset (pins v) then
    ((refill.eval v * ((2^1024-1)/(2^1-1))) &&& (oneHot 31257).eval v) |||
      ((retain.eval v ||| clearMask.eval v) &&& v[1259]!) else 0) = _
  rw [← Nat.or_assoc, Nat.or_self]
  cases reset (pins v) <;> rcases b with b|b <;> rw [b] <;>
    simp only [Bool.not_false,Bool.not_true, Bool.false_eq_true, if_false, if_true,
     Nat.zero_mul,Nat.one_mul,Nat.zero_and,Nat.zero_or,Nat.div_one, Nat.pow_one,
     beq_self_eq_true, bne_self_eq_false]
  exact mask _

-- Reference SV uses a replicated mask instead of a conditional.
-- Both read the old present word before any edge updates.
def referencePresent (v : Array Nat) : Nat :=
  if reset (pins v) then 0 else
    ((refill.eval v * (2^1024-1)) &&& (oneHot 31257).eval v) |||
      ((retain.eval v ||| clearMask.eval v) &&& v[1259]!)

theorem referencePresentEq (ok : Live v) : v[driver 1224]! = referencePresent v := by
  rw [sound ok _ presentD (by decide +kernel)]
  simp only [presentD,selEq,goEq ok,BoomBus.mux,referencePresent]
  cases reset (pins v) <;> rfl

def writer (hw : Bool) := if hw then present else referencePresent

theorem writerEq (hw : Bool) (ok : Live v) : v[driver 1224]! = writer hw v := by
  cases hw
  · exact referencePresentEq ok
  · exact presentEq ok

def put (s : Array Nat) (j : Nat) (p : Nat × Nat) :=
  (s.setIfInBounds j p.1).setIfInBounds (j+1) p.2
def saveContext (v : Array Nat) (s : Array Nat) (c : Nat) :=
  let j := contextSlot c
  put s j (contextNext (pins v) c (old v j) (old v (j+1)))
def saveHart (v : Array Nat) (s : Array Nat) (i : Nat) :=
  let j := hartSlot i
  put s j (hartNext (pins v) i (old v j) (old v (j+1)))
def install (hw : Bool) (s : Array Nat) (v : Array Nat) :=
  let a := (List.range 128).foldl (saveContext v) s
  let b := (List.range 64).foldl (saveHart v) a
  let x := globals v
  let c := put b 384 (x.service,x.priority)
  let d := put c 386 (x.mtime,x.pending)
  d.setIfInBounds 1224 (writer hw v)

theorem foldEq (s : Array Nat) (n : Nat) (f : Array Nat → Nat → Array Nat)
    (h : ∀ i, i < n → f s i = s) : (List.range n).foldl f s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih (fun i hi => h i (by omega))]
    exact h n (by omega)

theorem installEq (hw : Bool) (s : Array Nat) (ok : Live v)
    (save : ∀ j, j < 1231 → s[j]! = v[driver j]!) :
    install hw s v = s := by
  have pair (j : Nat) (p : Gate × Gate) (h : checkedPair j p) :
      put s j (pairValue v p) = s := by
    simp only [checkedPair,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨bound,a⟩,b⟩ := h
    unfold put pairValue
    rw [BoomFabricSource.keep _ _ _ ((save j (by omega)).trans (sound ok _ _ a)),
        BoomFabricSource.keep _ _ _ ((save (j+1) (by omega)).trans (sound ok _ _ b))]
  have ctxs (i : Nat) (h : i < 128) : saveContext v s i = s := by
    dsimp only [saveContext]
    rw [← ctxEq ok]
    exact pair _ _ (contexts i (Nat.zero_le _) h)
  have hrs (i : Nat) (h : i < 64) : saveHart v s i = s := by
    dsimp only [saveHart]
    rw [← hartEq ok]
    exact pair _ _ (harts i (Nat.zero_le _) h)
  simp only [install,foldEq s 128 _ ctxs,foldEq s 64 _ hrs,put,
    BoomFabricSource.keep _ _ _ ((save 384 (by decide)).trans (serviceEq ok)),
    BoomFabricSource.keep _ _ _ ((save 385 (by decide)).trans (priorityDEq ok)),
    BoomFabricSource.keep _ _ _ ((save 386 (by decide)).trans (timeDEq ok)),
    BoomFabricSource.keep _ _ _ ((save 387 (by decide)).trans (pendingEq ok)),
    BoomFabricSource.keep _ _ _ ((save 1224 (by decide)).trans (writerEq hw ok))]

-- Check coverage independently of the mux proof. A repeated or skipped
-- pair cannot pass merely because the overlay agrees where it writes.
def contextAt (k : Nat) :=
  slice 0xc78b0e0bf7aedcb7684d9b15eb55a94e951a0227ce9b325ca93223c60f16243850603f7cf5e0676e9cb86ed9ab466c82b160bd72d58ad52950113a64a911a24280f9e0674e1b3464c172c54a0226488901e386fffdf7e7bf5e7c0cefdbaf4e7cb8f0dfb85edd9af569d19f365c828080 (7*k) 7
def hartAt (k : Nat) :=
  slice 0x12203bf7cf5e0676e9cb86ed9ab466c82b160bd72d58ad52950113a64a911a24280f9e0674e1b3464c172c54a0226488901e3868c1628080 (7*k) 7

def Coverage : Prop :=
  (∀ k : Fin 128, contextAt k < 128 ∧ contextSlot (contextAt k) = 2*k.val) ∧
  (∀ k : Fin 64, hartAt k < 64 ∧ hartSlot (hartAt k) = 256 + 2*k.val)
theorem coverage : Coverage := by unfold Coverage; decide +kernel

def overlay (hw : Bool) (a : Array Nat × Array Nat) (v : Array Nat) :=
  (a.1,install hw a.2 v)

theorem installed (hw : Bool) (q u : Nat → Nat) :
    let s := run (raw.graph source)
      (FabricReset.pack (raw.graph source).state q)
      (FabricReset.pack (raw.graph source).inputs u)
    overlay hw s (all raw source q u) = s := by
  intro s
  have save (j : Nat) (hj : j < 1231) :
      s.2[j]! = (all raw source q u)[driver j]! :=
    successor raw source (FabricReset.pack (raw.graph source).state q)
      (FabricReset.pack (raw.graph source).inputs u) j hj
  unfold overlay
  rw [installEq hw s.2 (BoomFabricSource.live q u) save]

def patch (hw : Bool) (base : Feedback.Shared) (g : Raw) (d : FabricReset.Cert.Source) : Feedback.Shared :=
  fun q rst u =>
    let v := all g d (fun j => q.getD j 0) (FabricReset.drive resetIndex rst u)
    overlay hw (base q rst u) v

theorem generic (hw : Bool) (g : Raw) (d : FabricReset.Cert.Source)
    (agree : ∀ q u,
      let s := run (g.graph d)
        (FabricReset.pack (g.graph d).state q) (FabricReset.pack (g.graph d).inputs u)
      overlay hw s (all g d q u) = s) :
    patch hw (Feedback.source (g.graph d)) g d = Feedback.source (g.graph d) := by
  funext q rst u
  exact agree (fun j => q.getD j 0) (FabricReset.drive resetIndex rst u)

theorem patchEq (hw : Bool) : patch hw (SV.controller (SV.emit Images.sharedHW)) raw source =
    SV.controller (SV.emit Images.sharedHW) := by
  rw [SV.controllerEq]
  exact generic hw raw source (installed hw)

-- Length selects a candidate template only. Admission requires
-- complete byte equality, including the independent writer body.
noncomputable def nativeLayout (file : Bytes) := file.size == hwPlatform.size

def layout (hw : Bool) := if hw then platform else platformRef

noncomputable def controller (devices platformFile memory response : Bytes) :
    Option Feedback.Shared := do
  if devices = render direct ∧ platformFile = layout (nativeLayout platformFile) rom then
    let bus ← BoomBus.controller memory response
    return patch (nativeLayout platformFile) bus raw source
  else none

theorem nativeEq : controller native hwPlatform BoomBus.native BoomFabricSource.native =
    some (SV.controller (SV.emit Images.sharedHW)) := by
  rw [controller, show nativeLayout hwPlatform = true by decide +kernel,
      if_pos ⟨hwBytes,hwWriter⟩, BoomBus.nativeEq]
  exact congrArg some (patchEq true)

theorem referenceEq :
    controller reference refPlatform BoomBus.reference BoomFabricSource.reference =
    some (SV.controller (SV.emit Images.sharedRef)) := by
  have eq : Images.sharedRef = Images.sharedHW := rfl
  rw [controller, show nativeLayout refPlatform = false by decide +kernel,
      if_pos ⟨refBytes,refWriter⟩, BoomBus.referenceEq, eq]
  exact congrArg some (patchEq false)

def Certified : Prop :=
  native = render direct ∧ reference = render direct ∧
  hwPlatform = platform rom ∧ refPlatform = platformRef rom ∧ Coverage ∧
  controller native hwPlatform BoomBus.native BoomFabricSource.native =
    some (SV.controller (SV.emit Images.sharedHW)) ∧
  controller reference refPlatform BoomBus.reference BoomFabricSource.reference =
    some (SV.controller (SV.emit Images.sharedRef))

theorem checked : Certified := ⟨hwBytes,refBytes,hwWriter,refWriter,coverage,nativeEq,referenceEq⟩

end BoomDevices
