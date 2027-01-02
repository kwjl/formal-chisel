import BoomFIFOText
import BoomROBText
import BoomFabricSourceLink
import BoomMemorySourceProof

/- Re-evaluate the entire first FIFO bank and all three ROB valid banks.
   The SRAM packets produced here are consumed by the existing physical
   memory transition. Controller responses use the six source updates.
   The residual graph supplies other state, combinational predecessors
   of the ROB decisions and the other shared controller operations. -/
namespace CIRCTSSA.Shell.SourceStep
open Private Private.Ports BoomSoC BoomFullTrace BoomOutputs Images
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

noncomputable def hwBank (f : Channels.Values) (v : SV.Snapshot) : BankState :=
  (FIFO.next 42938 55541 f, PrivateHW.read1 v.next, PrivateHW.read2 v.next, PrivateHW.read3 v.next,
    ROB.HW.lane0 f, ROB.HW.lane1 f, ROB.HW.lane2 f, PrivateHW.read7 v.next)

noncomputable def refBank (f : Channels.Values) (v : SV.Snapshot) : BankState :=
  (FIFO.next 23881 35068 f, PrivateFIRRTL.read1 v.next, PrivateFIRRTL.read2 v.next,
    PrivateFIRRTL.read3 v.next, ROB.FIRRTL.lane0 f, ROB.FIRRTL.lane1 f, ROB.FIRRTL.lane2 f,
    PrivateFIRRTL.read7 v.next)

-- Keep the four replaced slices abstract during rewriting. Expanding
-- actual graph evaluation while matching the tuple can exhaust memory.
theorem assemble (q : BitVec 755) (x y z : BitVec 32) (a b : Array Nat)
    (first : Array Nat → BitVec 755) (second : Array Nat → BitVec 64)
    (head tail : Array Nat → BitVec 5) (u v w : Array Nat → BitVec 32)
    (delay : Array Nat → BitVec 1)
    (e : a = b) (hq : q = first a) (hx : x = u a) (hy : y = v a) (hz : z = w a) :
    (q,second b,head b,tail b,x,y,z,delay b) =
    (first b,second b,head b,tail b,u b,v b,w b,delay b) := by
  rw [hq,hx,hy,hz,e]

theorem hwGeneric (f : Channels.Values) (a : Array Nat × Array Nat)
    (e : Next.edge PrivateHW.tile PrivateHW.rows (regs PrivateHW.tile f)
      (pins PrivateHW.tile f) = a) :
    hwBank f (SV.present PrivateHW.tile f a) =
      PrivateHW.Pins.first (SV.present PrivateHW.tile f a) := by
  have h := assemble (FIFO.next 42938 55541 f) (ROB.HW.lane0 f) (ROB.HW.lane1 f)
    (ROB.HW.lane2 f) _ a.2 (PrivateHW.read0 f) PrivateHW.read1
    PrivateHW.read2 PrivateHW.read3 PrivateHW.read4 PrivateHW.read5
    PrivateHW.read6 PrivateHW.read7 (congrArg Prod.snd e) (FIFO.native f)
    (ROB.HW.bank4 f) (ROB.HW.bank5 f) (ROB.HW.bank6 f)
  exact h.trans (PrivateHW.Pins.first_generic f a).symm

theorem hwNext (f : Channels.Values) :
    hwBank f (SV.atGraph PrivateHW.tile f) =
      PrivateHW.Pins.first (SV.atGraph PrivateHW.tile f) :=
  hwGeneric f _ (SV.next_generic PrivateHW.drivers f)

theorem refGeneric (f : Channels.Values) (a : Array Nat × Array Nat)
    (e : Next.edge PrivateFIRRTL.tile PrivateFIRRTL.rows (regs PrivateFIRRTL.tile f)
      (pins PrivateFIRRTL.tile f) = a) :
    refBank f (SV.present PrivateFIRRTL.tile f a) =
      PrivateFIRRTL.Pins.first (SV.present PrivateFIRRTL.tile f a) := by
  have h := assemble (FIFO.next 23881 35068 f) (ROB.FIRRTL.lane0 f) (ROB.FIRRTL.lane1 f)
    (ROB.FIRRTL.lane2 f) _ a.2 (PrivateFIRRTL.read0 f) PrivateFIRRTL.read1
    PrivateFIRRTL.read2 PrivateFIRRTL.read3 PrivateFIRRTL.read4 PrivateFIRRTL.read5
    PrivateFIRRTL.read6 PrivateFIRRTL.read7 (congrArg Prod.snd e) (FIFO.reference f)
    (ROB.FIRRTL.bank4 f) (ROB.FIRRTL.bank5 f) (ROB.FIRRTL.bank6 f)
  exact h.trans (PrivateFIRRTL.Pins.first_generic f a).symm

theorem refNext (f : Channels.Values) :
    refBank f (SV.atGraph PrivateFIRRTL.tile f) =
      PrivateFIRRTL.Pins.first (SV.atGraph PrivateFIRRTL.tile f) :=
  refGeneric f _ (SV.next_generic PrivateFIRRTL.drivers f)

noncomputable def hwTile (p : Program) : SV.Projection := fun m extra q i =>
  let f := PrivateHW.sources (CIRCTSSA.Deep.inputs extra q i)
  let v := Original.snapshot Status.hw p PrivateHW.tile hwControl m f
  (PrivateBridge.pack v.ports.toList, (hwBank f v, PrivateHW.Pins.supply v),
    PrivateHW.Pins.advance v, PrivateHW.Pins.feed v)

noncomputable def refTile (p : Program) : SV.Projection := fun m extra q i =>
  let f := PrivateMap.view (PrivateFIRRTL.sources (CIRCTSSA.Deep.inputs extra q i))
  let v := Original.snapshot Status.ref p PrivateFIRRTL.tile refControl m f
  (PrivateBridge.pack v.ports.toList, (refBank f v, PrivateFIRRTL.Pins.supply v),
    PrivateFIRRTL.Pins.advance v, PrivateFIRRTL.Pins.feed v)

theorem hwTileEq : hwTile normal (SV.emit PrivateHW.tile.graph) =
    PrivateHW.Pins.machine (SV.emit PrivateHW.tile.graph) := by
  funext l q i
  simp only [hwTile,PrivateHW.Pins.machine,PrivateHW.Pins.project,
    Original.snapshotEq hwChecked Status.outputsHW,SV.pinsCorrect,hwNext]

theorem refTileEq : refTile normal (SV.emit PrivateFIRRTL.tile.graph) =
    PrivateFIRRTL.Pins.machine (SV.emit PrivateFIRRTL.tile.graph) := by
  funext l q i
  simp only [refTile,PrivateFIRRTL.Pins.machine,PrivateFIRRTL.Pins.project,
    Original.snapshotEq refChecked Status.outputsRef,SV.pinsCorrect,refNext]

structure SourceFiles where
  tile : Source.Text
  channels : Channels.Text
  status : Status.Text
  queues : FIFO.Text
  rob0 : BoomSRAM.Bytes
  rob1 : BoomSRAM.Bytes
  rob2 : BoomSRAM.Bytes
  responses : BoomSRAM.Bytes

noncomputable def left : SourceFiles :=
  ⟨Source.rawHW,Channels.rawHW,Status.rawHW,FIFO.rawHW,ROB.rawHW0,ROB.rawHW1,ROB.rawHW2,
   BoomFabricSource.native⟩

noncomputable def right : SourceFiles :=
  ⟨Source.rawRef,Channels.rawRef,Status.rawRef,FIFO.rawRef,ROB.rawRef0,ROB.rawRef1,ROB.rawRef2,
   BoomFabricSource.reference⟩

noncomputable def execute (hw : Bool) (s : SourceFiles) (project : Program → SV.Projection)
    (tile : ByteArray) (extra : Nat → Nat) (q : Chip) (x : Nat → Noise) (xs : List Input) :
    Option (List BoomSoC.Sample) := do
  let p ← Source.parse s.tile
  if Original.recognized p && Original.accepts hw s.channels s.status &&
      FIFO.matchesText hw s.queues && ROB.accepts hw s.rob0 s.rob1 s.rob2 then
    let t ← SV.load tile
    let controller ← BoomFabricSource.controller s.responses
    return SV.samples (project p t extra) controller q x xs
  else none

noncomputable def native := execute true left hwTile (Wire.serialize tileHW)
noncomputable def reference := execute false right refTile (Wire.serialize tileRef)

theorem nativeEq : native = SV.native := by
  funext l q x xs
  simp only [native,execute,left,Source.hwParsed,Original.supported,Original.acceptsHW,
    FIFO.capturedHW,ROB.capturedHW,BoomFabricSource.nativeEq, Bool.and_self, if_true,
    SV.native,SV.execute,SV.loaded,tileHW,hwIdentity,bind,Option.bind,hwTileEq]

theorem referenceEq : reference = SV.reference := by
  funext r q x xs
  simp only [reference,execute,right,Source.refParsed,Original.supported,Original.acceptsRef,
    FIFO.capturedRef,ROB.capturedRef,BoomFabricSource.referenceEq, Bool.and_self, if_true,
    SV.reference,SV.execute,SV.loaded,tileRef,refIdentity,bind,Option.bind,refTileEq]

theorem trace64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    ∃ result, native l a x (i :: xs) = some result ∧ reference r b y (i :: xs) = some result := by
  rw [nativeEq,referenceEq]
  exact SV.trace64 l r a b i hi x y xs

theorem qualified64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    MemorySource.Certified ∧ BoomFabricSource.Certified ∧
    Channels.Certified ∧ Status.Certified ∧ Original.Cleared ∧
    BoomSoC.Wiring.certified ∧ BoomFabric.LinkedSources ∧
    PrivateHW.AllImages ∧ PrivateFIRRTL.AllImages ∧
    PrivateHW.attachedCommands ∧ PrivateFIRRTL.attachedCommands ∧
    ∃ result, native l a x (i :: xs) = some result ∧ reference r b y (i :: xs) = some result := by
  rw [nativeEq, referenceEq]
  exact ⟨MemorySource.checked, BoomFabricSource.checked, Channels.checked, Status.checked,
    Elision.eliminated, SV.qualified64 l r a b i hi x y xs⟩

end CIRCTSSA.Shell.SourceStep
