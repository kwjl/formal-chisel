import BoomInboundText
import BoomMore
import BoomReadTrace
import BoomPipeLink
import BoomBusLink

/- Execute the clocked writers in the first eight banks, both incoming
   packets in the next bank and all sampled SRAM port registers. The
   shared step uses the AXI master and response merger together. Internal
   cones beyond the selected source writers still use normalized gates. -/
namespace CIRCTSSA.Shell.Native
open Private Private.Ports BoomSoC BoomFullTrace BoomOutputs Images
set_option maxHeartbeats 30000000
set_option maxRecDepth 68000

-- Redirect both ways the private consumers access D pins. Every SRAM
-- writer samples its inputs before applying any register changes.
noncomputable def patch (d : Design) (f : Channels.Values) (es : List PipeLink.Entry)
    (v : SV.Snapshot) : SV.Snapshot :=
  let a := PipeLink.applyAll d f es v.next
  {v with next := a, cell := fun i w => BitVec.ofNat w a[i]!}

theorem patchEq {d : Design} {rs : FabricReset.Cert.Pages} {es : List PipeLink.Entry}
    (ok : Next.Checked d rs) (h : PipeLink.Installed d rs es) (f : Channels.Values) :
    patch d f es (SV.atGraph d f) = SV.atGraph d f := by
  have eq := h f
  dsimp only at eq
  rw [SV.next_generic ok] at eq
  unfold patch
  dsimp only [SV.atGraph, SV.present]
  rw [eq]
  rfl

-- Rewrite the data words before specializing to either large graph.
theorem fields (q : BitVec 755) (x : BitVec 64) (y z : BitVec 5)
    (a b : Array Nat) (u : Array Nat → BitVec 64) (v w : Array Nat → BitVec 5)
    (i j k : BitVec 32) (start : BitVec 1)
    (e : a = b) (hx : x = u a) (hy : y = v a) (hz : z = w a) :
    (q,x,y,z,i,j,k,start) = (q,u b,v b,w b,i,j,k,start) := by
  rw [hx,hy,hz,e]

noncomputable def hwBank (f : Channels.Values) (v : SV.Snapshot) : BankState :=
  (FIFO.next 42938 55541 f, More.HW.time f, More.HW.head f, More.HW.tail f,
    ROB.HW.lane0 f, ROB.HW.lane1 f, ROB.HW.lane2 f, PrivateHW.read7 v.next)

theorem hwGeneric (f : Channels.Values) (a : Array Nat × Array Nat)
    (e : Next.edge PrivateHW.tile PrivateHW.rows (regs PrivateHW.tile f)
      (pins PrivateHW.tile f) = a) :
    hwBank f (SV.present PrivateHW.tile f a) =
      PrivateHW.Pins.first (SV.present PrivateHW.tile f a) := by
  have eq := fields (FIFO.next 42938 55541 f) (More.HW.time f) (More.HW.head f)
    (More.HW.tail f) _ a.2 PrivateHW.read1 PrivateHW.read2 PrivateHW.read3
    (ROB.HW.lane0 f) (ROB.HW.lane1 f) (ROB.HW.lane2 f) (PrivateHW.read7 a.2)
    (congrArg Prod.snd e) (More.HW.bank1 f) (More.HW.bank2 f) (More.HW.bank3 f)
  exact eq.trans (SourceStep.hwGeneric f a e)

theorem hwNext (f : Channels.Values) :
    hwBank f (SV.atGraph PrivateHW.tile f) =
      PrivateHW.Pins.first (SV.atGraph PrivateHW.tile f) :=
  hwGeneric f _ (SV.next_generic PrivateHW.drivers f)

noncomputable def hwTile (p : Program) : SV.Projection := fun m extra q i =>
  let f := PrivateHW.sources (CIRCTSSA.Deep.inputs extra q i)
  let s := Original.snapshot Status.hw p PrivateHW.tile hwControl m f
  let v := patch PrivateHW.tile f PipeLink.hw s
  (PrivateBridge.pack v.ports.toList, (hwBank f v, Inbound.HW.supply f v),
    PrivateHW.Pins.advance v, PrivateHW.Pins.feed v)

theorem hwTileEq : hwTile normal (SV.emit PrivateHW.tile.graph) =
    PrivateHW.Pins.machine (SV.emit PrivateHW.tile.graph) := by
  funext l q i
  simp only [hwTile,PrivateHW.Pins.machine,PrivateHW.Pins.project,
    Original.snapshotEq hwChecked Status.outputsHW, SV.pinsCorrect,
    patchEq PrivateHW.drivers PipeLink.nativeEq,hwNext,Inbound.HW.installed]


noncomputable def refBank (f : Channels.Values) (v : SV.Snapshot) : BankState :=
  (FIFO.next 23881 35068 f, More.FIRRTL.time f, More.FIRRTL.head f, More.FIRRTL.tail f,
    ROB.FIRRTL.lane0 f, ROB.FIRRTL.lane1 f, ROB.FIRRTL.lane2 f, PrivateFIRRTL.read7 v.next)

theorem refGeneric (f : Channels.Values) (a : Array Nat × Array Nat)
    (e : Next.edge PrivateFIRRTL.tile PrivateFIRRTL.rows (regs PrivateFIRRTL.tile f)
      (pins PrivateFIRRTL.tile f) = a) :
    refBank f (SV.present PrivateFIRRTL.tile f a) =
      PrivateFIRRTL.Pins.first (SV.present PrivateFIRRTL.tile f a) := by
  have eq := fields (FIFO.next 23881 35068 f) (More.FIRRTL.time f) (More.FIRRTL.head f)
    (More.FIRRTL.tail f) _ a.2 PrivateFIRRTL.read1 PrivateFIRRTL.read2 PrivateFIRRTL.read3
    (ROB.FIRRTL.lane0 f) (ROB.FIRRTL.lane1 f) (ROB.FIRRTL.lane2 f) (PrivateFIRRTL.read7 a.2)
    (congrArg Prod.snd e) (More.FIRRTL.bank1 f) (More.FIRRTL.bank2 f) (More.FIRRTL.bank3 f)
  exact eq.trans (SourceStep.refGeneric f a e)

theorem refNext (f : Channels.Values) :
    refBank f (SV.atGraph PrivateFIRRTL.tile f) =
      PrivateFIRRTL.Pins.first (SV.atGraph PrivateFIRRTL.tile f) :=
  refGeneric f _ (SV.next_generic PrivateFIRRTL.drivers f)

noncomputable def refTile (p : Program) : SV.Projection := fun m extra q i =>
  let f := PrivateMap.view (PrivateFIRRTL.sources (CIRCTSSA.Deep.inputs extra q i))
  let s := Original.snapshot Status.ref p PrivateFIRRTL.tile refControl m f
  let v := patch PrivateFIRRTL.tile f PipeLink.firrtl s
  (PrivateBridge.pack v.ports.toList, (refBank f v, Inbound.FIRRTL.supply f v),
    PrivateFIRRTL.Pins.advance v, PrivateFIRRTL.Pins.feed v)

theorem refTileEq : refTile normal (SV.emit PrivateFIRRTL.tile.graph) =
    PrivateFIRRTL.Pins.machine (SV.emit PrivateFIRRTL.tile.graph) := by
  funext l q i
  simp only [refTile,PrivateFIRRTL.Pins.machine,PrivateFIRRTL.Pins.project,
    Original.snapshotEq refChecked Status.outputsRef, SV.pinsCorrect,
    patchEq PrivateFIRRTL.drivers PipeLink.referenceEq,refNext,Inbound.FIRRTL.installed]

structure Files extends SourceStep.SourceFiles where
  incoming : BoomSRAM.Bytes
  writers : BoomSRAM.Bytes
  memory : BoomSRAM.Bytes

noncomputable def left : Files :=
  ⟨SourceStep.left, Inbound.rawHW, More.rawHW, BoomBus.native⟩
noncomputable def right : Files :=
  ⟨SourceStep.right, Inbound.rawRef, More.rawRef, BoomBus.reference⟩

noncomputable def execute (hw : Bool) (s : Files) (project : Program → SV.Projection)
    (tile : ByteArray) (extra : Nat → Nat) (q : Chip) (x : Nat → Noise) (xs : List Input) :
    Option (List BoomSoC.Sample) := do
  let p ← Source.parse s.tile
  if Original.recognized p && Original.accepts hw s.channels s.status &&
      FIFO.matchesText hw s.queues && ROB.accepts hw s.rob0 s.rob1 s.rob2 &&
      More.accepts hw s.writers && decide (s.incoming = Inbound.routing hw) then
    let t ← SV.load tile
    let controller ← BoomBus.controller s.memory s.responses
    return SV.samples (project p t extra) controller q x xs
  else none

noncomputable def native := execute true left hwTile (Wire.serialize tileHW)
noncomputable def reference := execute false right refTile (Wire.serialize tileRef)

theorem nativeEq : native = SV.native := by
  funext l q x xs
  simp only [native,execute,left,SourceStep.left,Source.hwParsed,Original.supported,Original.acceptsHW,
    FIFO.capturedHW,ROB.capturedHW,More.capturedHW,Inbound.capturedHW,decide_true,BoomBus.nativeEq,
    Bool.and_self,if_true,SV.native,SV.execute,SV.loaded,tileHW,hwIdentity,bind,Option.bind,hwTileEq]

theorem referenceEq : reference = SV.reference := by
  funext r q x xs
  simp only [reference,execute,right,SourceStep.right,Source.refParsed,Original.supported,Original.acceptsRef,
    FIFO.capturedRef,ROB.capturedRef,More.capturedRef,Inbound.capturedRef,decide_true,BoomBus.referenceEq,
    Bool.and_self,if_true,SV.reference,SV.execute,SV.loaded,tileRef,refIdentity,bind,Option.bind,refTileEq]

theorem trace64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    ∃ result, native l a x (i :: xs) = some result ∧ reference r b y (i :: xs) = some result := by
  rw [nativeEq,referenceEq]
  exact SV.trace64 l r a b i hi x y xs

theorem qualified64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    MemorySource.ReadSV.Certified ∧ PipeLink.Certified ∧ BoomBus.Certified ∧
    MemorySource.Certified ∧ BoomFabricSource.Certified ∧
    Channels.Certified ∧ Status.Certified ∧ Original.Cleared ∧
    BoomSoC.Wiring.certified ∧ BoomFabric.LinkedSources ∧
    PrivateHW.AllImages ∧ PrivateFIRRTL.AllImages ∧
    PrivateHW.attachedCommands ∧ PrivateFIRRTL.attachedCommands ∧
    ∃ result, native l a x (i :: xs) = some result ∧ reference r b y (i :: xs) = some result := by
  rw [nativeEq,referenceEq]
  exact ⟨MemorySource.ReadSV.checked, PipeLink.checked, BoomBus.checked, MemorySource.checked,
    BoomFabricSource.checked, Channels.checked, Status.checked, Elision.eliminated,
    SV.qualified64 l r a b i hi x y xs⟩

end CIRCTSSA.Shell.Native
