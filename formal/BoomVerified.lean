import BoomNative
import BoomCommandHW
import BoomCommandFIRRTL
import BoomSharedWrites

/- Execute the additional private writers and SRAM commands from old
   parent nets. Compose both with the response, master, device and manager
   updates on every edge. The normalized graph still provides the nets
   at the boundary and the private writers not included in these tables. -/
namespace CIRCTSSA.Shell.Verified
open Private Private.Ports BoomSoC BoomFullTrace BoomOutputs Images
set_option maxHeartbeats 40000000
set_option maxRecDepth 68000

-- Evaluate the original expression inventory in instance order, with
-- one parent valuation per bank. No graph port IDs enter the source
-- command calculation once these parent valuations have been selected.
def samples (d : Design) (f : Nat → Nat) (bs : List Command.Bank)
    (specs : List (List Command.Spec)) :=
  List.zipWith (fun s xs => xs.map (fun x => x.sample (Command.nets d f s.env))) bs specs

theorem align (d : Design) (f : Nat → Nat) (bs : List Command.Bank) :
    samples d f bs (bs.map (fun s => s.lanes.map Command.Lane.spec)) =
    bs.map (Command.Bank.sample d f) := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    unfold samples at *
    simp only [List.map_cons, List.zipWith_cons_cons, ih, List.map_map]
    rfl

theorem nativeCommands (f : Nat → Nat) :
    samples PrivateHW.tile f Command.HW.banks (Command.inventory true) = Command.HW.ports f := by
  rw [← Command.HW.original, align, Command.HW.actual]

theorem referenceCommands (f : Nat → Nat) :
    samples PrivateFIRRTL.tile f Command.FIRRTL.banks (Command.inventory false) =
      Command.FIRRTL.ports f := by
  rw [← Command.FIRRTL.original, align, Command.FIRRTL.actual]

def Commands : Prop :=
  Command.HW.banks.length = 91 ∧ (Command.HW.banks.flatMap Command.Bank.lanes).length = 334 ∧
  Command.FIRRTL.banks.length = 91 ∧ (Command.FIRRTL.banks.flatMap Command.Bank.lanes).length = 334 ∧
  Command.HW.banks.map (fun s => s.lanes.map Command.Lane.spec) = Command.inventory true ∧
  Command.FIRRTL.banks.map (fun s => s.lanes.map Command.Lane.spec) = Command.inventory false ∧
  (∀ f, samples PrivateHW.tile f Command.HW.banks (Command.inventory true) = Command.HW.ports f) ∧
  (∀ f, samples PrivateFIRRTL.tile f Command.FIRRTL.banks (Command.inventory false) = Command.FIRRTL.ports f)

theorem commands : Commands :=
  ⟨Command.HW.count.1, Command.HW.count.2, Command.FIRRTL.count.1, Command.FIRRTL.count.2,
    Command.HW.original, Command.FIRRTL.original, nativeCommands, referenceCommands⟩

noncomputable def update (d : Design) (f : Channels.Values) (es : List Writers.Entry)
    (bs : List Command.Bank) (v : SV.Snapshot) : SV.Snapshot :=
  let a := Writers.applyAll d f es v.next
  {v with next := a, cell := (fun i w => BitVec.ofNat w a[i]!),
          raw := Command.applyAll d f bs v.raw}

theorem updateEq {d : Design} {rs : FabricReset.Cert.Pages} {es : List Writers.Entry}
    {bs : List Command.Bank} (typed : d.Checked) (ok : Next.Checked d rs)
    (h : Writers.Installed d rs es) (hs : bs.all (Command.Bank.check d) = true)
    (f : Channels.Values) :
    update d f es bs (SV.atGraph d f) = SV.atGraph d f := by
  have eq := h f
  dsimp only at eq
  rw [SV.next_generic ok] at eq
  unfold update
  dsimp only [SV.atGraph, SV.present]
  rw [eq,Command.stable typed f hs]
  rfl

noncomputable def hwTile (p : Program) : SV.Projection := fun m extra q i =>
  let f := PrivateHW.sources (CIRCTSSA.Deep.inputs extra q i)
  let s := Original.snapshot Status.hw p PrivateHW.tile hwControl m f
  let base := Native.patch PrivateHW.tile f PipeLink.hw s
  let v := update PrivateHW.tile f Writers.hw Command.HW.banks base
  (PrivateBridge.pack v.ports.toList, (Native.hwBank f v, Inbound.HW.supply f v),
    PrivateHW.Pins.advance v, PrivateHW.Pins.feed v)

theorem hwTileEq : hwTile normal (SV.emit PrivateHW.tile.graph) =
    PrivateHW.Pins.machine (SV.emit PrivateHW.tile.graph) := by
  funext l q i
  simp only [hwTile,PrivateHW.Pins.machine,PrivateHW.Pins.project,
    Original.snapshotEq hwChecked Status.outputsHW, SV.pinsCorrect,
    Native.patchEq PrivateHW.drivers PipeLink.nativeEq,
    updateEq PrivateHW.checked PrivateHW.drivers Writers.nativeEq Command.HW.checked,
    Native.hwNext,Inbound.HW.installed]

noncomputable def refTile (p : Program) : SV.Projection := fun m extra q i =>
  let f := PrivateMap.view (PrivateFIRRTL.sources (CIRCTSSA.Deep.inputs extra q i))
  let s := Original.snapshot Status.ref p PrivateFIRRTL.tile refControl m f
  let base := Native.patch PrivateFIRRTL.tile f PipeLink.firrtl s
  let v := update PrivateFIRRTL.tile f Writers.firrtl Command.FIRRTL.banks base
  (PrivateBridge.pack v.ports.toList, (Native.refBank f v, Inbound.FIRRTL.supply f v),
    PrivateFIRRTL.Pins.advance v, PrivateFIRRTL.Pins.feed v)

theorem refTileEq : refTile normal (SV.emit PrivateFIRRTL.tile.graph) =
    PrivateFIRRTL.Pins.machine (SV.emit PrivateFIRRTL.tile.graph) := by
  funext l q i
  simp only [refTile,PrivateFIRRTL.Pins.machine,PrivateFIRRTL.Pins.project,
    Original.snapshotEq refChecked Status.outputsRef, SV.pinsCorrect,
    Native.patchEq PrivateFIRRTL.drivers PipeLink.referenceEq,
    updateEq PrivateFIRRTL.checked PrivateFIRRTL.drivers Writers.referenceEq Command.FIRRTL.checked,
    Native.refNext,Inbound.FIRRTL.installed]

structure Files extends Native.Files where
  devices : BoomSRAM.Bytes
  platform : BoomSRAM.Bytes
  fabric : BoomSRAM.Bytes

noncomputable def left : Files :=
  ⟨Native.left, BoomDevices.native, BoomDevices.hwPlatform, BoomManager.native⟩
noncomputable def right : Files :=
  ⟨Native.right, BoomDevices.reference, BoomDevices.refPlatform, BoomManager.reference⟩

noncomputable def control (s : Files) :=
  BoomManager.controller s.fabric
    (BoomDevices.controller s.devices s.platform s.memory s.responses)

-- Rewrite the two byte-driven controllers before reducing Option.bind.
-- This avoids expanding the platform ROM and all manager assignments.
theorem nativeControl : control left = some (SV.controller (SV.emit Images.sharedHW)) := by
  change BoomManager.controller BoomManager.native
    (BoomDevices.controller BoomDevices.native BoomDevices.hwPlatform
      BoomBus.native BoomFabricSource.native) = _
  rw [BoomDevices.nativeEq,BoomManager.nativeEq]

theorem referenceControl : control right = some (SV.controller (SV.emit Images.sharedRef)) := by
  change BoomManager.controller BoomManager.reference
    (BoomDevices.controller BoomDevices.reference BoomDevices.refPlatform
      BoomBus.reference BoomFabricSource.reference) = _
  rw [BoomDevices.referenceEq,BoomManager.referenceEq]

noncomputable def execute (hw : Bool) (s : Files) (project : Program → SV.Projection)
    (tile : ByteArray) (extra : Nat → Nat) (q : Chip) (x : Nat → Noise) (xs : List Input) :
    Option (List BoomSoC.Sample) := do
  let p ← Source.parse s.tile
  if Original.recognized p && Original.accepts hw s.channels s.status &&
      FIFO.matchesText hw s.queues && ROB.accepts hw s.rob0 s.rob1 s.rob2 &&
      More.accepts hw s.writers && decide (s.incoming = Inbound.routing hw) then
    let t ← SV.load tile
    let controller ← control s
    return SV.samples (project p t extra) controller q x xs
  else none

noncomputable def native := execute true left hwTile (Wire.serialize tileHW)
noncomputable def reference := execute false right refTile (Wire.serialize tileRef)

theorem nativeEq : native = SV.native := by
  funext l q x xs
  unfold native execute
  rw [nativeControl]
  simp only [left,Native.left,SourceStep.left,Source.hwParsed,Original.supported,Original.acceptsHW,
    FIFO.capturedHW,ROB.capturedHW,More.capturedHW,Inbound.capturedHW,decide_true,
    Bool.and_self,if_true,SV.native,SV.execute,SV.loaded,tileHW,hwIdentity,bind,Option.bind,hwTileEq]

theorem referenceEq : reference = SV.reference := by
  funext r q x xs
  unfold reference execute
  rw [referenceControl]
  simp only [right,Native.right,SourceStep.right,Source.refParsed,Original.supported,Original.acceptsRef,
    FIFO.capturedRef,ROB.capturedRef,More.capturedRef,Inbound.capturedRef,decide_true,
    Bool.and_self,if_true,SV.reference,SV.execute,SV.loaded,tileRef,refIdentity,bind,Option.bind,refTileEq]

theorem trace64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    ∃ result, native l a x (i :: xs) = some result ∧ reference r b y (i :: xs) = some result := by
  rw [nativeEq,referenceEq]
  exact SV.trace64 l r a b i hi x y xs

theorem qualified64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    SharedWrites.Complete ∧ Commands ∧ Writers.Certified ∧ BoomManager.Certified ∧ BoomDevices.Certified ∧
    MemorySource.ReadSV.Certified ∧ PipeLink.Certified ∧ BoomBus.Certified ∧
    MemorySource.Certified ∧ BoomFabricSource.Certified ∧
    Channels.Certified ∧ Status.Certified ∧ Original.Cleared ∧
    BoomSoC.Wiring.certified ∧ BoomFabric.LinkedSources ∧
    PrivateHW.AllImages ∧ PrivateFIRRTL.AllImages ∧
    PrivateHW.attachedCommands ∧ PrivateFIRRTL.attachedCommands ∧
    ∃ result, native l a x (i :: xs) = some result ∧ reference r b y (i :: xs) = some result := by
  rw [nativeEq,referenceEq]
  exact ⟨SharedWrites.complete, commands, Writers.checked, BoomManager.checked, BoomDevices.checked,
    MemorySource.ReadSV.checked, PipeLink.checked, BoomBus.checked, MemorySource.checked,
    BoomFabricSource.checked, Channels.checked, Status.checked, Elision.eliminated,
    SV.qualified64 l r a b i hi x y xs⟩

end CIRCTSSA.Shell.Verified
