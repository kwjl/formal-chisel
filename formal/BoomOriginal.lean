import BoomStatus
import BoomStatusText
import BoomElision

/- Mixed source/graph semantics. The original tile port equations read
   the state ABI directly. The graph still supplies internal successor
   values (except fcStart), SRAM command nets and the shared machine. -/
namespace CIRCTSSA.Shell.Original
open Private Private.Ports BoomSoC Images
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000

def snapshot (k : Status.Locations) (p : Program) (d : Design) (c : Control)
    (m : SV.Module) (f : Nat → Nat) : SV.Snapshot :=
  { Shell.snapshot p d c m (regs d f) (pins d f) with ports := (Status.all k f).toArray }

theorem snapshotEq (ok : Checked d c) (out : ∀ f, Status.all k f = observed d f) (f : Nat → Nat) :
    snapshot k normal d c (SV.emit d.graph) f =
      SV.pinsAt (SV.emit d.graph) (regs d f) (pins d f) := by
  rw [snapshot, Shell.snapshotEq ok, SV.pinsCorrect, out]
  simp only [observed,SV.atGraph,SV.present,Array.toArray_toList]

noncomputable def hwTile (p : Program) : SV.Projection := fun m extra q i =>
  let f := PrivateHW.sources (CIRCTSSA.Deep.inputs extra q i)
  PrivateHW.Pins.project (snapshot Status.hw p PrivateHW.tile hwControl m f)

noncomputable def refTile (p : Program) : SV.Projection := fun m extra q i =>
  let f := PrivateMap.view (PrivateFIRRTL.sources (CIRCTSSA.Deep.inputs extra q i))
  PrivateFIRRTL.Pins.project (snapshot Status.ref p PrivateFIRRTL.tile refControl m f)

theorem hwTileEq :
    hwTile normal (SV.emit PrivateHW.tile.graph) =
      PrivateHW.Pins.machine (SV.emit PrivateHW.tile.graph) := by
  funext l q i
  simp only [hwTile, PrivateHW.Pins.machine, snapshotEq hwChecked Status.outputsHW]

theorem refTileEq :
    refTile normal (SV.emit PrivateFIRRTL.tile.graph) =
      PrivateFIRRTL.Pins.machine (SV.emit PrivateFIRRTL.tile.graph) := by
  funext l q i
  simp only [refTile, PrivateFIRRTL.Pins.machine, snapshotEq refChecked Status.outputsRef]

-- Only specialize the port evaluator when the parser recognizes every
-- mask, reset test and sampled input on this interface.
def recognized (p : Program) :=
  decide (p.sample = .reset ∧ p.test = .either) &&
    (List.range 58).all fun j => decide (p.output j = .zeroHigh)

theorem supported : recognized normal = true := by decide +kernel

-- Decode the selected port cones by their grammar. These bytes also gate
-- execution, so an unsupported queue or status driver has no trace.
noncomputable def accepts (hw : Bool) (ch : Channels.Text) (st : Status.Text) :=
  decide (ch.banks = BoomSRAM.lines Channels.queues Channels.ramRead ∧
    ch.fifos = BoomSRAM.lines Channels.queues (Channels.queueText hw) ∧
    ch.buffer = Channels.bufferText hw ∧
    ch.bypass = (if hw then Channels.bypassText else ("" : BoomSRAM.Bytes)) ∧
    ch.tile = Channels.tileText hw ∧ st.tile = Status.tileText hw ∧
    st.core = Status.coreText hw ∧ st.csr = Status.csrText hw ∧
    st.registers = Status.regs hw ∧ st.rob = Status.robText hw)

theorem acceptsHW : accepts true Channels.rawHW Status.rawHW = true := by
  obtain ⟨_,_,a,_,b,_,c,_,d,_,e,_⟩ := Channels.checked
  obtain ⟨_,_,f,_,g,_,h,_,i,_,j,_⟩ := Status.checked
  rw [accepts,decide_eq_true_eq]
  exact ⟨a,b,c,d,e,f,g,h,i,j⟩

theorem acceptsRef : accepts false Channels.rawRef Status.rawRef = true := by
  obtain ⟨_,_,a₀,a,_,b,_,c,_,d,_,e⟩ := Channels.checked
  obtain ⟨_,_,_,f,_,g,_,h,_,i,_,j⟩ := Status.checked
  rw [accepts,decide_eq_true_eq]
  exact ⟨a.trans a₀,b,c,d,e,f,g,h,i,j⟩

noncomputable def execute (hw : Bool) (ch : Channels.Text) (st : Status.Text)
    (src : Source.Text) (project : Program → SV.Projection)
    (tile fabric : Graph) (extra : Nat → Nat) (q : Chip) (x : Nat → Noise) (xs : List Input) :=
  (Source.parse src).bind fun p =>
    if recognized p && accepts hw ch st then
      SV.execute (project p) (Wire.serialize tile) (Wire.serialize fabric) extra q x xs
    else none

noncomputable def native := execute true Channels.rawHW Status.rawHW Source.rawHW hwTile tileHW sharedHW
noncomputable def reference := execute false Channels.rawRef Status.rawRef Source.rawRef refTile tileRef sharedRef

theorem nativeEq : native = SV.native := by
  funext l q x xs
  simp only [native, execute, Source.hwParsed, Option.bind, supported, acceptsHW, Bool.and_self, if_true, SV.native, SV.executeImage,
    tileHW, hwIdentity, hwTileEq]

theorem referenceEq : reference = SV.reference := by
  funext r q x xs
  simp only [reference, execute, Source.refParsed, Option.bind, supported, acceptsRef, Bool.and_self, if_true, SV.reference, SV.executeImage,
    tileRef, refIdentity, refTileEq]

theorem trace64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    ∃ result, native l a x (i :: xs) = some result ∧ reference r b y (i :: xs) = some result := by
  rw [nativeEq,referenceEq]
  exact SV.trace64 l r a b i hi x y xs

def Cleared : Prop :=
  ∀ (q : Elision.State) (u : Elision.Inputs), u.clear = true → ∀ xs,
    Elision.original = Elision.netlist.render ∧
    Elision.history Elision.netlist q (u :: xs) = Elision.zero :: List.replicate xs.length Elision.zero

theorem qualified64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    Channels.Certified ∧ Status.Certified ∧ Cleared ∧
    BoomSoC.Wiring.certified ∧ BoomFabric.LinkedSources ∧
    PrivateHW.AllImages ∧ PrivateFIRRTL.AllImages ∧
    PrivateHW.attachedCommands ∧ PrivateFIRRTL.attachedCommands ∧
    ∃ result, native l a x (i :: xs) = some result ∧ reference r b y (i :: xs) = some result := by
  rw [nativeEq, referenceEq]
  exact ⟨Channels.checked, Status.checked, Elision.eliminated, SV.qualified64 l r a b i hi x y xs⟩

end CIRCTSSA.Shell.Original
