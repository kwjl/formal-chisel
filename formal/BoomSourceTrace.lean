import BoomSource
import SVTrace

namespace CIRCTSSA.Shell
open Private Private.Ports Private.Next
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000

def hwControl : Control := ⟨42909,55556⟩
def refControl : Control := ⟨23852,35083⟩

theorem hwChecked : Checked PrivateHW.tile hwControl := by
  constructor <;> first | rfl | decide +kernel

theorem refChecked : Checked PrivateFIRRTL.tile refControl := by
  constructor <;> first | rfl | decide +kernel

-- Execute the clock and output assignments in the source program.
-- Use only the internal nets and D inputs from the private graph. In
-- particular none of the graph's output values is passed to project.
def snapshot (p : Program) (d : Design) (c : Control) (m : SV.Module)
    (s u : Values) : SV.Snapshot :=
  let v := m.wires s u
  let next := m.next.map fun i => v[i]!
  let a := edge p d c v next
  ⟨a.1,a.2,fun i w => BitVec.ofNat w v[i]!,fun j w => BitVec.ofNat w a.2[j]!,
    fun w r e b x => Private.Queue.frame w v[r]! v[e]! v[b]! v[x]!⟩

theorem snapshotEq (ok : Checked d c) (f : Nat → Nat) :
    snapshot normal d c (SV.emit d.graph) (regs d f) (pins d f) =
      SV.pinsAt (SV.emit d.graph) (regs d f) (pins d f) := by
  have h := exactEdge ok f
  rw [← SV.correct, SV.Module.tick, SV.allWires] at h
  simp only [snapshot, SV.pinsAt, SV.Module.tick, SV.allWires]
  unfold Next.wires at h
  rw [h]

open BoomSoC

noncomputable def hwTile (p : Program) : SV.Projection := fun m extra q i =>
  let f := PrivateHW.sources (CIRCTSSA.Deep.inputs extra q i)
  PrivateHW.Pins.project (snapshot p PrivateHW.tile hwControl m
    (regs PrivateHW.tile f) (pins PrivateHW.tile f))

noncomputable def refTile (p : Program) : SV.Projection := fun m extra q i =>
  let f := PrivateMap.view (PrivateFIRRTL.sources (CIRCTSSA.Deep.inputs extra q i))
  PrivateFIRRTL.Pins.project (snapshot p PrivateFIRRTL.tile refControl m
    (regs PrivateFIRRTL.tile f) (pins PrivateFIRRTL.tile f))

theorem hwTileEq :
    hwTile normal (SV.emit PrivateHW.tile.graph) =
      PrivateHW.Pins.machine (SV.emit PrivateHW.tile.graph) := by
  funext l q i
  simp only [hwTile, PrivateHW.Pins.machine, snapshotEq hwChecked]

theorem refTileEq :
    refTile normal (SV.emit PrivateFIRRTL.tile.graph) =
      PrivateFIRRTL.Pins.machine (SV.emit PrivateFIRRTL.tile.graph) := by
  funext l q i
  simp only [refTile, PrivateFIRRTL.Pins.machine, snapshotEq refChecked]

open Images
noncomputable def execute (src : Source.Text) (project : Program → SV.Projection)
    (tile fabric : Graph) (extra : Nat → Nat) (q : Chip) (x : Nat → Noise) (xs : List Input) :=
  (Source.parse src).bind fun p =>
    SV.execute (project p) (Wire.serialize tile) (Wire.serialize fabric) extra q x xs

noncomputable def native := execute Source.rawHW hwTile tileHW sharedHW
noncomputable def reference := execute Source.rawRef refTile tileRef sharedRef

theorem nativeEq : native = SV.native := by
  funext l q x xs
  simp only [native, execute, Source.hwParsed, Option.bind, SV.native, SV.executeImage,
    tileHW, hwIdentity, hwTileEq]

theorem referenceEq : reference = SV.reference := by
  funext r q x xs
  simp only [reference, execute, Source.refParsed, Option.bind, SV.reference, SV.executeImage,
    tileRef, refIdentity, refTileEq]

theorem trace64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    ∃ result, native l a x (i :: xs) = some result ∧ reference r b y (i :: xs) = some result := by
  rw [nativeEq,referenceEq]
  exact SV.trace64 l r a b i hi x y xs

end CIRCTSSA.Shell
