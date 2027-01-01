import StoreProjectedPorts
import Storefirrtl0Ports
import Storefirrtl1Ports
import Storefirrtl2Ports
import Storefirrtl3Ports
import Storefirrtl4Ports
import Storefirrtl5Ports
import Storefirrtl6Ports
import Storefirrtl7Ports
meta import Lean.Elab.Command
meta import Init

/- Bundle the independently checked concrete SRAM equalities, including
   their actual graph IDs. A missing memory or a mismatched proof prevents
   construction. Each individual theorem is also a separate audit root. -/
namespace CIRCTSSA.Deep
set_option maxRecDepth 48000
set_option maxHeartbeats 20000000
open BoomSoC

open Lean Elab Command in
run_cmd do
  for ns in [`PrivateHW,`PrivateFIRRTL] do
    let mut claim := mkConst ``True
    let mut proof := mkConst ``True.intro
    for j in [:96] do
      let n := Name.str ns ("physical" ++ toString (95-j))
      let t := (← getConstInfo n).type
      proof := mkApp4 (mkConst ``And.intro) t claim (mkConst n) proof
      claim := mkApp2 (mkConst ``And) t claim
    let n := Name.str ns "AllImages"
    Private.Route.define n (mkSort .zero) claim
    liftCoreM <| Lean.addDecl <| .thmDecl {
      name := Name.str ns "allImages", levelParams := [], type := mkConst n, value := proof }

theorem qualified64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    PrivateHW.AllImages ∧ PrivateFIRRTL.AllImages ∧
    PrivateHW.attachedCommands ∧ PrivateFIRRTL.attachedCommands ∧
    sourceTrace (native l) (BoomFabric.raw.graph BoomFabric.source) a x (i :: xs) =
      sourceTrace (reference r) (BoomFabric.rawRef.graph BoomFabric.reference) b y (i :: xs) :=
  ⟨PrivateHW.allImages, PrivateFIRRTL.allImages, PrivateHW.commands, PrivateFIRRTL.commands,
    source64 l r a b i hi x y xs⟩

end CIRCTSSA.Deep
