import PrivateHWData
import PrivateFIRRTLData
import BoomFabricData
meta import Lean.Elab.Command
meta import Init

/- The original private proof tables suppress code generation. Expose an
   executable copy of their *values* for file validation. No pretty-print,
   extraction from .lean text or intermediate exporter is involved. The two
   rfl checks below also protect against mistakes in this metaprogram. -/
namespace CIRCTSSA.Images
set_option maxHeartbeats 30000000
set_option maxRecDepth 64000
set_option compiler.extract_closed true

open Lean Elab Command in
run_cmd do
  for (name,src) in [(`CIRCTSSA.Images.hwTable,``PrivateHW.tile),
      (`CIRCTSSA.Images.refTable,``PrivateFIRRTL.tile)] do
    let info ← getConstInfo src
    let decl := Declaration.defnDecl {
      name, levelParams := [], type := info.type, value := info.value?.get!,
      hints := .regular 1, safety := .safe }
    liftCoreM <| Lean.addDecl (forceExpose := true) decl
    liftCoreM <| Lean.compileDecl decl

theorem hwIdentity : hwTable = PrivateHW.tile := rfl
theorem refIdentity : refTable = PrivateFIRRTL.tile := rfl

def tileHW : Graph := hwTable.graph
def tileRef : Graph := refTable.graph
def sharedHW : Graph := BoomFabric.raw.graph BoomFabric.source
def sharedRef : Graph := BoomFabric.rawRef.graph BoomFabric.reference

end CIRCTSSA.Images
