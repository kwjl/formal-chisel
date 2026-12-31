import Lean.Environment
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms
import Lean.Data.Json

/- Lean 4.29 hides proof bodies in a private object section. The BOOM
   banks can produce several GiB of these sections. Extract the edges
   before releasing each section, then follow them across bank boundaries.
   Use the same dependencies as Lean.Util.CollectAxioms, including the
   values of opaque declarations, and Lean's own traversal in the SDK. -/
open Lean

private def dependencies (info : ConstantInfo) : Array Name :=
  match info with
  | .quotInfo _ => #[]
  | .inductInfo i => info.type.getUsedConstants ++ i.ctors.toArray
  | _ => info.type.getUsedConstants ++
    match info.value? (allowOpaque := true) with
    | some body => body.getUsedConstants
    | none => #[]

-- Keep numeric components distinct from string components at every depth.
private def encode : Name → List Json
  | .anonymous => []
  | .num p n => toJson n :: encode p
  | .str p s => toJson s :: encode p

private def decode (xs : List Json) : Except String Name :=
  xs.reverse.foldlM (init := .anonymous) fun p x => do
    match x with
    | .str s => return .str p s
    | _ => return .num p (← fromJson? x)

private def extract (obj : String) : IO Unit := do
  let parts ← readModuleDataParts #[obj, obj ++ ".server", obj ++ ".private"]
  let some (md, _) := parts[2]? | throw (IO.userError "private module data required")
  for c in md.constants do
    let kind := match c with
      | .axiomInfo _ => "axiom"
      | .thmInfo _ => "theorem"
      | _ => "other"
    IO.println (toJson (encode c.name, kind, (dependencies c).map encode)).compress

private structure Decl where
  moduleName : String
  kind : String
  deps : Array Name

private abbrev Graph := NameMap Decl

private def loadGraph (paths : Array String) : IO Graph := do
  let mut graph : Graph := {}
  for path in paths do
    let some mod := (System.FilePath.mk path).fileStem | throw (IO.userError path)
    for line in ← IO.FS.lines path do
      let data : List Json × String × Array (List Json) ←
        IO.ofExcept (Json.parse line >>= fromJson?)
      let (key, kind, edges) := data
      let name ← IO.ofExcept (decode key)
      if graph.contains name then throw (IO.userError s!"duplicate declaration {name}")
      graph := graph.insert name ⟨mod, kind, ← IO.ofExcept (edges.mapM decode)⟩
  return graph

private def report (sdk : Environment) (graph : Graph) (root : Name) : IO Unit := do
  if (graph.find? root).map (·.kind) != some "theorem" then
    throw (IO.userError s!"missing theorem {root}")
  let mut todo := [root]
  let mut visited : NameSet := {}
  let mut modules : NameSet := {}
  let mut localAxioms : Array Name := #[]
  let mut external : Array Name := #[]
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if visited.contains name then continue
    visited := visited.insert name
    if let some info := graph.find? name then
      modules := modules.insert info.moduleName.toName
      if info.kind == "axiom" then localAxioms := localAxioms.push name
      todo := info.deps.toList ++ todo
    else
      external := external.push name
  let (_, state) := ((external.forM CollectAxioms.collect).run sdk).run {}
  -- CollectAxioms normally ignores unknown names. Neither an omitted
  -- object nor a missing SDK dependency is acceptable in this audit.
  for n in state.visited do
    if (sdk.checked.get.find? n).isNone then throw (IO.userError s!"unresolved {n}")
  IO.println (Json.mkObj [
    ("theorem", toJson root.toString),
    ("modules", toJson (modules.toList.map Name.toString)),
    ("declarations", toJson (visited.size - external.size)),
    ("sdk_declarations", toJson state.visited.size),
    ("sdk_axioms", toJson (state.axioms.qsort Name.lt |>.map Name.toString)),
    ("local_axioms", toJson (localAxioms.qsort Name.lt |>.map encode))]).compress

def main (args : List String) : IO Unit := do
  match args with
  | [obj] => extract obj
  | manifest :: roots =>
    initSearchPath (← findSysroot)
    let graph ← loadGraph (← IO.FS.lines manifest)
    let sdk ← importModules #[{module := `Init}, {module := `Std}] {} (level := .private)
    for root in roots do report sdk graph root.toName
  | _ => throw (IO.userError "expected an object or a manifest and one or more theorem names")
