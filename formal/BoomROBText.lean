import BoomROB
import Lean.Elab.Command
meta import Lean.Elab.Command
meta import Init

/- Exact writers in declaration order, including generated local names,
   all intermediate selectors and the enclosing clock and reset blocks.
   The three banks have distinct enqueue and commit enables. -/
namespace CIRCTSSA.Shell.ROB
open BoomSRAM (Bytes join lines)
open BoomSRAM.Bytes (dec)
set_option maxRecDepth 64000
set_option maxHeartbeats 40000000

noncomputable section
def gen (n : Nat) := join ["_GEN_",dec n]

def hwBody (i j : Nat) (name : Bytes) :=
  let head := if j == 0 then 2035 else 2002-3*j
  let newer := if j == 0 then 2002 else 2001-3*j
  let lane := [2001,1229,615][i]!
  let enq := [2000-3*j,1228-j,614-j][i]!
  join ["    else\n      ",name," <=\n        ~(",gen (2061+i)," & ",gen head,")\n",
    "        & ~(io_brupdate_b2_mispredict & (",gen newer," | ",gen (2003+j),
    " & ",gen lane,")) & ~_GEN_2073\n        & (",gen enq," | ",name,");\n"]

def refBody (i j : Nat) (name : Bytes) :=
  let enq := [34+2*j,1067+j,1523+j][i]!
  let fresh := 2019+448*i+2*j
  let keep := gen fresh
  let kill := gen (fresh+1)
  join [Bytes.str "    else begin\n      automatic logic ",keep," = ",gen enq," | ",name,";\n",
    "      automatic logic ",kill," =\n        io_brupdate_b2_mispredict\n",
    "        & (brupdate_b2_rob_clr_oh[",dec j,"] | brupdate_b2_rob_row_oh[",dec j,"]\n",
    "           & brupdate_b2_rob_bank_clr_oh[",dec i,"]);\n      ",name," <=\n",
    join [Bytes.str "        will_commit_",dec i,"\n          ? ~(",gen (1010+j)," | ",kill,
    " | io_rollback_0) & ",keep,"\n          : ~(",kill," | io_rollback_0) & ",keep,";\n    end\n"]]

def writers (hw : Bool) (i : Nat) :=
  let clock : Bytes := if hw then "always_ff" else "always"
  lines (List.range 32) fun j =>
    let name := Status.regName i j
    join ["  ",clock," @(posedge clock) begin\n    if (fcClear) begin\n      ",name,
      " <= '0;\n    end else begin\n    if (reset)\n      ",name," <= 1'h0;\n",
      if hw then hwBody i j name else refBody i j name,
      "  end // ",clock," @(posedge)\n  end // fcClear\n"]
end

meta section
open Lean Elab Command

def capture (id : Name) (path : String) : CommandElabM Unit := do
  let txt ← IO.FS.readFile path
  let [_,tail] := txt.splitOn "\nmodule Rob(\n" | throwError "expected one Rob"
  let ls := ((tail.splitOn "\nendmodule").head!.splitOn "\n").toArray
  let mut rows := #[]
  for i in [:ls.size] do
    if !(ls[i]!.startsWith "  always") || !(ls[i+2]!.startsWith "      rob_val_") then continue
    let mut j := i
    while j < ls.size && ls[j]! != "  end // fcClear" do j := j+1
    unless j < ls.size do throwError "no end of writer at {i}"
    rows := rows.push (String.intercalate "\n" (ls.extract i (j+1)).toList ++ "\n")
  unless rows.size == 96 do throwError "expected 96 writers, got {rows.size}"
  for i in [:3] do
    let data := (String.join (rows.extract (i*32) (i*32+32)).toList).toUTF8.data
    let value := mkApp2 (mkConst ``Bytes.mk) (mkRawNatLit data.size)
      (mkRawNatLit (data.foldr (fun c n => c.toNat + 256*n) 0))
    liftCoreM <| Lean.addDecl (forceExpose := true) <| .defnDecl {
      name := id.appendAfter (toString i), levelParams := [], type := mkConst ``Bytes,
      hints := .regular 1, safety := .safe, value }
end

run_cmd capture `CIRCTSSA.Shell.ROB.rawHW "hw.BoomTile.sv"
run_cmd capture `CIRCTSSA.Shell.ROB.rawRef "firrtl.BoomTile.sv"

noncomputable def accepts (hw : Bool) (a b c : Bytes) :=
  decide (a = writers hw 0 ∧ b = writers hw 1 ∧ c = writers hw 2)

theorem capturedHW : accepts true rawHW0 rawHW1 rawHW2 = true := by
  rw [accepts,decide_eq_true_eq]
  repeat' apply And.intro
  all_goals decide +kernel

theorem capturedRef : accepts false rawRef0 rawRef1 rawRef2 = true := by
  rw [accepts,decide_eq_true_eq]
  repeat' apply And.intro
  all_goals decide +kernel
end CIRCTSSA.Shell.ROB
