import BoomPipeLink
import CIRCTLogic
import Lean.Elab.Command
meta import Lean.Elab.Command
meta import Init

/- Direct register-to-register pipeline stages in the emitted BoomTile.
   The witness builder reads only the two source files. In particular,
   neither slot is picked by looking up the candidate graph's D pin. -/
namespace CIRCTSSA.Writers
open Private Private.Next Private.Ports
open BoomSRAM (Bytes join)
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
noncomputable section

structure Entry where
  dst : Nat
  src : Nat
  width : Nat
  owner : Bytes
  target : Bytes
  prior : Bytes
  dstGap : Nat
  srcGap : Nat
  raw : Bytes

-- Primitive Nat operations avoid materializing intermediate joins and
-- their list spines during kernel conversion on thousands of writers.
def push (a b : Bytes) : Bytes :=
  ⟨Nat.add a.size b.size, Nat.add a.data (Nat.shiftLeft b.data (Nat.mul 8 a.size))⟩

local infixl:65 " +: " => push

def decl (w gap : Nat) (name : Bytes) : Bytes :=
  let pre : Bytes := "  var logic "
  let head := bif Nat.beq w 1 then pre else pre +: "[" +: Bytes.dec (w-1) +: ":0]"
  let blanks : Bytes := ⟨gap, Nat.div (Nat.mul 32 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 gap)) 1)) 255⟩
  head +: blanks +: name +: ";\n"

def render (native : Bool) (e : Entry) : Bytes :=
  let clk : Bytes := bif native then "  always_ff @(posedge clock)\n    "
                   else "  always @(posedge clock)\n    "
  "module " +: e.owner +: "(\n" +: decl e.width e.dstGap e.target +:
    decl e.width e.srcGap e.prior +: clk +: e.target +: " <= fcClear ? '0 : (" +: e.prior +: ");\n"

-- Both one-bit gates and wider muxes must reference the *same* old
-- state ABI position that was obtained from the RHS declaration.
def Bound (d : Design) (e : Entry) :=
  e.src < d.regs ∧
  (if e.width = 1 then PipeLink.Flag d e.dst ∧ PipeLink.flagPin d e.dst = d.inputs.size + e.src
   else PipeLink.Address d e.dst e.width ∧ PipeLink.addrPin d e.dst = d.inputs.size + e.src)

-- Avoid generic structural DecidableEq on decoded nodes. These four
-- rules need only a handful of Nat reductions per packed table access.
def gate (d : Design) (i k w a b c : Nat) :=
  let op := d.named.op i
  Logic.valid d i a b c && Nat.beq op.kind k && Nat.beq op.width w &&
    Nat.beq op.a a && Nat.beq op.b b && Nat.beq op.c c

def decode (o : RTLReplay.Op) : Node :=
  let tag := match o.kind with
    | 24 => Kind.ugt | 25 => Kind.uge | 26 => Kind.sgt | 27 => Kind.sge
    | k => kind k
  ⟨tag,o.width,o.a,o.b,o.c⟩

theorem gateSound {d : Design} {i k w a b c : Nat} (h : gate d i k w a b c = true) :
    PipeLink.At d i (decode ⟨k,w,a,b,c⟩) := by
  simp only [gate, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨v,hk⟩,hw⟩,ha⟩,hb⟩,hc⟩ := h
  subst k w a b c
  obtain ⟨l,u,va,vb,vc⟩ := Logic.check v
  exact ⟨l,u,va,vb,vc,rfl⟩

def gates (d : Design) (e : Entry) :=
  let i := slot d e.dst
  let src := d.inputs.size + e.src
  let x := d.named.op i
  Nat.ble (e.src+1) d.regs && Nat.ble (e.dst+1) d.regs &&
  Nat.beq (d.named.width (d.inputs.size+e.dst)) e.width && Nat.beq (d.named.width src) e.width &&
  (bif Nat.beq e.width 1 then
    let one := (d.named.op x.a).b
    gate d one 0 1 1 0 0 && gate d x.a 3 1 28 one 0 &&
    gate d i 1 1 x.a x.b 0 && Nat.beq x.b src
   else gate d x.b 0 e.width 0 0 0 && gate d i 11 e.width 28 x.b x.c && Nat.beq x.c src)

theorem sound {d : Design} {e : Entry} (h : gates d e = true) : Bound d e := by
  simp only [gates, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨src,dst⟩,w⟩,s⟩,g⟩ := h
  refine ⟨src,?_⟩
  split
  · next one =>
    have bit : Nat.beq e.width 1 = true := Nat.beq_eq.mpr one
    simp only [bit, Bool.cond_true, Bool.and_eq_true, Nat.beq_eq] at g
    rw [one] at w s
    obtain ⟨⟨⟨k,x⟩,a⟩,p⟩ := g
    rw [← p] at s
    exact ⟨⟨dst,w,s,gateSound k,gateSound x,gateSound a⟩,p⟩
  · next wide =>
    have bit : Nat.beq e.width 1 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp wide)
    simp only [bit, Bool.cond_false, Bool.and_eq_true, Nat.beq_eq] at g
    obtain ⟨⟨z,m⟩,p⟩ := g
    rw [← p] at s
    exact ⟨⟨dst,w,s,gateSound z,gateSound m⟩,p⟩

def check (d : Design) (native : Bool) (e : Entry) :=
  let b := render native e
  Nat.beq e.raw.size b.size && Nat.beq e.raw.data b.data && gates d e

def Good (d : Design) (n : Bool) (es : List Entry) := es.all (check d n) = true

theorem glue (d : Design) (n : Bool) (a b : List Entry)
    (ha : Good d n a) (hb : Good d n b) : Good d n (a ++ b) := by
  rw [Good,List.all_append,Bool.and_eq_true]
  exact ⟨ha,hb⟩

meta section
open Lean Elab Command

structure Decl where
  raw : String
  width : Nat
  gap : Nat
  deriving Inhabited

structure Block where
  decls : Std.HashMap String Decl := {}
  captures : Array (String × String × String) := #[]
  children : Array (String × String) := #[]
  deriving Inhabited

def identifier (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_') &&
    !(s.toList.headD '0').isDigit

def parse (text : String) : CommandElabM Block := do
  let mut m : Block := {}
  let mut prev := ""
  for line in text.splitOn "\n" do
    if line.startsWith "  var logic " then
      let tail := (line.drop 12).toString
      let mut w := 1
      let mut body := tail
      if tail.startsWith "[" then
        let [r,b] := tail.splitOn ":0]" | throwError "unknown declaration {line}"
        let some hi := (r.drop 1).toString.toNat? | throwError "bad range {line}"
        w := hi+1
        body := b
      let gap := body.length - body.trimAsciiStart.toString.length
      let mut key := (body.trimAsciiStart.dropEnd 1).toString
      if key.startsWith "Memory[0:" then
        let some hi := ((key.drop 9).dropEnd 1).toString.toNat? | throwError "bad depth {line}"
        key := "Memory"
        w := w * (hi+1)
      if !identifier key || m.decls.contains key then throwError "invalid declaration {line}"
      if !key.startsWith "fcValid_" then
        m := {m with decls := m.decls.insert key ⟨line ++ "\n",w,gap⟩}
    else if line.endsWith " (" && line.startsWith "  " then
      if let [ty,k,"("] := (line.drop 2).toString.splitOn " " then
        if identifier ty && identifier k then m := {m with children := m.children.push (ty,k)}
    else if prev == "  always_ff @(posedge clock)" || prev == "  always @(posedge clock)" then
      if let [lhs,rhs] := line.splitOn " <= fcClear ? '0 : (" then
        let dst := (lhs.drop 4).toString
        let src := (rhs.dropEnd 2).toString
        if identifier dst && identifier src then
          m := {m with captures := m.captures.push (dst,src,prev ++ "\n" ++ line ++ "\n")}
    prev := line
  return m

def bytes (s : String) :=
  let a := s.toUTF8.data
  mkApp2 (mkConst ``Bytes.mk) (mkRawNatLit a.size)
    (mkRawNatLit (a.foldr (fun c n => c.toNat + 256*n) 0))

def defineList (id : Name) (value : Expr) : CommandElabM Unit := do
  liftCoreM <| Lean.addDecl (forceExpose := true) <| .defnDecl {
    name := id, levelParams := [], type := mkApp (mkConst ``List [.zero]) (mkConst ``Entry),
    hints := .regular 1, safety := .safe, value }

-- Keep the kernel reduction cache bounded by proving small successive
-- pages independently. Their composition still covers the entire list.
def batches (id : Name) (native : Bool) (es : Array Expr) : CommandElabM Unit := do
  let ty := mkConst ``Entry
  let d := mkConst (if native then ``PrivateHW.tile else ``PrivateFIRRTL.tile)
  let n := mkConst (if native then ``true else ``false)
  let good := mkApp2 (mkConst ``Good) d n
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)
  let mut list := mkApp (mkConst ``List.nil [.zero]) ty
  let mut proof := refl
  let size := 128
  for j in [:(es.size+size-1)/size] do
    let key := id.str ("batch" ++ toString j)
    let page := es.extract (j*size) ((j+1)*size)
    let entries := page.foldr (fun e t => mkApp3 (mkConst ``List.cons [.zero]) ty e t)
      (mkApp (mkConst ``List.nil [.zero]) ty)
    defineList key entries
    liftCoreM <| Lean.addDecl <| .thmDecl {
      name := key.str "good", levelParams := [], type := mkApp good (mkConst key), value := refl }
    if j == 0 then
      proof := mkConst (key.str "good")
      list := mkConst key
    else
      proof := mkApp6 (mkConst ``glue) d n list (mkConst key) proof (mkConst (key.str "good"))
      list := mkApp3 (mkConst ``List.append [.zero]) ty list (mkConst key)
  defineList id list
  liftCoreM <| Lean.addDecl <| .thmDecl {
    name := id.str "good", levelParams := [], type := mkApp good (mkConst id), value := proof }

-- Use hierarchical lexical order, replacing each physical SRAM by its
-- logical Memory row. The four native-only registers handled in BoomElision
-- have no ABI slot. Every other declared word participates in indexing.
def capture (file : String) (id : Name) (count : Nat) : CommandElabM Unit := do
  let text ← IO.FS.readFile file
  let mut mods : Std.HashMap String Block := {}
  for s in (text.splitOn "\nmodule ").drop 1 do
    let name := (s.takeWhile (· != '(')).toString
    if mods.contains name then throwError "duplicate module {name}"
    mods := mods.insert name (← parse s)
  let mut work := #[("BoomTile","")]
  let mut keys : Array String := #[]
  let mut assignments := #[]
  for _ in [:mods.size] do
    if work.isEmpty then break
    let mut children := #[]
    for (name,path) in work do
      let some m := mods[name]? | throwError "undefined module {name}"
      for (ty,k) in m.children do children := children.push (ty,path ++ k ++ ".")
      for (k,_) in m.decls do
        let key := path ++ k
        if !["core.csr.reg_mstatus_vs","ptw.aux_count","ptw.aux_pte_reserved_for_future",
             "ptw.gpa_pgoff"].contains key then keys := keys.push key
      for (dst,src,raw) in m.captures do
        if let some a := m.decls[dst]? then
          if let some b := m.decls[src]? then
            if a.width != b.width then throwError "unexpected resizing at {path}{dst}"
            assignments := assignments.push (name,path,dst,src,a,b,raw)
    work := children
  if !work.isEmpty || keys.size != count then throwError "wrong register count {keys.size}"
  let mut slots : Std.HashMap String Nat := {}
  for key in keys.qsort (· < ·) do
    if slots.contains key then throwError "duplicate state {key}"
    slots := slots.insert key slots.size
  let mut es := #[]
  let mut seen : Std.HashSet Nat := {}
  for (name,path,dst,src,a,b,raw) in assignments do
    let some j := slots[path ++ dst]? | throwError "unknown destination {dst}"
    let some i := slots[path ++ src]? | throwError "unknown source {src}"
    if seen.contains j then throwError "two captures of {path}{dst}"
    seen := seen.insert j
    es := es.push (mkAppN (mkConst ``Entry.mk) #[mkRawNatLit j,mkRawNatLit i,mkRawNatLit a.width,
      bytes name,bytes dst,bytes src,mkRawNatLit a.gap,mkRawNatLit b.gap,
      bytes ("module " ++ name ++ "(\n" ++ a.raw ++ b.raw ++ raw)])
  batches id (file == "hw.BoomTile.sv") es
end

run_cmd capture "hw.BoomTile.sv" `CIRCTSSA.Writers.hw 55516
run_cmd capture "firrtl.BoomTile.sv" `CIRCTSSA.Writers.firrtl 35043

theorem hwSlots : hw.length = 3254 ∧ hw.all (check PrivateHW.tile true) = true :=
  ⟨by decide +kernel,hw.good⟩
theorem refSlots : firrtl.length = 1396 ∧ firrtl.all (check PrivateFIRRTL.tile false) = true :=
  ⟨by decide +kernel,firrtl.good⟩

variable {d : Design} {rows : FabricReset.Cert.Pages}

-- This transition does not read graph wires. Both reset and RHS are
-- sampled from the original valuation. Multiple back-to-back stages do
-- not forward into each other on the same edge.
def step (d : Design) (f : Nat → Nat) (e : Entry) : Nat :=
  if PipeLink.clear f then 0
  else (BitVec.ofNat e.width (f (d.inputs.size + e.src))).toNat

theorem follows (typed : d.Checked) (ok : Next.Checked d rows)
    (lo : 28 < d.base) (rst : d.named.width 28 = 1) (f : Nat → Nat) (e : Entry)
    (h : Bound d e) : PipeLink.next d rows f e.dst = step d f e := by
  obtain ⟨src,h⟩ := h
  have valid : d.inputs.size + e.src < d.base := Nat.add_lt_add_left src _
  unfold step
  rw [← PipeLink.clearEq f lo rst]
  split at h
  · next one =>
    obtain ⟨flag,pin⟩ := h
    have width := flag.2.2.1
    have val := Row.flag typed f _ (Nat.lt_of_lt_of_le valid (Nat.le_add_right _ _))
    rw [pin] at width
    have read := val width
    rw [Row.word, Row.first f _ valid, width] at read
    rw [PipeLink.flag typed ok f rst flag,pin,one,read]
    cases Row.bit d f 28 <;> rfl
  · obtain ⟨addr,pin⟩ := h
    have width := addr.2.2.1
    rw [pin] at width
    rw [PipeLink.address ok f addr,pin,Row.word,Row.first f _ valid,width]

def applyAll (d : Design) (f : Nat → Nat) (es : List Entry) (s : Array Nat) :=
  es.foldl (fun a e => a.setIfInBounds e.dst (step d f e)) s

def Updates (d : Design) (rows : FabricReset.Cert.Pages) (native : Bool) (es : List Entry) :=
  ∀ e ∈ es, e.raw = render native e ∧ Bound d e ∧
    ∀ f, PipeLink.next d rows f e.dst = step d f e

def Installed (d : Design) (rows : FabricReset.Cert.Pages) (es : List Entry) :=
  ∀ f, let s := (edge d rows (regs d f) (pins d f)).2
       applyAll d f es s = s

theorem updates {n : Bool} {es : List Entry} (typed : d.Checked) (ok : Next.Checked d rows)
    (lo : 28 < d.base) (rst : d.named.width 28 = 1) (all : es.all (check d n) = true) :
    Updates d rows n es := by
  intro e he
  have h := List.all_eq_true.mp all e he
  simp only [check, Bool.and_eq_true, Nat.beq_eq] at h
  have bound := sound h.2
  exact ⟨Bytes.mk.injEq .. |>.mpr h.1,bound,fun f => follows typed ok lo rst f e bound⟩

theorem installed {n : Bool} {es : List Entry} (all : Updates d rows n es) :
    Installed d rows es := by
  intro f s
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h := (all e (List.mem_cons_self ..)).2.2 f
    rw [applyAll,List.foldl_cons,PipeLink.keep s _ _ h]
    exact ih (fun x hx => all x (List.mem_cons_of_mem _ hx))

theorem native : Updates PrivateHW.tile PrivateHW.rows true hw :=
  updates PrivateHW.checked PrivateHW.drivers (by decide +kernel) (by decide +kernel) hwSlots.2

theorem reference : Updates PrivateFIRRTL.tile PrivateFIRRTL.rows false firrtl :=
  updates PrivateFIRRTL.checked PrivateFIRRTL.drivers (by decide +kernel) (by decide +kernel) refSlots.2

theorem nativeEq : Installed PrivateHW.tile PrivateHW.rows hw := installed native
theorem referenceEq : Installed PrivateFIRRTL.tile PrivateFIRRTL.rows firrtl := installed reference

def Certified : Prop :=
  hw.length = 3254 ∧ firrtl.length = 1396 ∧
  Updates PrivateHW.tile PrivateHW.rows true hw ∧ Updates PrivateFIRRTL.tile PrivateFIRRTL.rows false firrtl ∧
  Installed PrivateHW.tile PrivateHW.rows hw ∧ Installed PrivateFIRRTL.tile PrivateFIRRTL.rows firrtl

theorem checked : Certified :=
  ⟨hwSlots.1,refSlots.1,native,reference,nativeEq,referenceEq⟩

end
end CIRCTSSA.Writers
