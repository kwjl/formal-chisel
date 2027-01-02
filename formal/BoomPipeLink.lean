import BoomReadSV
import PrivateHWLinks
import PrivateFIRRTLLinks

/- The address and flag registers immediately following each synchronous
   memory in the state ABI. Read the actual operands from the checked
   private graph. Their values are arbitrary functions of the current
   inputs and old state. Never supply the post-clear D pin as a port. -/
namespace CIRCTSSA.PipeLink
open Private Private.Next Private.Ports
open MemorySource.ReadSV
set_option maxHeartbeats 80000000
set_option maxRecDepth 48000
noncomputable section

structure Entry where
  bank : Nat
  mem : Nat
  width : Nat
  shared : Bool
  path : String

-- Resolve each pin through the real slot table and validate the whole
-- clear cone, including the width and value of both constant kinds.
def At (d : Design) (i : Nat) (o : Node) :=
  d.base ≤ i ∧ i < d.limit ∧ o.a < i ∧ o.b < i ∧ o.c < i ∧ d.named.node i = o

instance (d : Design) (i : Nat) (o : Node) : Decidable (At d i o) := by
  unfold At
  infer_instance

def addrPin (d : Design) (j : Nat) := (d.named.node (slot d j)).c
def flagPin (d : Design) (j : Nat) := (d.named.node (slot d j)).b

def Address (d : Design) (j w : Nat) :=
  let i := slot d j
  let z := (d.named.node i).b
  let a := addrPin d j
  j < d.regs ∧ d.named.width (d.inputs.size+j) = w ∧ d.named.width a = w ∧
    At d z ⟨.constant,w,0,0,0⟩ ∧ At d i ⟨.mux,w,28,z,a⟩

def Flag (d : Design) (j : Nat) :=
  let i := slot d j
  let g := (d.named.node i).a
  let k := (d.named.node g).b
  let b := flagPin d j
  j < d.regs ∧ d.named.width (d.inputs.size+j) = 1 ∧ d.named.width b = 1 ∧
    At d k ⟨.constant,1,1,0,0⟩ ∧ At d g ⟨.xor,1,28,k,0⟩ ∧ At d i ⟨.and,1,g,b,0⟩

instance (d : Design) (j w : Nat) : Decidable (Address d j w) := by
  unfold Address
  infer_instance

instance (d : Design) (j : Nat) : Decidable (Flag d j) := by
  unfold Flag
  infer_instance

def check (d : Design) (e : Entry) :=
  decide (Address d (e.mem+1) e.width ∧ Flag d (e.mem+2)) &&
    (!e.shared || decide (Flag d (e.mem+3)))
def hw : List Entry := [
  ⟨19, 18135, 5, false, "core.rob.rob_compact_uop_mem_ext"⟩,
  ⟨21, 33517, 8, false, "dcache.data.array_0_0_ext"⟩,
  ⟨22, 33520, 8, false, "dcache.data.array_1_0_ext"⟩,
  ⟨23, 33523, 8, false, "dcache.data.array_2_0_ext"⟩,
  ⟨24, 33526, 8, false, "dcache.data.array_3_0_ext"⟩,
  ⟨25, 33529, 8, false, "dcache.data.array_4_0_ext"⟩,
  ⟨26, 33532, 8, false, "dcache.data.array_5_0_ext"⟩,
  ⟨27, 33535, 8, false, "dcache.data.array_6_0_ext"⟩,
  ⟨28, 33538, 8, false, "dcache.data.array_7_0_ext"⟩,
  ⟨29, 33572, 6, true, "dcache.meta_0.tag_array_ext"⟩,
  ⟨36, 42949, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_0_ext"⟩,
  ⟨37, 42953, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_1_ext"⟩,
  ⟨38, 42957, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_2_ext"⟩,
  ⟨39, 42961, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_3_ext"⟩,
  ⟨40, 42965, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_4_ext"⟩,
  ⟨41, 42969, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_5_ext"⟩,
  ⟨42, 42973, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_6_ext"⟩,
  ⟨43, 42977, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_7_ext"⟩,
  ⟨44, 43044, 7, false, "frontend.bpd.banked_predictors_0.btb.btb_data_way_0_ext"⟩,
  ⟨45, 43047, 7, false, "frontend.bpd.banked_predictors_0.btb.btb_data_way_1_ext"⟩,
  ⟨46, 43050, 7, false, "frontend.bpd.banked_predictors_0.btb.btb_ebtb_ext"⟩,
  ⟨47, 43053, 7, false, "frontend.bpd.banked_predictors_0.btb.btb_meta_way_0_ext"⟩,
  ⟨48, 43056, 7, false, "frontend.bpd.banked_predictors_0.btb.btb_meta_way_1_ext"⟩,
  ⟨49, 43666, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_0_1.tage_table_2_ext"⟩,
  ⟨50, 43669, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_0_1.tage_u_2_ext"⟩,
  ⟨51, 43716, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_1_1.tage_table_4_ext"⟩,
  ⟨52, 43719, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_1_1.tage_u_4_ext"⟩,
  ⟨53, 43766, 8, false, "frontend.bpd.banked_predictors_0.tage.tt_2_1.tage_table_8_ext"⟩,
  ⟨54, 43769, 8, false, "frontend.bpd.banked_predictors_0.tage.tt_2_1.tage_u_8_ext"⟩,
  ⟨55, 43816, 8, false, "frontend.bpd.banked_predictors_0.tage.tt_3_1.tage_table_16_ext"⟩,
  ⟨56, 43819, 8, false, "frontend.bpd.banked_predictors_0.tage.tt_3_1.tage_u_16_ext"⟩,
  ⟨57, 43866, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_4_1.tage_table_32_ext"⟩,
  ⟨58, 43869, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_4_1.tage_u_32_ext"⟩,
  ⟨59, 43916, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_5_1.tage_table_64_ext"⟩,
  ⟨60, 43919, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_5_1.tage_u_64_ext"⟩,
  ⟨61, 44265, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_0_ext"⟩,
  ⟨62, 44269, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_1_ext"⟩,
  ⟨63, 44273, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_2_ext"⟩,
  ⟨64, 44277, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_3_ext"⟩,
  ⟨65, 44281, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_4_ext"⟩,
  ⟨66, 44285, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_5_ext"⟩,
  ⟨67, 44289, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_6_ext"⟩,
  ⟨68, 44293, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_7_ext"⟩,
  ⟨69, 44360, 7, false, "frontend.bpd.banked_predictors_1.btb.btb_data_way_0_ext"⟩,
  ⟨70, 44363, 7, false, "frontend.bpd.banked_predictors_1.btb.btb_data_way_1_ext"⟩,
  ⟨71, 44366, 7, false, "frontend.bpd.banked_predictors_1.btb.btb_ebtb_ext"⟩,
  ⟨72, 44369, 7, false, "frontend.bpd.banked_predictors_1.btb.btb_meta_way_0_ext"⟩,
  ⟨73, 44372, 7, false, "frontend.bpd.banked_predictors_1.btb.btb_meta_way_1_ext"⟩,
  ⟨74, 44982, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_0_1.tage_table_2_ext"⟩,
  ⟨75, 44985, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_0_1.tage_u_2_ext"⟩,
  ⟨76, 45032, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_1_1.tage_table_4_ext"⟩,
  ⟨77, 45035, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_1_1.tage_u_4_ext"⟩,
  ⟨78, 45082, 8, false, "frontend.bpd.banked_predictors_1.tage.tt_2_1.tage_table_8_ext"⟩,
  ⟨79, 45085, 8, false, "frontend.bpd.banked_predictors_1.tage.tt_2_1.tage_u_8_ext"⟩,
  ⟨80, 45132, 8, false, "frontend.bpd.banked_predictors_1.tage.tt_3_1.tage_table_16_ext"⟩,
  ⟨81, 45135, 8, false, "frontend.bpd.banked_predictors_1.tage.tt_3_1.tage_u_16_ext"⟩,
  ⟨82, 45182, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_4_1.tage_table_32_ext"⟩,
  ⟨83, 45185, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_4_1.tage_u_32_ext"⟩,
  ⟨84, 45232, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_5_1.tage_table_64_ext"⟩,
  ⟨85, 45235, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_5_1.tage_u_64_ext"⟩,
  ⟨87, 45932, 5, false, "frontend.ftq.ghist_0_ext"⟩,
  ⟨88, 45935, 5, false, "frontend.ftq.ghist_1_ext"⟩,
  ⟨89, 45991, 5, false, "frontend.ftq.meta_ext"⟩,
  ⟨90, 46468, 8, true, "frontend.icache.dataArrayB0_ext"⟩,
  ⟨91, 46472, 8, true, "frontend.icache.dataArrayB1_ext"⟩,
  ⟨92, 46510, 6, true, "frontend.icache.tag_array_ext"⟩,
  ⟨95, 55473, 9, true, "ptw.l2_tlb_ram_ext"⟩]

def firrtl : List Entry := [
  ⟨19, 11935, 5, false, "core.rob.rob_compact_uop_mem_ext"⟩,
  ⟨21, 16031, 8, false, "dcache.data.array_0_0_ext"⟩,
  ⟨22, 16034, 8, false, "dcache.data.array_1_0_ext"⟩,
  ⟨23, 16037, 8, false, "dcache.data.array_2_0_ext"⟩,
  ⟨24, 16040, 8, false, "dcache.data.array_3_0_ext"⟩,
  ⟨25, 16043, 8, false, "dcache.data.array_4_0_ext"⟩,
  ⟨26, 16046, 8, false, "dcache.data.array_5_0_ext"⟩,
  ⟨27, 16049, 8, false, "dcache.data.array_6_0_ext"⟩,
  ⟨28, 16052, 8, false, "dcache.data.array_7_0_ext"⟩,
  ⟨29, 16086, 6, true, "dcache.meta_0.tag_array_ext"⟩,
  ⟨36, 23892, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_0_ext"⟩,
  ⟨37, 23896, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_1_ext"⟩,
  ⟨38, 23900, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_2_ext"⟩,
  ⟨39, 23904, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_3_ext"⟩,
  ⟨40, 23908, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_4_ext"⟩,
  ⟨41, 23912, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_5_ext"⟩,
  ⟨42, 23916, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_6_ext"⟩,
  ⟨43, 23920, 8, true, "frontend.bpd.banked_predictors_0.bim.bim_col_7_ext"⟩,
  ⟨44, 23982, 7, false, "frontend.bpd.banked_predictors_0.btb.btb_data_way_0_ext"⟩,
  ⟨45, 23985, 7, false, "frontend.bpd.banked_predictors_0.btb.btb_data_way_1_ext"⟩,
  ⟨46, 23988, 7, false, "frontend.bpd.banked_predictors_0.btb.btb_ebtb_ext"⟩,
  ⟨47, 23991, 7, false, "frontend.bpd.banked_predictors_0.btb.btb_meta_way_0_ext"⟩,
  ⟨48, 23994, 7, false, "frontend.bpd.banked_predictors_0.btb.btb_meta_way_1_ext"⟩,
  ⟨49, 24583, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_0_1.tage_table_2_ext"⟩,
  ⟨50, 24586, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_0_1.tage_u_2_ext"⟩,
  ⟨51, 24632, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_1_1.tage_table_4_ext"⟩,
  ⟨52, 24635, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_1_1.tage_u_4_ext"⟩,
  ⟨53, 24681, 8, false, "frontend.bpd.banked_predictors_0.tage.tt_2_1.tage_table_8_ext"⟩,
  ⟨54, 24684, 8, false, "frontend.bpd.banked_predictors_0.tage.tt_2_1.tage_u_8_ext"⟩,
  ⟨55, 24730, 8, false, "frontend.bpd.banked_predictors_0.tage.tt_3_1.tage_table_16_ext"⟩,
  ⟨56, 24733, 8, false, "frontend.bpd.banked_predictors_0.tage.tt_3_1.tage_u_16_ext"⟩,
  ⟨57, 24779, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_4_1.tage_table_32_ext"⟩,
  ⟨58, 24782, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_4_1.tage_u_32_ext"⟩,
  ⟨59, 24828, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_5_1.tage_table_64_ext"⟩,
  ⟨60, 24831, 7, false, "frontend.bpd.banked_predictors_0.tage.tt_5_1.tage_u_64_ext"⟩,
  ⟨61, 25164, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_0_ext"⟩,
  ⟨62, 25168, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_1_ext"⟩,
  ⟨63, 25172, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_2_ext"⟩,
  ⟨64, 25176, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_3_ext"⟩,
  ⟨65, 25180, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_4_ext"⟩,
  ⟨66, 25184, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_5_ext"⟩,
  ⟨67, 25188, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_6_ext"⟩,
  ⟨68, 25192, 8, true, "frontend.bpd.banked_predictors_1.bim.bim_col_7_ext"⟩,
  ⟨69, 25254, 7, false, "frontend.bpd.banked_predictors_1.btb.btb_data_way_0_ext"⟩,
  ⟨70, 25257, 7, false, "frontend.bpd.banked_predictors_1.btb.btb_data_way_1_ext"⟩,
  ⟨71, 25260, 7, false, "frontend.bpd.banked_predictors_1.btb.btb_ebtb_ext"⟩,
  ⟨72, 25263, 7, false, "frontend.bpd.banked_predictors_1.btb.btb_meta_way_0_ext"⟩,
  ⟨73, 25266, 7, false, "frontend.bpd.banked_predictors_1.btb.btb_meta_way_1_ext"⟩,
  ⟨74, 25855, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_0_1.tage_table_2_ext"⟩,
  ⟨75, 25858, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_0_1.tage_u_2_ext"⟩,
  ⟨76, 25904, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_1_1.tage_table_4_ext"⟩,
  ⟨77, 25907, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_1_1.tage_u_4_ext"⟩,
  ⟨78, 25953, 8, false, "frontend.bpd.banked_predictors_1.tage.tt_2_1.tage_table_8_ext"⟩,
  ⟨79, 25956, 8, false, "frontend.bpd.banked_predictors_1.tage.tt_2_1.tage_u_8_ext"⟩,
  ⟨80, 26002, 8, false, "frontend.bpd.banked_predictors_1.tage.tt_3_1.tage_table_16_ext"⟩,
  ⟨81, 26005, 8, false, "frontend.bpd.banked_predictors_1.tage.tt_3_1.tage_u_16_ext"⟩,
  ⟨82, 26051, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_4_1.tage_table_32_ext"⟩,
  ⟨83, 26054, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_4_1.tage_u_32_ext"⟩,
  ⟨84, 26100, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_5_1.tage_table_64_ext"⟩,
  ⟨85, 26103, 7, false, "frontend.bpd.banked_predictors_1.tage.tt_5_1.tage_u_64_ext"⟩,
  ⟨87, 26785, 5, false, "frontend.ftq.ghist_0_ext"⟩,
  ⟨88, 26788, 5, false, "frontend.ftq.ghist_1_ext"⟩,
  ⟨89, 26816, 5, false, "frontend.ftq.meta_ext"⟩,
  ⟨90, 27248, 8, true, "frontend.icache.dataArrayB0_ext"⟩,
  ⟨91, 27252, 8, true, "frontend.icache.dataArrayB1_ext"⟩,
  ⟨92, 27290, 6, true, "frontend.icache.tag_array_ext"⟩,
  ⟨95, 35004, 9, true, "ptw.l2_tlb_ram_ext"⟩]

theorem hwSlots : hw.all (check PrivateHW.tile) = true := by decide +kernel
theorem refSlots : firrtl.all (check PrivateFIRRTL.tile) = true := by decide +kernel

-- Exhaustiveness against the actual ordered attachment list. Include the
-- source instance path, not just a count of address and mode registers.
abbrev Description := Nat × String × Nat × Bool

def describe (e : Entry) : Description := (e.bank, e.path, e.width, e.shared)

def inventory (native : Bool) : List Description :=
  let instances := if native then MemorySource.hw else MemorySource.firrtl
  let leaves := if native then BoomSRAM.hw else BoomSRAM.firrtl
  (instances.zip BoomFullTrace.attachments).zipIdx.filterMap fun ((m,(s,h,r)),j) =>
    match leaves[if native then h else r]? with
    | none => none
    | some b =>
      match style b.bank with
      | .immediate => none
      | .registered => some (j,m.path,s.addressBits,false)
      | .shared => some (j,m.path,s.addressBits,true)

def ends (e : Entry) := e.mem + (if e.shared then 3 else 2)
def disjoint (es : List Entry) :=
  (es.zip es.tail).all (fun (x,y) => ends x < y.mem)

def Ordered (native : Bool) (es : List Entry) :=
  es.map describe = inventory native ∧ es.length = 67 ∧ (es.filter (·.shared)).length = 21 ∧
  disjoint es = true

theorem hwOrder : Ordered true hw := by
  unfold Ordered
  decide +kernel

theorem refOrder : Ordered false firrtl := by
  unfold Ordered
  decide +kernel

variable {d : Design} {rows : FabricReset.Cert.Pages} {j w : Nat}

def next (d : Design) (rows : FabricReset.Cert.Pages) (f : Nat → Nat) (j : Nat) :=
  (edge d rows (regs d f) (pins d f)).2[j]!

theorem value {i : Nat} {o : Node} (h : At d i o) (f : Nat → Nat) :
    Row.word d f i = denote d.graph.widths (Row.values d f) o := by
  obtain ⟨hl,hu,ha,hb,hc,eq⟩ := h
  exact Row.gate d f i o ⟨hl,hu,ha,hb,hc⟩ eq

theorem address (ok : Next.Checked d rows) (f : Nat → Nat) (h : Address d j w) :
    next d rows f j = if Row.bit d f 28 then 0 else Row.word d f (addrPin d j) := by
  obtain ⟨hj,_,_,z,s⟩ := h
  have zero : Row.word d f (d.named.node (slot d j)).b = 0 := value z f
  have mux : Row.word d f (slot d j) =
      Row.mux (Row.word d f 28) (Row.word d f (d.named.node (slot d j)).b)
        (Row.word d f (addrPin d j)) := value s f
  rw [next, Row.saved ok f j (slot d j) hj rfl, mux, zero]
  by_cases e : Row.word d f 28 = 0 <;> simp [Row.mux,Row.bit,e]

theorem flag (typed : d.Checked) (ok : Next.Checked d rows) (f : Nat → Nat)
    (rst : d.named.width 28 = 1) (h : Flag d j) :
    next d rows f j = (!Row.bit d f 28 && Row.bit d f (flagPin d j)).toNat := by
  obtain ⟨hj,_,wb,k,g,s⟩ := h
  let a := (d.named.node (slot d j)).a
  let one := (d.named.node a).b
  have constant : Row.word d f one = 1 := value k f
  have invert : Row.word d f a = (Row.word d f 28 ^^^ Row.word d f one) := value g f
  have gate : Row.word d f (slot d j) = (Row.word d f a &&& Row.word d f (flagPin d j)) :=
    value s f
  have hb : flagPin d j < d.limit := Nat.lt_trans s.2.2.2.1 s.2.1
  have hr : 28 < d.limit := Nat.lt_trans g.2.2.1 g.2.1
  rw [next, Row.saved ok f j (slot d j) hj rfl, gate, invert, constant,
    Row.flag typed f _ hr rst, Row.flag typed f _ hb wb, Row.inv, Row.band]

def ports (d : Design) (f : Nat → Nat) (e : Entry) : Sample :=
  ⟨Row.word d f (addrPin d (e.mem+1)), Row.bit d f (flagPin d (e.mem+2)),
   e.shared && Row.bit d f (flagPin d (e.mem+3))⟩

def Stores (d : Design) (rows : FabricReset.Cert.Pages) (f : Nat → Nat) (e : Entry) (x : Sample) :=
  next d rows f (e.mem+1) = x.addr ∧ next d rows f (e.mem+2) = x.en.toNat ∧
    (e.shared = true → next d rows f (e.mem+3) = x.mode.toNat)

def clear (f : Nat → Nat) := (BitVec.ofNat 1 (f 28)).getLsbD 0

theorem clearEq (f : Nat → Nat) (lo : 28 < d.base) (rst : d.named.width 28 = 1) :
    Row.bit d f 28 = clear f := by
  rw [Row.bit, Row.word, Row.first _ _ lo, rst, clear]
  rcases BitVec.eq_zero_or_eq_one (BitVec.ofNat 1 (f 28)) with h|h <;> rw [h] <;> rfl

theorem registers (typed : d.Checked) (ok : Next.Checked d rows)
    (lo : 28 < d.base) (rst : d.named.width 28 = 1) (f : Nat → Nat)
    (e : Entry) (h : check d e = true) :
    Stores d rows f e (capture (clear f) (ports d f e)) := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha := address ok f h.1.1
  have he := flag typed ok f rst h.1.2
  rw [clearEq f lo rst] at ha he
  refine ⟨?_,?_,?_⟩
  · rw [ha]; cases clear f <;> rfl
  · rw [he]; cases clear f <;> rfl
  · intro shared
    have mode : Flag d (e.mem+3) := by simpa [shared] using h.2
    rw [flag typed ok f rst mode,clearEq f lo rst]
    simp only [capture,ports,shared]
    cases clear f <;> rfl
-- Apply all 155 updates to the next state before any later observation.
-- Every address, enable and mode is sampled from the same old valuation.
def install (s : Array Nat) (e : Entry) (x : Sample) :=
  let updated := (s.setIfInBounds (e.mem+1) x.addr).setIfInBounds (e.mem+2) x.en.toNat
  if e.shared then updated.setIfInBounds (e.mem+3) x.mode.toNat else updated

def applyAll (d : Design) (f : Nat → Nat) (es : List Entry) (s : Array Nat) :=
  es.foldl (fun a e => install a e (capture (clear f) (ports d f e))) s

def Updates (d : Design) (rows : FabricReset.Cert.Pages) (es : List Entry) :=
  ∀ (f : Nat → Nat) (e : Entry), e ∈ es → Stores d rows f e (capture (clear f) (ports d f e))

def Installed (d : Design) (rows : FabricReset.Cert.Pages) (es : List Entry) :=
  ∀ f, let s := (edge d rows (regs d f) (pins d f)).2
       applyAll d f es s = s

theorem keep (s : Array Nat) (i x : Nat) (h : s[i]! = x) :
    s.setIfInBounds i x = s := by
  subst x
  apply Array.ext (by simp)
  intro j _ hj
  by_cases e : i = j
  · subst i; simp [hj]
  · exact Array.getElem_setIfInBounds_ne hj e

theorem installed {es : List Entry} (all : Updates d rows es) : Installed d rows es := by
  intro f s
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨ha,he,hm⟩ := all f e (List.mem_cons_self ..)
    have equal : install s e (capture (clear f) (ports d f e)) = s := by
      rw [install,keep s _ _ ha,keep s _ _ he]
      split
      · next shared => exact keep s _ _ (hm shared)
      · rfl
    rw [applyAll,List.foldl_cons,equal]
    exact ih (fun a x hx => all a x (List.mem_cons_of_mem _ hx))

theorem native : Updates PrivateHW.tile PrivateHW.rows hw :=
  fun f e h => registers PrivateHW.checked PrivateHW.drivers (by decide +kernel)
    (by decide +kernel) f e (List.all_eq_true.mp hwSlots e h)

theorem reference : Updates PrivateFIRRTL.tile PrivateFIRRTL.rows firrtl :=
  fun f e h => registers PrivateFIRRTL.checked PrivateFIRRTL.drivers (by decide +kernel)
    (by decide +kernel) f e (List.all_eq_true.mp refSlots e h)

theorem nativeEq : Installed PrivateHW.tile PrivateHW.rows hw := installed native
theorem referenceEq : Installed PrivateFIRRTL.tile PrivateFIRRTL.rows firrtl := installed reference

def Certified : Prop :=
  rawNative = BoomSRAM.hw.map BoomSRAM.Pair.sramSV ∧
  rawReference = BoomSRAM.firrtl.map BoomSRAM.Pair.sramSV ∧
  BoomSRAM.hw.all recognized = true ∧ BoomSRAM.firrtl.all recognized = true ∧
  Ordered true hw ∧ Ordered false firrtl ∧
  Updates PrivateHW.tile PrivateHW.rows hw ∧ Updates PrivateFIRRTL.tile PrivateFIRRTL.rows firrtl ∧
  Installed PrivateHW.tile PrivateHW.rows hw ∧ Installed PrivateFIRRTL.tile PrivateFIRRTL.rows firrtl

theorem checked : Certified :=
  ⟨nativeBytes, referenceBytes, nativePipes, referencePipes, hwOrder, refOrder, native, reference,
    nativeEq, referenceEq⟩

end
end CIRCTSSA.PipeLink
