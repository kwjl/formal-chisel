import Lean.Elab.Command
import BoomFullTrace
import CIRCTMemory
meta import Lean.Elab.Command
meta import Init

/- Pin-level source semantics at the boundary of each private memory.
   The input to these equations is a valuation of parent-module nets,
   not a valuation of the SRAM ports. The expressions below reconstruct
   the entire instantiation, including the spelling of every operand.
   The native-only debug ROB arrays are outside the 96 paired slots. -/
namespace CIRCTSSA.MemorySource
open BoomSRAM (Bytes join lines Shape Physical Words)
open BoomSRAM.Bytes (dec)
set_option maxRecDepth 100000
set_option maxHeartbeats 90000000
set_option genSizeOf false
set_option genInjectivity false
noncomputable section

abbrev Nets := String → Nat

-- Keep the expressions and their evaluation together. In particular the
-- separator counts affect printing only. Values are unsigned bit patterns.
structure Expr where
  text : Bytes
  width : Nat
  eval : Nets → Nat
  decls : Bytes

def blank (n : Nat) : Bytes :=
  let pad := fun k => lines (List.range k) fun _ => (" " : Bytes)
  if n ≥ 100 then join ["\n",pad (n-100)]
  else if n == 0 then " " else pad n

def net (s : String) (w : Nat) : Expr :=
  let decl := if w == 1 then ("" : Bytes) else join ["[",dec (w-1),":0]"]
  ⟨s,w,fun f => f s % 2^w,join [decl,s,";"]⟩

def lit (w v : Nat) : Expr :=
  ⟨join [dec w,"'h",Bytes.digits 16 v],w,fun _ => v,""⟩

def bit (a : Expr) (j : Nat) : Expr :=
  ⟨join [a.text,"[",dec j,"]"],1,fun f => (a.eval f >>> j) % 2,a.decls⟩

def part (a : Expr) (hi lo : Nat) : Expr :=
  let w := hi-lo+1
  ⟨join [a.text,"[",dec hi,":",dec lo,"]"],w,fun f => (a.eval f >>> lo) % 2^w,a.decls⟩

def parens (a : Expr) : Expr := {a with text := join ["(",a.text,")"]}
def anyBit (a : Expr) : Expr :=
  ⟨join ["(|",a.text,")"],1,fun f => if a.eval f == 0 then 0 else 1,a.decls⟩
def complement (a : Expr) : Expr :=
  ⟨join ["~",a.text],a.width,fun f => (2^a.width-1) ^^^ a.eval f,a.decls⟩
def parity (a : Expr) : Expr :=
  ⟨join ["^",a.text],1,fun f => (List.range a.width).foldl
    (fun v j => v ^^^ ((a.eval f >>> j) % 2)) 0,a.decls⟩

def combine (op : Bytes) (fn : Nat → Nat → Nat) (a b : Expr) : Expr :=
  let w := max a.width b.width
  ⟨join [a.text,op,b.text],w,fun f => fn (a.eval f) (b.eval f) % 2^w,a.decls ++ b.decls⟩

def disj (g : Nat) := combine (join [blank g,"| "]) (· ||| ·)
def conj := combine " & " (· &&& ·)
def plus := combine " + " (· + ·)

def mux (g : Nat) (s a b : Expr) : Expr :=
  ⟨join [s.text,blank g,"? ",a.text,blank g,": ",b.text],max a.width b.width,
   fun f => if s.eval f != 0 then a.eval f else b.eval f, s.decls ++ a.decls ++ b.decls⟩

def repeatBits (n : Nat) (a : Expr) : Expr :=
  ⟨join ["{",dec n,"{",a.text,"}}"],n*a.width,
   fun f => (List.range n).foldl (fun v _ => (v <<< a.width) ||| a.eval f) 0,a.decls⟩

def cat (g : Nat) (xs : List Expr) : Expr :=
  ⟨join ["{",join ((xs.map Expr.text).intersperse (join [",",blank g])),"}"],
   (xs.map Expr.width).sum,
   fun f => xs.foldl (fun v a => (v <<< a.width) ||| a.eval f) 0,lines xs Expr.decls⟩

structure Port where
  name : String
  gap : Nat
  arg : Expr

structure Bank where
  owner : String
  leaf : String
  inst : String
  ports : List Port

def bank := Bank.mk

structure Instance where
  path : String
  wiring : Bank

def source (i : Instance) : Bytes :=
  let b := i.wiring
  let pin := fun (p : Port) => join ["    .",p.name,blank p.gap,"(",p.arg.text,")"]
  join [i.path,"\nmodule ",b.owner,"(\n",
    lines b.ports (fun x => x.arg.decls),
    "  ",b.leaf," ",b.inst," (\n",join ((b.ports.map pin).intersperse ",\n"),"\n  );\n"]

-- Structural witnesses for the two pinned designs. Repeated instances use
-- the same local wiring but separate paths, samples and storage.
private def he0 := net "fcClear" 1
private def he1 := net "deq_ptr_value" 1
private def he2 := lit 1 0x1
private def he3 := net "clock" 1
private def he4 := net "_ram_ext_R0_data" 190
private def he5 := net "enq_ptr_value" 1
private def he6 := net "_GEN_0" 1
private def he7 := net "io_enq_bits_opcode" 3
private def he8 := net "io_enq_bits_param" 2
private def he9 := net "io_enq_bits_size" 4
private def he10 := net "io_enq_bits_source" 4
private def he11 := net "io_enq_bits_address" 32
private def he12 := net "io_enq_bits_mask" 16
private def he13 := net "io_enq_bits_data" 128
private def he14 := net "io_enq_bits_corrupt" 1
private def he15 := cat 108 [he7, he8, he9, he10, he11, he12, he13, he14]
private def hb16 := bank "Queue2_TLBundleB_a32d128s4k4z4c" "ram_2x190" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he1⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he4⟩,
    ⟨"W0_addr",0,he5⟩,
    ⟨"W0_en",3,he6⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he15⟩]
private def he17 := net "_ram_ext_R0_data" 147
private def he18 := net "io_enq_bits_sink" 4
private def he19 := net "io_enq_bits_denied" 1
private def he20 := cat 108 [he7, he8, he9, he10, he18, he19, he13, he14]
private def hb21 := bank "Queue2_TLBundleD_a32d128s4k4z4c" "ram_2x147" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he1⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he17⟩,
    ⟨"W0_addr",0,he5⟩,
    ⟨"W0_en",3,he6⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he20⟩]
private def he22 := net "_ram_ext_R0_data" 191
private def he23 := net "io_enq_bits_param" 3
private def he24 := cat 108 [he7, he23, he9, he10, he11, he12, he13, he14]
private def hb25 := bank "Queue2_TLBundleA_a32d128s4k4z4c" "ram_2x191" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he1⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he22⟩,
    ⟨"W0_addr",0,he5⟩,
    ⟨"W0_en",3,he6⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he24⟩]
private def he26 := net "_ram_ext_R0_data" 175
private def he27 := cat 108 [he7, he23, he9, he10, he11, he13, he14]
private def hb28 := bank "Queue2_TLBundleC_a32d128s4k4z4c" "ram_2x175" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he1⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he26⟩,
    ⟨"W0_addr",0,he5⟩,
    ⟨"W0_en",3,he6⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he27⟩]
private def he29 := net "io_deq_bits_sink" 4
private def hb30 := bank "Queue2_TLBundleE_a32d128s4k4z4c" "ram_2x4" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he1⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he29⟩,
    ⟨"W0_addr",0,he5⟩,
    ⟨"W0_en",3,he6⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he18⟩]
private def he31 := net "_ram_ext_R0_data" 189
private def he32 := net "io_enq_bits_source" 3
private def he33 := cat 108 [he7, he8, he9, he32, he11, he12, he13, he14]
private def hb34 := bank "Queue2_TLBundleB_a32d128s3k4z4c" "ram_2x189" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he1⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he31⟩,
    ⟨"W0_addr",0,he5⟩,
    ⟨"W0_en",3,he6⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he33⟩]
private def he35 := net "_ram_ext_R0_data" 146
private def he36 := cat 108 [he7, he8, he9, he32, he18, he19, he13, he14]
private def hb37 := bank "Queue2_TLBundleD_a32d128s3k4z4c" "ram_2x146" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he1⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he35⟩,
    ⟨"W0_addr",0,he5⟩,
    ⟨"W0_en",3,he6⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he36⟩]
private def he38 := cat 108 [he7, he23, he9, he32, he11, he12, he13, he14]
private def hb39 := bank "Queue2_TLBundleA_a32d128s3k4z4c" "ram_2x190" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he1⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he4⟩,
    ⟨"W0_addr",0,he5⟩,
    ⟨"W0_en",3,he6⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he38⟩]
private def he40 := net "_ram_ext_R0_data" 174
private def he41 := cat 108 [he7, he23, he9, he32, he11, he13, he14]
private def hb42 := bank "Queue2_TLBundleC_a32d128s3k4z4c" "ram_2x174" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he1⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he40⟩,
    ⟨"W0_addr",0,he5⟩,
    ⟨"W0_en",3,he6⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he41⟩]
private def he43 := net "_ram_ext_R0_data" 144
private def he44 := net "io_enq_bits_source" 1
private def he45 := cat 108 [he7, he8, he9, he44, he18, he19, he13, he14]
private def hb46 := bank "Queue2_TLBundleD_a32d128s1k4z4u" "ram_2x144" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he1⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he43⟩,
    ⟨"W0_addr",0,he5⟩,
    ⟨"W0_en",3,he6⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he45⟩]
private def he47 := net "_ram_ext_R0_data" 188
private def he48 := cat 108 [he7, he23, he9, he44, he11, he12, he13, he14]
private def hb49 := bank "Queue2_TLBundleA_a32d128s1k4z4u" "ram_2x188" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he1⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he47⟩,
    ⟨"W0_addr",0,he5⟩,
    ⟨"W0_en",3,he6⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he48⟩]
private def he50 := net "io_rrd_read_resps_2_REG" 4
private def he51 := net "_regfile_ext_R0_data" 14
private def he52 := net "io_rrd_read_resps_1_REG" 4
private def he53 := net "_regfile_ext_R1_data" 14
private def he54 := net "io_rrd_read_resps_0_REG" 4
private def he55 := net "_regfile_ext_R2_data" 14
private def he56 := net "io_write_ports_2_bits_addr" 7
private def he57 := part he56 3 0
private def he58 := net "io_write_ports_2_valid" 1
private def he59 := net "io_write_ports_2_bits_data_ldq_idx" 6
private def he60 := net "io_write_ports_2_bits_data_stq_idx" 6
private def he61 := net "io_write_ports_2_bits_data_rxq_idx" 2
private def he62 := cat 108 [he59, he60, he61]
private def he63 := net "io_write_ports_1_bits_addr" 7
private def he64 := part he63 3 0
private def he65 := net "io_write_ports_1_valid" 1
private def he66 := net "io_write_ports_1_bits_data_ldq_idx" 6
private def he67 := net "io_write_ports_1_bits_data_stq_idx" 6
private def he68 := net "io_write_ports_1_bits_data_rxq_idx" 2
private def he69 := cat 108 [he66, he67, he68]
private def he70 := net "io_write_ports_0_bits_addr" 7
private def he71 := part he70 3 0
private def he72 := net "io_write_ports_0_valid" 1
private def he73 := net "io_write_ports_0_bits_data_ldq_idx" 6
private def he74 := net "io_write_ports_0_bits_data_stq_idx" 6
private def he75 := net "io_write_ports_0_bits_data_rxq_idx" 2
private def he76 := cat 108 [he73, he74, he75]
private def hb77 := bank "FullyPortedRF_5" "regfile_16x14" "regfile_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he50⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he51⟩,
    ⟨"R1_addr",0,he52⟩,
    ⟨"R1_en",3,he2⟩,
    ⟨"R1_clk",2,he3⟩,
    ⟨"R1_data",0,he53⟩,
    ⟨"R2_addr",0,he54⟩,
    ⟨"R2_en",3,he2⟩,
    ⟨"R2_clk",2,he3⟩,
    ⟨"R2_data",0,he55⟩,
    ⟨"W0_addr",0,he57⟩,
    ⟨"W0_en",3,he58⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he62⟩,
    ⟨"W1_addr",0,he64⟩,
    ⟨"W1_en",3,he65⟩,
    ⟨"W1_clk",2,he3⟩,
    ⟨"W1_data",106,he69⟩,
    ⟨"W2_addr",0,he71⟩,
    ⟨"W2_en",3,he72⟩,
    ⟨"W2_clk",2,he3⟩,
    ⟨"W2_data",106,he76⟩]
private def he78 := net "deq_ptr_value" 4
private def he79 := net "_ram_ext_R0_data" 72
private def he80 := net "enq_ptr_value" 4
private def he81 := net "_GEN_11" 1
private def he82 := net "io_enq_bits_data" 65
private def he83 := net "io_enq_bits_predicated" 1
private def he84 := net "io_enq_bits_fflags_valid" 1
private def he85 := net "io_enq_bits_fflags_bits" 5
private def he86 := cat 108 [he82, he83, he84, he85]
private def hb87 := bank "BranchKillableQueue_10" "ram_10x72" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he78⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he79⟩,
    ⟨"W0_addr",0,he80⟩,
    ⟨"W0_en",3,he81⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he86⟩]
private def he88 := net "io_rrd_read_resps_2_REG" 7
private def he89 := net "io_rrd_read_resps_2" 65
private def he90 := net "io_rrd_read_resps_1_REG" 7
private def he91 := net "io_rrd_read_resps_1" 65
private def he92 := net "io_rrd_read_resps_0_REG" 7
private def he93 := net "io_rrd_read_resps_0" 65
private def he94 := net "io_write_ports_1_bits_data" 65
private def he95 := net "io_write_ports_0_bits_data" 65
private def hb96 := bank "FullyPortedRF" "regfile_96x65" "regfile_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he88⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he89⟩,
    ⟨"R1_addr",0,he90⟩,
    ⟨"R1_en",3,he2⟩,
    ⟨"R1_clk",2,he3⟩,
    ⟨"R1_data",0,he91⟩,
    ⟨"R2_addr",0,he92⟩,
    ⟨"R2_en",3,he2⟩,
    ⟨"R2_clk",2,he3⟩,
    ⟨"R2_data",0,he93⟩,
    ⟨"W0_addr",0,he63⟩,
    ⟨"W0_en",3,he65⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he94⟩,
    ⟨"W1_addr",0,he70⟩,
    ⟨"W1_en",3,he72⟩,
    ⟨"W1_clk",2,he3⟩,
    ⟨"W1_data",0,he95⟩]
private def he97 := net "io_rrd_read_resps_5_REG" 5
private def he98 := net "io_rrd_read_resps_5" 20
private def he99 := net "io_rrd_read_resps_4_REG" 5
private def he100 := net "io_rrd_read_resps_4" 20
private def he101 := net "io_rrd_read_resps_3_REG" 5
private def he102 := net "io_rrd_read_resps_3" 20
private def he103 := net "io_rrd_read_resps_2_REG" 5
private def he104 := net "io_rrd_read_resps_2" 20
private def he105 := net "io_rrd_read_resps_1_REG" 5
private def he106 := net "io_rrd_read_resps_1" 20
private def he107 := net "io_rrd_read_resps_0_REG" 5
private def he108 := net "io_rrd_read_resps_0" 20
private def he109 := part he56 4 0
private def he110 := net "io_write_ports_2_bits_data" 20
private def he111 := part he63 4 0
private def he112 := net "io_write_ports_1_bits_data" 20
private def he113 := part he70 4 0
private def he114 := net "io_write_ports_0_bits_data" 20
private def hb115 := bank "FullyPortedRF_4" "regfile_32x20" "regfile_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he97⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he98⟩,
    ⟨"R1_addr",0,he99⟩,
    ⟨"R1_en",3,he2⟩,
    ⟨"R1_clk",2,he3⟩,
    ⟨"R1_data",0,he100⟩,
    ⟨"R2_addr",0,he101⟩,
    ⟨"R2_en",3,he2⟩,
    ⟨"R2_clk",2,he3⟩,
    ⟨"R2_data",0,he102⟩,
    ⟨"R3_addr",0,he103⟩,
    ⟨"R3_en",3,he2⟩,
    ⟨"R3_clk",2,he3⟩,
    ⟨"R3_data",0,he104⟩,
    ⟨"R4_addr",0,he105⟩,
    ⟨"R4_en",3,he2⟩,
    ⟨"R4_clk",2,he3⟩,
    ⟨"R4_data",0,he106⟩,
    ⟨"R5_addr",0,he107⟩,
    ⟨"R5_en",3,he2⟩,
    ⟨"R5_clk",2,he3⟩,
    ⟨"R5_data",0,he108⟩,
    ⟨"W0_addr",0,he109⟩,
    ⟨"W0_en",3,he58⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he110⟩,
    ⟨"W1_addr",0,he111⟩,
    ⟨"W1_en",3,he65⟩,
    ⟨"W1_clk",2,he3⟩,
    ⟨"W1_data",0,he112⟩,
    ⟨"W2_addr",0,he113⟩,
    ⟨"W2_en",3,he72⟩,
    ⟨"W2_clk",2,he3⟩,
    ⟨"W2_data",0,he114⟩]
private def he116 := net "io_rrd_read_resps_5_REG" 6
private def he117 := net "io_rrd_read_resps_5" 64
private def he118 := net "io_rrd_read_resps_4_REG" 6
private def he119 := net "io_rrd_read_resps_4" 64
private def he120 := net "io_rrd_read_resps_3_REG" 6
private def he121 := net "io_rrd_read_resps_3" 64
private def he122 := net "io_rrd_read_resps_2_REG" 6
private def he123 := net "io_rrd_read_resps_2" 64
private def he124 := net "io_rrd_read_resps_1_REG" 6
private def he125 := net "io_rrd_read_resps_1" 64
private def he126 := net "io_rrd_read_resps_0_REG" 6
private def he127 := net "io_rrd_read_resps_0" 64
private def he128 := net "io_write_ports_4_bits_addr" 7
private def he129 := part he128 5 0
private def he130 := net "io_write_ports_4_valid" 1
private def he131 := net "io_write_ports_4_bits_data" 64
private def he132 := net "io_write_ports_3_bits_addr" 7
private def he133 := part he132 5 0
private def he134 := net "io_write_ports_3_valid" 1
private def he135 := net "io_write_ports_3_bits_data" 64
private def he136 := part he56 5 0
private def he137 := net "io_write_ports_2_bits_data" 64
private def he138 := part he63 5 0
private def he139 := net "io_write_ports_1_bits_data" 64
private def he140 := part he70 5 0
private def he141 := net "io_write_ports_0_bits_data" 64
private def hb142 := bank "FullyPortedRF_1" "regfile_50x64" "regfile_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he116⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he117⟩,
    ⟨"R1_addr",0,he118⟩,
    ⟨"R1_en",3,he2⟩,
    ⟨"R1_clk",2,he3⟩,
    ⟨"R1_data",0,he119⟩,
    ⟨"R2_addr",0,he120⟩,
    ⟨"R2_en",3,he2⟩,
    ⟨"R2_clk",2,he3⟩,
    ⟨"R2_data",0,he121⟩,
    ⟨"R3_addr",0,he122⟩,
    ⟨"R3_en",3,he2⟩,
    ⟨"R3_clk",2,he3⟩,
    ⟨"R3_data",0,he123⟩,
    ⟨"R4_addr",0,he124⟩,
    ⟨"R4_en",3,he2⟩,
    ⟨"R4_clk",2,he3⟩,
    ⟨"R4_data",0,he125⟩,
    ⟨"R5_addr",0,he126⟩,
    ⟨"R5_en",3,he2⟩,
    ⟨"R5_clk",2,he3⟩,
    ⟨"R5_data",0,he127⟩,
    ⟨"W0_addr",0,he129⟩,
    ⟨"W0_en",3,he130⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he131⟩,
    ⟨"W1_addr",0,he133⟩,
    ⟨"W1_en",3,he134⟩,
    ⟨"W1_clk",2,he3⟩,
    ⟨"W1_data",0,he135⟩,
    ⟨"W2_addr",0,he136⟩,
    ⟨"W2_en",3,he58⟩,
    ⟨"W2_clk",2,he3⟩,
    ⟨"W2_data",0,he137⟩,
    ⟨"W3_addr",0,he138⟩,
    ⟨"W3_en",3,he65⟩,
    ⟨"W3_clk",2,he3⟩,
    ⟨"W3_data",0,he139⟩,
    ⟨"W4_addr",0,he140⟩,
    ⟨"W4_en",3,he72⟩,
    ⟨"W4_clk",2,he3⟩,
    ⟨"W4_data",0,he141⟩]
private def he143 := net "io_rrd_read_resps_2" 1
private def he144 := net "io_rrd_read_resps_1" 1
private def he145 := net "io_rrd_read_resps_0" 1
private def he146 := net "io_write_ports_0_bits_data" 1
private def hb147 := bank "FullyPortedRF_3" "regfile_32x1" "regfile_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he103⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he143⟩,
    ⟨"R1_addr",0,he105⟩,
    ⟨"R1_en",3,he2⟩,
    ⟨"R1_clk",2,he3⟩,
    ⟨"R1_data",0,he144⟩,
    ⟨"R2_addr",0,he107⟩,
    ⟨"R2_en",3,he2⟩,
    ⟨"R2_clk",2,he3⟩,
    ⟨"R2_data",0,he145⟩,
    ⟨"W0_addr",0,he113⟩,
    ⟨"W0_en",3,he72⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he146⟩]
private def he148 := net "_GEN_2059" 5
private def he149 := net "_rob_compact_uop_mem_ext_R0_data" 90
private def he150 := net "rob_tail" 5
private def he151 := net "io_enq_uops_2_is_fencei" 1
private def he152 := net "io_enq_uops_2_ftq_idx" 5
private def he153 := net "io_enq_uops_2_uses_ldq" 1
private def he154 := net "io_enq_uops_2_uses_stq" 1
private def he155 := net "io_enq_uops_2_dst_rtype" 2
private def he156 := net "io_enq_uops_2_ldst" 6
private def he157 := net "io_enq_uops_2_pdst" 7
private def he158 := net "io_enq_uops_2_stale_pdst" 7
private def he159 := net "io_enq_uops_1_is_fencei" 1
private def he160 := net "io_enq_uops_1_ftq_idx" 5
private def he161 := net "io_enq_uops_1_uses_ldq" 1
private def he162 := net "io_enq_uops_1_uses_stq" 1
private def he163 := net "io_enq_uops_1_dst_rtype" 2
private def he164 := net "io_enq_uops_1_ldst" 6
private def he165 := net "io_enq_uops_1_pdst" 7
private def he166 := net "io_enq_uops_1_stale_pdst" 7
private def he167 := net "io_enq_uops_0_is_fencei" 1
private def he168 := net "io_enq_uops_0_ftq_idx" 5
private def he169 := net "io_enq_uops_0_uses_ldq" 1
private def he170 := net "io_enq_uops_0_uses_stq" 1
private def he171 := net "io_enq_uops_0_dst_rtype" 2
private def he172 := net "io_enq_uops_0_ldst" 6
private def he173 := net "io_enq_uops_0_pdst" 7
private def he174 := net "io_enq_uops_0_stale_pdst" 7
private def he175 := cat 108 [he151, he152, he153, he154, he155, he156, he157, he158, he159, he160, he161, he162, he163, he164, he165, he166, he167, he168, he169, he170, he171, he172, he173, he174]
private def he176 := net "_GEN_2194" 3
private def hb177 := bank "Rob" "rob_compact_uop_mem_32x90" "rob_compact_uop_mem_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he148⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he149⟩,
    ⟨"W0_addr",0,he150⟩,
    ⟨"W0_en",3,he2⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he175⟩,
    ⟨"W0_mask",0,he176⟩]
private def he178 := net "deq_ptr_value" 3
private def he179 := net "enq_ptr_value" 3
private def he180 := net "_GEN_8" 1
private def hb181 := bank "BranchKillableQueue_9" "ram_8x72" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he178⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he79⟩,
    ⟨"W0_addr",0,he179⟩,
    ⟨"W0_en",3,he180⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he86⟩]
private def he182 := net "io_read_0_bits_addr" 12
private def he183 := part he182 11 4
private def he184 := net "io_read_0_valid" 1
private def he185 := net "_array_0_0_ext_R0_data" 128
private def he186 := net "io_write_bits_addr" 12
private def he187 := part he186 11 4
private def he188 := net "io_write_bits_way_en" 8
private def he189 := bit he188 0
private def he190 := net "io_write_valid" 1
private def he191 := conj he189 he190
private def he192 := net "io_write_bits_data" 128
private def he193 := net "io_write_bits_wmask" 2
private def hb194 := bank "BoomDuplicatedDataArray" "array_256x128" "array_0_0_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he183⟩,
    ⟨"R0_en",3,he184⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he185⟩,
    ⟨"W0_addr",0,he187⟩,
    ⟨"W0_en",3,he191⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he192⟩,
    ⟨"W0_mask",0,he193⟩]
private def he195 := net "_array_1_0_ext_R0_data" 128
private def he196 := bit he188 1
private def he197 := conj he196 he190
private def hb198 := bank "BoomDuplicatedDataArray" "array_256x128" "array_1_0_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he183⟩,
    ⟨"R0_en",3,he184⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he195⟩,
    ⟨"W0_addr",0,he187⟩,
    ⟨"W0_en",3,he197⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he192⟩,
    ⟨"W0_mask",0,he193⟩]
private def he199 := net "_array_2_0_ext_R0_data" 128
private def he200 := bit he188 2
private def he201 := conj he200 he190
private def hb202 := bank "BoomDuplicatedDataArray" "array_256x128" "array_2_0_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he183⟩,
    ⟨"R0_en",3,he184⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he199⟩,
    ⟨"W0_addr",0,he187⟩,
    ⟨"W0_en",3,he201⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he192⟩,
    ⟨"W0_mask",0,he193⟩]
private def he203 := net "_array_3_0_ext_R0_data" 128
private def he204 := bit he188 3
private def he205 := conj he204 he190
private def hb206 := bank "BoomDuplicatedDataArray" "array_256x128" "array_3_0_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he183⟩,
    ⟨"R0_en",3,he184⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he203⟩,
    ⟨"W0_addr",0,he187⟩,
    ⟨"W0_en",3,he205⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he192⟩,
    ⟨"W0_mask",0,he193⟩]
private def he207 := net "_array_4_0_ext_R0_data" 128
private def he208 := bit he188 4
private def he209 := conj he208 he190
private def hb210 := bank "BoomDuplicatedDataArray" "array_256x128" "array_4_0_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he183⟩,
    ⟨"R0_en",3,he184⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he207⟩,
    ⟨"W0_addr",0,he187⟩,
    ⟨"W0_en",3,he209⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he192⟩,
    ⟨"W0_mask",0,he193⟩]
private def he211 := net "_array_5_0_ext_R0_data" 128
private def he212 := bit he188 5
private def he213 := conj he212 he190
private def hb214 := bank "BoomDuplicatedDataArray" "array_256x128" "array_5_0_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he183⟩,
    ⟨"R0_en",3,he184⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he211⟩,
    ⟨"W0_addr",0,he187⟩,
    ⟨"W0_en",3,he213⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he192⟩,
    ⟨"W0_mask",0,he193⟩]
private def he215 := net "_array_6_0_ext_R0_data" 128
private def he216 := bit he188 6
private def he217 := conj he216 he190
private def hb218 := bank "BoomDuplicatedDataArray" "array_256x128" "array_6_0_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he183⟩,
    ⟨"R0_en",3,he184⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he215⟩,
    ⟨"W0_addr",0,he187⟩,
    ⟨"W0_en",3,he217⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he192⟩,
    ⟨"W0_mask",0,he193⟩]
private def he219 := net "_array_7_0_ext_R0_data" 128
private def he220 := bit he188 7
private def he221 := conj he220 he190
private def hb222 := bank "BoomDuplicatedDataArray" "array_256x128" "array_7_0_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he183⟩,
    ⟨"R0_en",3,he184⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he219⟩,
    ⟨"W0_addr",0,he187⟩,
    ⟨"W0_en",3,he221⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he192⟩,
    ⟨"W0_mask",0,he193⟩]
private def he223 := net "_GEN_2" 1
private def he224 := net "_GEN_3" 6
private def he225 := net "io_read_bits_idx" 6
private def he226 := mux 0 he223 he224 he225
private def he227 := net "_GEN" 1
private def he228 := disj 0 he227 he223
private def he229 := net "_GEN_1" 2
private def he230 := net "_GEN_0" 20
private def he231 := cat 108 [he229, he230, he229, he230, he229, he230, he229, he230, he229, he230, he229, he230, he229, he230, he229, he230]
private def he232 := net "_tag_array_ext_RW0_rdata" 176
private def he233 := net "_rst_cnt_6" 1
private def he234 := complement he233
private def he235 := lit 8 0xFF
private def he236 := mux 0 he234 he235 he188
private def hb237 := bank "L1MetadataArray" "tag_array_64x176" "tag_array_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"RW0_addr",2,he226⟩,
    ⟨"RW0_en",4,he228⟩,
    ⟨"RW0_clk",3,he3⟩,
    ⟨"RW0_wmode",0,he223⟩,
    ⟨"RW0_wdata",106,he231⟩,
    ⟨"RW0_rdata",0,he232⟩,
    ⟨"RW0_wmask",0,he236⟩]
private def he238 := net "_ram_ext_R0_data" 141
private def he239 := net "_GEN_16" 1
private def he240 := net "io_enq_bits_addr" 40
private def he241 := net "io_enq_bits_data" 64
private def he242 := net "io_enq_bits_is_hella" 1
private def he243 := net "io_enq_bits_tag_match" 1
private def he244 := net "io_enq_bits_old_meta_coh_state" 2
private def he245 := net "io_enq_bits_old_meta_tag" 20
private def he246 := net "io_enq_bits_way_en" 8
private def he247 := net "io_enq_bits_sdq_id" 5
private def he248 := cat 108 [he240, he241, he242, he243, he244, he245, he246, he247]
private def hb249 := bank "BranchKillableQueue" "ram_15x141" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he78⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he238⟩,
    ⟨"W0_addr",0,he80⟩,
    ⟨"W0_en",3,he239⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he248⟩]
private def he250 := net "deq_ptr_value" 2
private def he251 := net "_ram_ext_R0_data" 65
private def he252 := net "enq_ptr_value" 2
private def he253 := net "_GEN_4" 1
private def he254 := cat 0 [he241, he242]
private def hb255 := bank "BranchKillableQueue_8" "ram_4x65" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he250⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he251⟩,
    ⟨"W0_addr",0,he252⟩,
    ⟨"W0_en",3,he253⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he254⟩]
private def he256 := net "_replay_arb_io_out_bits_sdq_id" 5
private def he257 := net "io_replay_bits_data" 64
private def he258 := net "_GEN_51" 5
private def he259 := net "_GEN_28" 1
private def he260 := net "io_req_0_bits_data" 64
private def hb261 := bank "BoomMSHRFile" "sdq_17x64" "sdq_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he256⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he257⟩,
    ⟨"W0_addr",0,he258⟩,
    ⟨"W0_en",3,he259⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he260⟩]
private def he262 := net "_GEN_47" 1
private def he263 := net "_GEN_45" 8
private def he264 := net "_io_f0_pc_14to7_6" 8
private def he265 := mux 0 he262 he263 he264
private def he266 := net "_GEN_46" 1
private def he267 := disj 0 he266 he262
private def he268 := net "_GEN_44" 2
private def he269 := net "_GEN_43" 2
private def he270 := net "_GEN_42" 2
private def he271 := net "_GEN_41" 2
private def he272 := cat 0 [he268, he269, he270, he271]
private def he273 := net "_bim_col_0_ext_RW0_rdata" 8
private def he274 := net "_GEN_93" 4
private def hb275 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_0_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"RW0_addr",2,he265⟩,
    ⟨"RW0_en",4,he267⟩,
    ⟨"RW0_clk",3,he3⟩,
    ⟨"RW0_wmode",0,he262⟩,
    ⟨"RW0_wdata",0,he272⟩,
    ⟨"RW0_rdata",0,he273⟩,
    ⟨"RW0_wmask",0,he274⟩]
private def he276 := net "_GEN_40" 1
private def he277 := net "_io_f0_pc_14to7_5" 8
private def he278 := mux 0 he276 he263 he277
private def he279 := net "_GEN_39" 1
private def he280 := disj 0 he279 he276
private def he281 := net "_GEN_38" 2
private def he282 := net "_GEN_37" 2
private def he283 := net "_GEN_36" 2
private def he284 := net "_GEN_35" 2
private def he285 := cat 0 [he281, he282, he283, he284]
private def he286 := net "_bim_col_1_ext_RW0_rdata" 8
private def hb287 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_1_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"RW0_addr",2,he278⟩,
    ⟨"RW0_en",4,he280⟩,
    ⟨"RW0_clk",3,he3⟩,
    ⟨"RW0_wmode",0,he276⟩,
    ⟨"RW0_wdata",0,he285⟩,
    ⟨"RW0_rdata",0,he286⟩,
    ⟨"RW0_wmask",0,he274⟩]
private def he288 := net "_GEN_34" 1
private def he289 := net "_io_f0_pc_14to7_4" 8
private def he290 := mux 0 he288 he263 he289
private def he291 := net "_GEN_33" 1
private def he292 := disj 0 he291 he288
private def he293 := net "_GEN_32" 2
private def he294 := net "_GEN_31" 2
private def he295 := net "_GEN_30" 2
private def he296 := net "_GEN_29" 2
private def he297 := cat 0 [he293, he294, he295, he296]
private def he298 := net "_bim_col_2_ext_RW0_rdata" 8
private def hb299 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_2_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"RW0_addr",2,he290⟩,
    ⟨"RW0_en",4,he292⟩,
    ⟨"RW0_clk",3,he3⟩,
    ⟨"RW0_wmode",0,he288⟩,
    ⟨"RW0_wdata",0,he297⟩,
    ⟨"RW0_rdata",0,he298⟩,
    ⟨"RW0_wmask",0,he274⟩]
private def he300 := net "_io_f0_pc_14to7_3" 8
private def he301 := mux 0 he259 he263 he300
private def he302 := net "_GEN_27" 1
private def he303 := disj 0 he302 he259
private def he304 := net "_GEN_26" 2
private def he305 := net "_GEN_25" 2
private def he306 := net "_GEN_24" 2
private def he307 := net "_GEN_23" 2
private def he308 := cat 0 [he304, he305, he306, he307]
private def he309 := net "_bim_col_3_ext_RW0_rdata" 8
private def hb310 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_3_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"RW0_addr",2,he301⟩,
    ⟨"RW0_en",4,he303⟩,
    ⟨"RW0_clk",3,he3⟩,
    ⟨"RW0_wmode",0,he259⟩,
    ⟨"RW0_wdata",0,he308⟩,
    ⟨"RW0_rdata",0,he309⟩,
    ⟨"RW0_wmask",0,he274⟩]
private def he311 := net "_GEN_22" 1
private def he312 := net "_io_f0_pc_14to7_2" 8
private def he313 := mux 0 he311 he263 he312
private def he314 := net "_GEN_21" 1
private def he315 := disj 0 he314 he311
private def he316 := net "_GEN_20" 2
private def he317 := net "_GEN_19" 2
private def he318 := net "_GEN_18" 2
private def he319 := net "_GEN_17" 2
private def he320 := cat 0 [he316, he317, he318, he319]
private def he321 := net "_bim_col_4_ext_RW0_rdata" 8
private def hb322 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_4_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"RW0_addr",2,he313⟩,
    ⟨"RW0_en",4,he315⟩,
    ⟨"RW0_clk",3,he3⟩,
    ⟨"RW0_wmode",0,he311⟩,
    ⟨"RW0_wdata",0,he320⟩,
    ⟨"RW0_rdata",0,he321⟩,
    ⟨"RW0_wmask",0,he274⟩]
private def he323 := net "_io_f0_pc_14to7_1" 8
private def he324 := mux 0 he239 he263 he323
private def he325 := net "_GEN_15" 1
private def he326 := disj 0 he325 he239
private def he327 := net "_GEN_14" 2
private def he328 := net "_GEN_13" 2
private def he329 := net "_GEN_12" 2
private def he330 := net "_GEN_11" 2
private def he331 := cat 0 [he327, he328, he329, he330]
private def he332 := net "_bim_col_5_ext_RW0_rdata" 8
private def hb333 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_5_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"RW0_addr",2,he324⟩,
    ⟨"RW0_en",4,he326⟩,
    ⟨"RW0_clk",3,he3⟩,
    ⟨"RW0_wmode",0,he239⟩,
    ⟨"RW0_wdata",0,he331⟩,
    ⟨"RW0_rdata",0,he332⟩,
    ⟨"RW0_wmask",0,he274⟩]
private def he334 := net "_GEN_10" 1
private def he335 := net "_io_f0_pc_14to7_0" 8
private def he336 := mux 0 he334 he263 he335
private def he337 := net "_GEN_9" 1
private def he338 := disj 0 he337 he334
private def he339 := net "_GEN_8" 2
private def he340 := net "_GEN_7" 2
private def he341 := net "_GEN_6" 2
private def he342 := net "_GEN_5" 2
private def he343 := cat 0 [he339, he340, he341, he342]
private def he344 := net "_bim_col_6_ext_RW0_rdata" 8
private def hb345 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_6_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"RW0_addr",2,he336⟩,
    ⟨"RW0_en",4,he338⟩,
    ⟨"RW0_clk",3,he3⟩,
    ⟨"RW0_wmode",0,he334⟩,
    ⟨"RW0_wdata",0,he343⟩,
    ⟨"RW0_rdata",0,he344⟩,
    ⟨"RW0_wmask",0,he274⟩]
private def he346 := net "_io_f0_pc_14to7" 8
private def he347 := mux 0 he253 he263 he346
private def he348 := net "_GEN_3" 1
private def he349 := disj 0 he348 he253
private def he350 := net "_GEN_2" 2
private def he351 := net "_GEN_0" 2
private def he352 := net "_GEN" 2
private def he353 := cat 0 [he350, he229, he351, he352]
private def he354 := net "_bim_col_7_ext_RW0_rdata" 8
private def hb355 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_7_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"RW0_addr",2,he347⟩,
    ⟨"RW0_en",4,he349⟩,
    ⟨"RW0_clk",3,he3⟩,
    ⟨"RW0_wmode",0,he253⟩,
    ⟨"RW0_wdata",0,he353⟩,
    ⟨"RW0_rdata",0,he354⟩,
    ⟨"RW0_wmask",0,he274⟩]
private def he356 := net "io_f0_pc" 40
private def he357 := part he356 10 4
private def he358 := net "io_f0_valid" 1
private def he359 := net "_btb_data_way_0_ext_R0_data" 56
private def he360 := net "_GEN_63" 7
private def he361 := net "_GEN_64" 1
private def he362 := net "_GEN_14" 14
private def he363 := net "_GEN_13" 14
private def he364 := net "_GEN_12" 14
private def he365 := net "_GEN_11" 14
private def he366 := cat 0 [he362, he363, he364, he365]
private def he367 := net "_GEN_67" 4
private def hb368 := bank "BTBBranchPredictorBank" "btb_data_way_128x56" "btb_data_way_0_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he357⟩,
    ⟨"R0_en",3,he358⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he359⟩,
    ⟨"W0_addr",0,he360⟩,
    ⟨"W0_en",3,he361⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he366⟩,
    ⟨"W0_mask",0,he367⟩]
private def he369 := net "_btb_data_way_1_ext_R0_data" 56
private def he370 := net "_GEN_71" 1
private def he371 := net "_GEN_10" 14
private def he372 := net "_GEN_9" 14
private def he373 := net "_GEN_8" 14
private def he374 := net "_GEN_7" 14
private def he375 := cat 0 [he371, he372, he373, he374]
private def hb376 := bank "BTBBranchPredictorBank" "btb_data_way_128x56" "btb_data_way_1_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he357⟩,
    ⟨"R0_en",3,he358⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he369⟩,
    ⟨"W0_addr",0,he360⟩,
    ⟨"W0_en",3,he370⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he375⟩,
    ⟨"W0_mask",0,he367⟩]
private def he377 := net "_btb_ebtb_ext_R0_data" 40
private def he378 := net "s1_update_idx" 36
private def he379 := part he378 6 0
private def he380 := net "_GEN_66" 4
private def he381 := anyBit he380
private def he382 := net "_GEN_69" 1
private def he383 := conj he381 he382
private def he384 := net "s1_update_bits_target" 40
private def hb385 := bank "BTBBranchPredictorBank" "btb_ebtb_128x40" "btb_ebtb_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he357⟩,
    ⟨"R0_en",3,he358⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he377⟩,
    ⟨"W0_addr",0,he379⟩,
    ⟨"W0_en",3,he383⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he384⟩]
private def he386 := net "_btb_meta_way_0_ext_R0_data" 120
private def he387 := net "_GEN_6" 30
private def he388 := net "_GEN_5" 30
private def he389 := net "_GEN_4" 30
private def he390 := net "_GEN_3" 30
private def he391 := cat 0 [he387, he388, he389, he390]
private def he392 := net "_GEN_72" 4
private def hb393 := bank "BTBBranchPredictorBank" "btb_meta_way_128x120" "btb_meta_way_0_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he357⟩,
    ⟨"R0_en",3,he358⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he386⟩,
    ⟨"W0_addr",0,he360⟩,
    ⟨"W0_en",3,he361⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he391⟩,
    ⟨"W0_mask",0,he392⟩]
private def he394 := net "_btb_meta_way_1_ext_R0_data" 120
private def he395 := net "_GEN_2" 30
private def he396 := net "_GEN_1" 30
private def he397 := net "_GEN_0" 30
private def he398 := net "_GEN" 30
private def he399 := cat 0 [he395, he396, he397, he398]
private def hb400 := bank "BTBBranchPredictorBank" "btb_meta_way_128x120" "btb_meta_way_1_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he357⟩,
    ⟨"R0_en",3,he358⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he394⟩,
    ⟨"W0_addr",0,he360⟩,
    ⟨"W0_en",3,he370⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he399⟩,
    ⟨"W0_mask",0,he392⟩]
private def he401 := net "_GEN_37" 7
private def he402 := net "io_f1_req_valid" 1
private def he403 := net "_tage_table_2_ext_R0_data" 44
private def he404 := net "doing_reset" 1
private def he405 := net "reset_idx" 7
private def he406 := net "_GEN_20" 7
private def he407 := mux 0 he404 he405 he406
private def he408 := net "_GEN_10" 11
private def he409 := net "_GEN_9" 11
private def he410 := net "_GEN_8" 11
private def he411 := net "_GEN_7" 11
private def he412 := cat 0 [he408, he409, he410, he411]
private def he413 := lit 4 0xF
private def he414 := net "io_update_mask_3" 1
private def he415 := net "io_update_mask_2" 1
private def he416 := net "io_update_mask_1" 1
private def he417 := net "io_update_mask_0" 1
private def he418 := cat 0 [he414, he415, he416, he417]
private def he419 := mux 109 he404 he413 he418
private def hb420 := bank "TageTable" "tage_table_128x44" "tage_table_2_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he401⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he403⟩,
    ⟨"W0_addr",0,he407⟩,
    ⟨"W0_en",3,he311⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he412⟩,
    ⟨"W0_mask",106,he419⟩]
private def he421 := net "_tage_u_2_ext_R0_data" 8
private def he422 := net "_GEN_38" 1
private def he423 := net "clear_u_ctr" 19
private def he424 := part he423 17 11
private def he425 := mux 0 he422 he424 he406
private def he426 := mux 0 he404 he405 he425
private def he427 := net "io_update_u_mask_0" 1
private def he428 := disj 0 he279 he427
private def he429 := net "io_update_u_mask_1" 1
private def he430 := disj 0 he428 he429
private def he431 := net "io_update_u_mask_2" 1
private def he432 := disj 0 he430 he431
private def he433 := net "io_update_u_mask_3" 1
private def he434 := disj 107 he432 he433
private def he435 := net "_GEN_6" 1
private def he436 := net "_GEN_5" 1
private def he437 := net "_GEN_1" 1
private def he438 := cat 0 [he435, he436, he253, he348, he223, he437, he6, he227]
private def he439 := bit he423 18
private def he440 := parens he439
private def he441 := complement he440
private def he442 := cat 116 [he439, he441, he439, he441, he439, he441, he439, he441]
private def he443 := repeatBits 2 he433
private def he444 := repeatBits 2 he431
private def he445 := repeatBits 2 he429
private def he446 := repeatBits 2 he427
private def he447 := cat 116 [he443, he444, he445, he446]
private def he448 := mux 113 he422 he442 he447
private def he449 := mux 109 he404 he235 he448
private def hb450 := bank "TageTable" "tage_u_128x8" "tage_u_2_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he401⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he421⟩,
    ⟨"W0_addr",0,he426⟩,
    ⟨"W0_en",106,he434⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he438⟩,
    ⟨"W0_mask",106,he449⟩]
private def he451 := net "_tage_table_4_ext_R0_data" 44
private def hb452 := bank "TageTable_1" "tage_table_128x44" "tage_table_4_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he401⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he451⟩,
    ⟨"W0_addr",0,he407⟩,
    ⟨"W0_en",3,he311⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he412⟩,
    ⟨"W0_mask",106,he419⟩]
private def he453 := net "_tage_u_4_ext_R0_data" 8
private def hb454 := bank "TageTable_1" "tage_u_128x8" "tage_u_4_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he401⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he453⟩,
    ⟨"W0_addr",0,he426⟩,
    ⟨"W0_en",106,he434⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he438⟩,
    ⟨"W0_mask",106,he449⟩]
private def he455 := net "_GEN_35" 8
private def he456 := net "_tage_table_8_ext_R0_data" 48
private def he457 := net "reset_idx" 8
private def he458 := net "_GEN_20" 8
private def he459 := mux 0 he404 he457 he458
private def he460 := net "_GEN_10" 12
private def he461 := net "_GEN_9" 12
private def he462 := net "_GEN_8" 12
private def he463 := net "_GEN_7" 12
private def he464 := cat 0 [he460, he461, he462, he463]
private def hb465 := bank "TageTable_2" "tage_table_256x48" "tage_table_8_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he455⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he456⟩,
    ⟨"W0_addr",0,he459⟩,
    ⟨"W0_en",3,he311⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he464⟩,
    ⟨"W0_mask",106,he419⟩]
private def he466 := net "_tage_u_8_ext_R0_data" 8
private def he467 := net "_GEN_36" 1
private def he468 := net "clear_u_ctr" 20
private def he469 := part he468 18 11
private def he470 := mux 0 he467 he469 he458
private def he471 := mux 0 he404 he457 he470
private def he472 := net "_GEN_37" 1
private def he473 := disj 0 he472 he427
private def he474 := disj 0 he473 he429
private def he475 := disj 0 he474 he431
private def he476 := disj 107 he475 he433
private def he477 := bit he468 19
private def he478 := parens he477
private def he479 := complement he478
private def he480 := cat 116 [he477, he479, he477, he479, he477, he479, he477, he479]
private def he481 := mux 113 he467 he480 he447
private def he482 := mux 109 he404 he235 he481
private def hb483 := bank "TageTable_2" "tage_u_256x8" "tage_u_8_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he455⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he466⟩,
    ⟨"W0_addr",0,he471⟩,
    ⟨"W0_en",106,he476⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he438⟩,
    ⟨"W0_mask",106,he482⟩]
private def he484 := net "_GEN_37" 8
private def he485 := net "_tage_table_16_ext_R0_data" 48
private def hb486 := bank "TageTable_3" "tage_table_256x48" "tage_table_16_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he484⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he485⟩,
    ⟨"W0_addr",0,he459⟩,
    ⟨"W0_en",3,he311⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he464⟩,
    ⟨"W0_mask",106,he419⟩]
private def he487 := net "_tage_u_16_ext_R0_data" 8
private def he488 := mux 0 he422 he469 he458
private def he489 := mux 0 he404 he457 he488
private def he490 := mux 113 he422 he480 he447
private def he491 := mux 109 he404 he235 he490
private def hb492 := bank "TageTable_3" "tage_u_256x8" "tage_u_16_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he484⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he487⟩,
    ⟨"W0_addr",0,he489⟩,
    ⟨"W0_en",106,he434⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he438⟩,
    ⟨"W0_mask",106,he491⟩]
private def he493 := net "_GEN_35" 7
private def he494 := net "_tage_table_32_ext_R0_data" 52
private def he495 := net "_GEN_10" 13
private def he496 := net "_GEN_9" 13
private def he497 := net "_GEN_8" 13
private def he498 := net "_GEN_7" 13
private def he499 := cat 0 [he495, he496, he497, he498]
private def hb500 := bank "TageTable_4" "tage_table_128x52" "tage_table_32_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he493⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he494⟩,
    ⟨"W0_addr",0,he407⟩,
    ⟨"W0_en",3,he311⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he499⟩,
    ⟨"W0_mask",106,he419⟩]
private def he501 := net "_tage_u_32_ext_R0_data" 8
private def he502 := mux 0 he467 he424 he406
private def he503 := mux 0 he404 he405 he502
private def he504 := mux 113 he467 he442 he447
private def he505 := mux 109 he404 he235 he504
private def hb506 := bank "TageTable_4" "tage_u_128x8" "tage_u_32_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he493⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he501⟩,
    ⟨"W0_addr",0,he503⟩,
    ⟨"W0_en",106,he476⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he438⟩,
    ⟨"W0_mask",106,he505⟩]
private def he507 := net "_tage_table_64_ext_R0_data" 52
private def hb508 := bank "TageTable_5" "tage_table_128x52" "tage_table_64_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he493⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he507⟩,
    ⟨"W0_addr",0,he407⟩,
    ⟨"W0_en",3,he311⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he499⟩,
    ⟨"W0_mask",106,he419⟩]
private def he509 := net "_tage_u_64_ext_R0_data" 8
private def hb510 := bank "TageTable_5" "tage_u_128x8" "tage_u_64_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he493⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he509⟩,
    ⟨"W0_addr",0,he503⟩,
    ⟨"W0_en",106,he476⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he438⟩,
    ⟨"W0_mask",106,he505⟩]
private def hb511 := bank "TageTable_6" "tage_table_128x44" "tage_table_2_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he401⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he403⟩,
    ⟨"W0_addr",0,he407⟩,
    ⟨"W0_en",3,he311⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he412⟩,
    ⟨"W0_mask",106,he419⟩]
private def hb512 := bank "TageTable_6" "tage_u_128x8" "tage_u_2_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he401⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he421⟩,
    ⟨"W0_addr",0,he426⟩,
    ⟨"W0_en",106,he434⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he438⟩,
    ⟨"W0_mask",106,he449⟩]
private def hb513 := bank "TageTable_7" "tage_table_128x44" "tage_table_4_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he401⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he451⟩,
    ⟨"W0_addr",0,he407⟩,
    ⟨"W0_en",3,he311⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he412⟩,
    ⟨"W0_mask",106,he419⟩]
private def hb514 := bank "TageTable_7" "tage_u_128x8" "tage_u_4_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he401⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he453⟩,
    ⟨"W0_addr",0,he426⟩,
    ⟨"W0_en",106,he434⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he438⟩,
    ⟨"W0_mask",106,he449⟩]
private def hb515 := bank "TageTable_8" "tage_table_256x48" "tage_table_8_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he455⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he456⟩,
    ⟨"W0_addr",0,he459⟩,
    ⟨"W0_en",3,he311⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he464⟩,
    ⟨"W0_mask",106,he419⟩]
private def hb516 := bank "TageTable_8" "tage_u_256x8" "tage_u_8_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he455⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he466⟩,
    ⟨"W0_addr",0,he471⟩,
    ⟨"W0_en",106,he476⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he438⟩,
    ⟨"W0_mask",106,he482⟩]
private def hb517 := bank "TageTable_9" "tage_table_256x48" "tage_table_16_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he484⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he485⟩,
    ⟨"W0_addr",0,he459⟩,
    ⟨"W0_en",3,he311⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he464⟩,
    ⟨"W0_mask",106,he419⟩]
private def hb518 := bank "TageTable_9" "tage_u_256x8" "tage_u_16_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he484⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he487⟩,
    ⟨"W0_addr",0,he489⟩,
    ⟨"W0_en",106,he434⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he438⟩,
    ⟨"W0_mask",106,he491⟩]
private def hb519 := bank "TageTable_10" "tage_table_128x52" "tage_table_32_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he493⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he494⟩,
    ⟨"W0_addr",0,he407⟩,
    ⟨"W0_en",3,he311⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he499⟩,
    ⟨"W0_mask",106,he419⟩]
private def hb520 := bank "TageTable_10" "tage_u_128x8" "tage_u_32_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he493⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he501⟩,
    ⟨"W0_addr",0,he503⟩,
    ⟨"W0_en",106,he476⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he438⟩,
    ⟨"W0_mask",106,he505⟩]
private def hb521 := bank "TageTable_11" "tage_table_128x52" "tage_table_64_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he493⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he507⟩,
    ⟨"W0_addr",0,he407⟩,
    ⟨"W0_en",3,he311⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he499⟩,
    ⟨"W0_mask",106,he419⟩]
private def hb522 := bank "TageTable_11" "tage_u_128x8" "tage_u_64_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he493⟩,
    ⟨"R0_en",3,he402⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he509⟩,
    ⟨"W0_addr",0,he503⟩,
    ⟨"W0_en",106,he476⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he438⟩,
    ⟨"W0_mask",106,he505⟩]
private def he523 := net "_ram_ext_R0_data" 421
private def he524 := net "io_enq_bits_is_mispredict_update" 1
private def he525 := net "io_enq_bits_is_repair_update" 1
private def he526 := net "io_enq_bits_btb_mispredicts" 8
private def he527 := net "io_enq_bits_pc" 40
private def he528 := net "io_enq_bits_br_mask" 8
private def he529 := net "io_enq_bits_cfi_idx_valid" 1
private def he530 := net "io_enq_bits_cfi_idx_bits" 3
private def he531 := net "io_enq_bits_cfi_taken" 1
private def he532 := net "io_enq_bits_cfi_mispredicted" 1
private def he533 := net "io_enq_bits_cfi_is_br" 1
private def he534 := net "io_enq_bits_cfi_is_jal" 1
private def he535 := net "io_enq_bits_cfi_is_jalr" 1
private def he536 := net "io_enq_bits_ghist_old_history" 64
private def he537 := net "io_enq_bits_ghist_current_saw_branch_not_taken" 1
private def he538 := net "io_enq_bits_ghist_new_saw_branch_not_taken" 1
private def he539 := net "io_enq_bits_ghist_new_saw_branch_taken" 1
private def he540 := net "io_enq_bits_ghist_ras_idx" 5
private def he541 := net "io_enq_bits_lhist_1" 1
private def he542 := net "io_enq_bits_lhist_0" 1
private def he543 := net "io_enq_bits_target" 40
private def he544 := net "io_enq_bits_meta_1" 120
private def he545 := net "io_enq_bits_meta_0" 120
private def he546 := cat 108 [he524, he525, he526, he527, he528, he529, he530, he531, he532, he533, he534, he535, he536, he537, he538, he539, he540, he541, he542, he543, he544, he545]
private def hb547 := bank "Queue2_BranchPredictionUpdate" "ram_2x421" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he1⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he523⟩,
    ⟨"W0_addr",0,he5⟩,
    ⟨"W0_en",3,he6⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he546⟩]
private def he548 := net "_GEN_26" 5
private def he549 := net "_ghist_0_ext_R0_data" 72
private def he550 := net "enq_ptr" 5
private def he551 := net "_GEN_108" 1
private def he552 := net "_GEN_112" 72
private def hb553 := bank "FetchTargetQueue" "ghist_32x72" "ghist_0_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he548⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he549⟩,
    ⟨"W0_addr",0,he550⟩,
    ⟨"W0_en",3,he551⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he552⟩]
private def he554 := net "_GEN_4" 5
private def he555 := net "_ghist_1_ext_R0_data" 72
private def hb556 := bank "FetchTargetQueue" "ghist_32x72" "ghist_1_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he554⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he555⟩,
    ⟨"W0_addr",0,he550⟩,
    ⟨"W0_en",3,he551⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he552⟩]
private def he557 := net "_meta_ext_R0_data" 240
private def he558 := net "io_enq_bits_bpd_meta_1" 120
private def he559 := net "io_enq_bits_bpd_meta_0" 120
private def he560 := cat 0 [he558, he559]
private def hb561 := bank "FetchTargetQueue" "meta_32x240" "meta_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he548⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he557⟩,
    ⟨"W0_addr",0,he550⟩,
    ⟨"W0_en",3,he551⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he560⟩]
private def he562 := net "_GEN_25" 1
private def he563 := net "_GEN_38" 8
private def he564 := net "io_req_bits_addr" 39
private def he565 := part he564 11 4
private def he566 := lit 7 0x0
private def he567 := net "_io_req_bits_addr_3" 1
private def he568 := cat 0 [he566, he567]
private def he569 := plus he565 he568
private def he570 := mux 0 he562 he563 he569
private def he571 := net "_auto_master_out_d_bits_data_63to0_6" 64
private def he572 := net "_auto_master_out_d_bits_data_63to0_5" 64
private def he573 := net "_auto_master_out_d_bits_data_63to0_4" 64
private def he574 := net "_auto_master_out_d_bits_data_63to0_3" 64
private def he575 := net "_auto_master_out_d_bits_data_63to0_2" 64
private def he576 := net "_auto_master_out_d_bits_data_63to0_1" 64
private def he577 := net "_auto_master_out_d_bits_data_63to0_0" 64
private def he578 := net "_auto_master_out_d_bits_data_63to0" 64
private def he579 := cat 108 [he571, he572, he573, he574, he575, he576, he577, he578]
private def he580 := net "_dataArrayB0_ext_RW0_rdata" 512
private def he581 := net "_GEN_39" 8
private def hb582 := bank "ICache" "dataArrayB_256x512" "dataArrayB0_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"RW0_addr",2,he570⟩,
    ⟨"RW0_en",4,he338⟩,
    ⟨"RW0_clk",3,he3⟩,
    ⟨"RW0_wmode",0,he562⟩,
    ⟨"RW0_wdata",106,he579⟩,
    ⟨"RW0_rdata",0,he580⟩,
    ⟨"RW0_wmask",0,he581⟩]
private def he583 := mux 0 he562 he563 he565
private def he584 := disj 0 he180 he334
private def he585 := net "_auto_master_out_d_bits_data_127to64_6" 64
private def he586 := net "_auto_master_out_d_bits_data_127to64_5" 64
private def he587 := net "_auto_master_out_d_bits_data_127to64_4" 64
private def he588 := net "_auto_master_out_d_bits_data_127to64_3" 64
private def he589 := net "_auto_master_out_d_bits_data_127to64_2" 64
private def he590 := net "_auto_master_out_d_bits_data_127to64_1" 64
private def he591 := net "_auto_master_out_d_bits_data_127to64_0" 64
private def he592 := net "_auto_master_out_d_bits_data_127to64" 64
private def he593 := cat 108 [he585, he586, he587, he588, he589, he590, he591, he592]
private def he594 := net "_dataArrayB1_ext_RW0_rdata" 512
private def hb595 := bank "ICache" "dataArrayB_256x512" "dataArrayB1_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"RW0_addr",2,he583⟩,
    ⟨"RW0_en",4,he584⟩,
    ⟨"RW0_clk",3,he3⟩,
    ⟨"RW0_wmode",0,he562⟩,
    ⟨"RW0_wdata",106,he593⟩,
    ⟨"RW0_rdata",0,he594⟩,
    ⟨"RW0_wmask",0,he581⟩]
private def he596 := net "_GEN_14" 1
private def he597 := net "_refill_paddr_11to6" 6
private def he598 := net "_io_req_bits_addr_11to6" 6
private def he599 := mux 0 he596 he597 he598
private def he600 := net "_GEN_7" 1
private def he601 := disj 0 he600 he596
private def he602 := net "_refill_paddr_31to12" 20
private def he603 := repeatBits 8 he602
private def he604 := net "_tag_array_ext_RW0_rdata" 160
private def hb605 := bank "ICache" "tag_array_64x160" "tag_array_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"RW0_addr",2,he599⟩,
    ⟨"RW0_en",4,he601⟩,
    ⟨"RW0_clk",3,he3⟩,
    ⟨"RW0_wmode",0,he562⟩,
    ⟨"RW0_wdata",0,he603⟩,
    ⟨"RW0_rdata",0,he604⟩,
    ⟨"RW0_wmask",0,he438⟩]
private def he606 := net "io_deq_bits_data" 64
private def hb607 := bank "BranchKillableQueue_11" "ram_8x64" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he178⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he606⟩,
    ⟨"W0_addr",0,he179⟩,
    ⟨"W0_en",3,he180⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",0,he241⟩]
private def he608 := net "_ram_ext_R0_data" 614
private def he609 := net "io_enq_bits_uop_inst" 32
private def he610 := net "io_enq_bits_uop_debug_inst" 32
private def he611 := net "io_enq_bits_uop_is_rvc" 1
private def he612 := net "io_enq_bits_uop_debug_pc" 40
private def he613 := net "io_enq_bits_uop_iq_type_3" 1
private def he614 := net "io_enq_bits_uop_iq_type_2" 1
private def he615 := net "io_enq_bits_uop_iq_type_1" 1
private def he616 := net "io_enq_bits_uop_iq_type_0" 1
private def he617 := net "io_enq_bits_uop_fu_code_9" 1
private def he618 := net "io_enq_bits_uop_fu_code_8" 1
private def he619 := net "io_enq_bits_uop_fu_code_7" 1
private def he620 := net "io_enq_bits_uop_fu_code_6" 1
private def he621 := net "io_enq_bits_uop_fu_code_5" 1
private def he622 := net "io_enq_bits_uop_fu_code_4" 1
private def he623 := net "io_enq_bits_uop_fu_code_3" 1
private def he624 := net "io_enq_bits_uop_fu_code_2" 1
private def he625 := net "io_enq_bits_uop_fu_code_1" 1
private def he626 := net "io_enq_bits_uop_fu_code_0" 1
private def he627 := net "io_enq_bits_uop_iw_issued" 1
private def he628 := net "io_enq_bits_uop_iw_issued_partial_agen" 1
private def he629 := net "io_enq_bits_uop_iw_issued_partial_dgen" 1
private def he630 := net "io_enq_bits_uop_iw_p1_speculative_child" 3
private def he631 := net "io_enq_bits_uop_iw_p2_speculative_child" 3
private def he632 := net "io_enq_bits_uop_iw_p1_bypass_hint" 1
private def he633 := net "io_enq_bits_uop_iw_p2_bypass_hint" 1
private def he634 := net "io_enq_bits_uop_iw_p3_bypass_hint" 1
private def he635 := net "io_enq_bits_uop_dis_col_sel" 3
private def he636 := net "io_enq_bits_uop_br_mask" 16
private def he637 := net "io_enq_bits_uop_br_tag" 4
private def he638 := net "io_enq_bits_uop_br_type" 4
private def he639 := net "io_enq_bits_uop_is_sfb" 1
private def he640 := net "io_enq_bits_uop_is_fence" 1
private def he641 := net "io_enq_bits_uop_is_fencei" 1
private def he642 := net "io_enq_bits_uop_is_sfence" 1
private def he643 := net "io_enq_bits_uop_is_amo" 1
private def he644 := net "io_enq_bits_uop_is_eret" 1
private def he645 := net "io_enq_bits_uop_is_sys_pc2epc" 1
private def he646 := net "io_enq_bits_uop_is_rocc" 1
private def he647 := net "io_enq_bits_uop_is_mov" 1
private def he648 := net "io_enq_bits_uop_ftq_idx" 5
private def he649 := net "io_enq_bits_uop_edge_inst" 1
private def he650 := net "io_enq_bits_uop_pc_lob" 6
private def he651 := net "io_enq_bits_uop_taken" 1
private def he652 := net "io_enq_bits_uop_imm_rename" 1
private def he653 := net "io_enq_bits_uop_imm_sel" 3
private def he654 := net "io_enq_bits_uop_pimm" 5
private def he655 := net "io_enq_bits_uop_imm_packed" 20
private def he656 := net "io_enq_bits_uop_op1_sel" 2
private def he657 := net "io_enq_bits_uop_op2_sel" 3
private def he658 := net "io_enq_bits_uop_fp_ctrl_ldst" 1
private def he659 := net "io_enq_bits_uop_fp_ctrl_wen" 1
private def he660 := net "io_enq_bits_uop_fp_ctrl_ren1" 1
private def he661 := net "io_enq_bits_uop_fp_ctrl_ren2" 1
private def he662 := net "io_enq_bits_uop_fp_ctrl_ren3" 1
private def he663 := net "io_enq_bits_uop_fp_ctrl_swap12" 1
private def he664 := net "io_enq_bits_uop_fp_ctrl_swap23" 1
private def he665 := net "io_enq_bits_uop_fp_ctrl_typeTagIn" 2
private def he666 := net "io_enq_bits_uop_fp_ctrl_typeTagOut" 2
private def he667 := net "io_enq_bits_uop_fp_ctrl_fromint" 1
private def he668 := net "io_enq_bits_uop_fp_ctrl_toint" 1
private def he669 := net "io_enq_bits_uop_fp_ctrl_fastpipe" 1
private def he670 := net "io_enq_bits_uop_fp_ctrl_fma" 1
private def he671 := net "io_enq_bits_uop_fp_ctrl_div" 1
private def he672 := net "io_enq_bits_uop_fp_ctrl_sqrt" 1
private def he673 := net "io_enq_bits_uop_fp_ctrl_wflags" 1
private def he674 := net "io_enq_bits_uop_fp_ctrl_vec" 1
private def he675 := net "io_enq_bits_uop_rob_idx" 7
private def he676 := net "io_enq_bits_uop_ldq_idx" 6
private def he677 := net "io_enq_bits_uop_stq_idx" 6
private def he678 := net "io_enq_bits_uop_rxq_idx" 2
private def he679 := net "io_enq_bits_uop_pdst" 7
private def he680 := net "io_enq_bits_uop_prs1" 7
private def he681 := net "io_enq_bits_uop_prs2" 7
private def he682 := net "io_enq_bits_uop_prs3" 7
private def he683 := net "io_enq_bits_uop_ppred" 5
private def he684 := net "io_enq_bits_uop_prs1_busy" 1
private def he685 := net "io_enq_bits_uop_prs2_busy" 1
private def he686 := net "io_enq_bits_uop_prs3_busy" 1
private def he687 := net "io_enq_bits_uop_ppred_busy" 1
private def he688 := net "io_enq_bits_uop_stale_pdst" 7
private def he689 := net "io_enq_bits_uop_exception" 1
private def he690 := net "io_enq_bits_uop_exc_cause" 64
private def he691 := net "io_enq_bits_uop_mem_cmd" 5
private def he692 := net "io_enq_bits_uop_mem_size" 2
private def he693 := net "io_enq_bits_uop_mem_signed" 1
private def he694 := net "io_enq_bits_uop_uses_ldq" 1
private def he695 := net "io_enq_bits_uop_uses_stq" 1
private def he696 := net "io_enq_bits_uop_is_unique" 1
private def he697 := net "io_enq_bits_uop_flush_on_commit" 1
private def he698 := net "io_enq_bits_uop_csr_cmd" 3
private def he699 := net "io_enq_bits_uop_ldst_is_rs1" 1
private def he700 := net "io_enq_bits_uop_ldst" 6
private def he701 := net "io_enq_bits_uop_lrs1" 6
private def he702 := net "io_enq_bits_uop_lrs2" 6
private def he703 := net "io_enq_bits_uop_lrs3" 6
private def he704 := net "io_enq_bits_uop_dst_rtype" 2
private def he705 := net "io_enq_bits_uop_lrs1_rtype" 2
private def he706 := net "io_enq_bits_uop_lrs2_rtype" 2
private def he707 := net "io_enq_bits_uop_frs3_en" 1
private def he708 := net "io_enq_bits_uop_fcn_dw" 1
private def he709 := net "io_enq_bits_uop_fcn_op" 5
private def he710 := net "io_enq_bits_uop_fp_val" 1
private def he711 := net "io_enq_bits_uop_fp_rm" 3
private def he712 := net "io_enq_bits_uop_fp_typ" 2
private def he713 := net "io_enq_bits_uop_xcpt_pf_if" 1
private def he714 := net "io_enq_bits_uop_xcpt_ae_if" 1
private def he715 := net "io_enq_bits_uop_xcpt_ma_if" 1
private def he716 := net "io_enq_bits_uop_bp_debug_if" 1
private def he717 := net "io_enq_bits_uop_bp_xcpt_if" 1
private def he718 := net "io_enq_bits_uop_debug_fsrc" 3
private def he719 := net "io_enq_bits_uop_debug_tsrc" 3
private def he720 := net "io_enq_bits_addr_valid" 1
private def he721 := net "io_enq_bits_addr_bits" 40
private def he722 := net "io_enq_bits_addr_is_virtual" 1
private def he723 := net "io_enq_bits_data_valid" 1
private def he724 := net "io_enq_bits_data_bits" 64
private def he725 := net "io_enq_bits_committed" 1
private def he726 := net "io_enq_bits_succeeded" 1
private def he727 := net "io_enq_bits_can_execute" 1
private def he728 := net "io_enq_bits_cleared" 1
private def he729 := net "io_enq_bits_next_ldq_idx" 6
private def he730 := net "io_enq_bits_debug_wb_data" 64
private def he731 := cat 108 [he609, he610, he611, he612, he613, he614, he615, he616, he617, he618, he619, he620, he621, he622, he623, he624, he625, he626, he627, he628, he629, he630, he631, he632, he633, he634, he635, he636, he637, he638, he639, he640, he641, he642, he643, he644, he645, he646, he647, he648, he649, he650, he651, he652, he653, he654, he655, he656, he657, he658, he659, he660, he661, he662, he663, he664, he665, he666, he667, he668, he669, he670, he671, he672, he673, he674, he675, he676, he677, he678, he679, he680, he681, he682, he683, he684, he685, he686, he687, he688, he689, he690, he691, he692, he693, he694, he695, he696, he697, he698, he699, he700, he701, he702, he703, he704, he705, he706, he707, he708, he709, he710, he711, he712, he713, he714, he715, he716, he717, he718, he719, he720, he721, he722, he723, he724, he725, he726, he727, he728, he729, he730]
private def hb732 := bank "Queue4_STQEntry" "ram_4x614" "ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"R0_addr",0,he250⟩,
    ⟨"R0_en",3,he2⟩,
    ⟨"R0_clk",2,he3⟩,
    ⟨"R0_data",0,he608⟩,
    ⟨"W0_addr",0,he252⟩,
    ⟨"W0_en",3,he6⟩,
    ⟨"W0_clk",2,he3⟩,
    ⟨"W0_data",106,he731⟩]
private def he733 := net "_r_req_addr_8to0" 9
private def he734 := net "_arb_io_out_bits_bits_addr_8to0" 9
private def he735 := mux 0 he437 he733 he734
private def he736 := disj 0 he436 he437
private def he737 := net "l2_refill" 1
private def he738 := net "r_req_addr" 27
private def he739 := part he738 26 9
private def he740 := net "r_pte_ppn" 44
private def he741 := part he740 19 0
private def he742 := net "r_pte_d" 1
private def he743 := net "r_pte_a" 1
private def he744 := net "r_pte_u" 1
private def he745 := net "r_pte_x" 1
private def he746 := net "r_pte_w" 1
private def he747 := net "r_pte_r" 1
private def he748 := cat 110 [he739, he741, he742, he743, he744, he745, he746, he747]
private def he749 := parity he748
private def he750 := cat 108 [he749, he739, he741, he742, he743, he744, he745, he746, he747]
private def he751 := net "_l2_tlb_ram_ext_RW0_rdata" 45
private def hb752 := bank "PTW" "l2_tlb_ram_512x45" "l2_tlb_ram_ext" [
    ⟨"fcClear",0,he0⟩,
    ⟨"RW0_addr",2,he735⟩,
    ⟨"RW0_en",4,he736⟩,
    ⟨"RW0_clk",3,he3⟩,
    ⟨"RW0_wmode",0,he737⟩,
    ⟨"RW0_wdata",106,he750⟩,
    ⟨"RW0_rdata",0,he751⟩]
def hw : List Instance := [
  ⟨"buffer.nodeIn_b_q.ram_ext", hb16⟩,
  ⟨"buffer.nodeIn_d_q.ram_ext", hb21⟩,
  ⟨"buffer.nodeOut_a_q.ram_ext", hb25⟩,
  ⟨"buffer.nodeOut_c_q.ram_ext", hb28⟩,
  ⟨"buffer.nodeOut_e_q.ram_ext", hb30⟩,
  ⟨"buffer_1.nodeIn_b_q.ram_ext", hb34⟩,
  ⟨"buffer_1.nodeIn_d_q.ram_ext", hb37⟩,
  ⟨"buffer_1.nodeOut_a_q.ram_ext", hb39⟩,
  ⟨"buffer_1.nodeOut_c_q.ram_ext", hb42⟩,
  ⟨"buffer_1.nodeOut_e_q.ram_ext", hb30⟩,
  ⟨"buffer_2.nodeIn_d_q.ram_ext", hb46⟩,
  ⟨"buffer_2.nodeOut_a_q.ram_ext", hb49⟩,
  ⟨"core.bregfile.regfile_ext", hb77⟩,
  ⟨"core.fp_pipeline.fp_exe_unit_0.queue.ram_ext", hb87⟩,
  ⟨"core.fp_pipeline.fregfile.rfs_0.rf.regfile_ext", hb96⟩,
  ⟨"core.immregfile.regfile_ext", hb115⟩,
  ⟨"core.iregfile.rfs_0.rf.regfile_ext", hb142⟩,
  ⟨"core.iregfile.rfs_1.rf.regfile_ext", hb142⟩,
  ⟨"core.pregfile.regfile_ext", hb147⟩,
  ⟨"core.rob.rob_compact_uop_mem_ext", hb177⟩,
  ⟨"core.unique_exe_unit_0.io_ifpu_resp_queue.ram_ext", hb181⟩,
  ⟨"dcache.data.array_0_0_ext", hb194⟩,
  ⟨"dcache.data.array_1_0_ext", hb198⟩,
  ⟨"dcache.data.array_2_0_ext", hb202⟩,
  ⟨"dcache.data.array_3_0_ext", hb206⟩,
  ⟨"dcache.data.array_4_0_ext", hb210⟩,
  ⟨"dcache.data.array_5_0_ext", hb214⟩,
  ⟨"dcache.data.array_6_0_ext", hb218⟩,
  ⟨"dcache.data.array_7_0_ext", hb222⟩,
  ⟨"dcache.meta_0.tag_array_ext", hb237⟩,
  ⟨"dcache.mshrs.mshrs_0.rpq.main.ram_ext", hb249⟩,
  ⟨"dcache.mshrs.mshrs_1.rpq.main.ram_ext", hb249⟩,
  ⟨"dcache.mshrs.mshrs_2.rpq.main.ram_ext", hb249⟩,
  ⟨"dcache.mshrs.mshrs_3.rpq.main.ram_ext", hb249⟩,
  ⟨"dcache.mshrs.respq.ram_ext", hb255⟩,
  ⟨"dcache.mshrs.sdq_ext", hb261⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_0_ext", hb275⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_1_ext", hb287⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_2_ext", hb299⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_3_ext", hb310⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_4_ext", hb322⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_5_ext", hb333⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_6_ext", hb345⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_7_ext", hb355⟩,
  ⟨"frontend.bpd.banked_predictors_0.btb.btb_data_way_0_ext", hb368⟩,
  ⟨"frontend.bpd.banked_predictors_0.btb.btb_data_way_1_ext", hb376⟩,
  ⟨"frontend.bpd.banked_predictors_0.btb.btb_ebtb_ext", hb385⟩,
  ⟨"frontend.bpd.banked_predictors_0.btb.btb_meta_way_0_ext", hb393⟩,
  ⟨"frontend.bpd.banked_predictors_0.btb.btb_meta_way_1_ext", hb400⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_0_1.tage_table_2_ext", hb420⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_0_1.tage_u_2_ext", hb450⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_1_1.tage_table_4_ext", hb452⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_1_1.tage_u_4_ext", hb454⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_2_1.tage_table_8_ext", hb465⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_2_1.tage_u_8_ext", hb483⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_3_1.tage_table_16_ext", hb486⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_3_1.tage_u_16_ext", hb492⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_4_1.tage_table_32_ext", hb500⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_4_1.tage_u_32_ext", hb506⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_5_1.tage_table_64_ext", hb508⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_5_1.tage_u_64_ext", hb510⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_0_ext", hb275⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_1_ext", hb287⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_2_ext", hb299⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_3_ext", hb310⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_4_ext", hb322⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_5_ext", hb333⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_6_ext", hb345⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_7_ext", hb355⟩,
  ⟨"frontend.bpd.banked_predictors_1.btb.btb_data_way_0_ext", hb368⟩,
  ⟨"frontend.bpd.banked_predictors_1.btb.btb_data_way_1_ext", hb376⟩,
  ⟨"frontend.bpd.banked_predictors_1.btb.btb_ebtb_ext", hb385⟩,
  ⟨"frontend.bpd.banked_predictors_1.btb.btb_meta_way_0_ext", hb393⟩,
  ⟨"frontend.bpd.banked_predictors_1.btb.btb_meta_way_1_ext", hb400⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_0_1.tage_table_2_ext", hb511⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_0_1.tage_u_2_ext", hb512⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_1_1.tage_table_4_ext", hb513⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_1_1.tage_u_4_ext", hb514⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_2_1.tage_table_8_ext", hb515⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_2_1.tage_u_8_ext", hb516⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_3_1.tage_table_16_ext", hb517⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_3_1.tage_u_16_ext", hb518⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_4_1.tage_table_32_ext", hb519⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_4_1.tage_u_32_ext", hb520⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_5_1.tage_table_64_ext", hb521⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_5_1.tage_u_64_ext", hb522⟩,
  ⟨"frontend.f4_btb_corrections.ram_ext", hb547⟩,
  ⟨"frontend.ftq.ghist_0_ext", hb553⟩,
  ⟨"frontend.ftq.ghist_1_ext", hb556⟩,
  ⟨"frontend.ftq.meta_ext", hb561⟩,
  ⟨"frontend.icache.dataArrayB0_ext", hb582⟩,
  ⟨"frontend.icache.dataArrayB1_ext", hb595⟩,
  ⟨"frontend.icache.tag_array_ext", hb605⟩,
  ⟨"lsu.retry_queue.ram_ext", hb607⟩,
  ⟨"lsu.stq_execute_queue.ram_ext", hb732⟩,
  ⟨"ptw.l2_tlb_ram_ext", hb752⟩]
private def fe0 := net "fcClear" 1
private def fe1 := net "deq_ptr_value" 1
private def fe2 := lit 1 0x1
private def fe3 := net "clock" 1
private def fe4 := net "_ram_ext_R0_data" 190
private def fe5 := net "enq_ptr_value" 1
private def fe6 := net "do_enq" 1
private def fe7 := net "io_enq_bits_opcode" 3
private def fe8 := net "io_enq_bits_param" 2
private def fe9 := net "io_enq_bits_size" 4
private def fe10 := net "io_enq_bits_source" 4
private def fe11 := net "io_enq_bits_address" 32
private def fe12 := net "io_enq_bits_mask" 16
private def fe13 := net "io_enq_bits_data" 128
private def fe14 := net "io_enq_bits_corrupt" 1
private def fe15 := cat 108 [fe7, fe8, fe9, fe10, fe11, fe12, fe13, fe14]
private def fb16 := bank "Queue2_TLBundleB_a32d128s4k4z4c" "ram_2x190" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe1⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe4⟩,
    ⟨"W0_addr",0,fe5⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe15⟩]
private def fe17 := net "_ram_ext_R0_data" 147
private def fe18 := net "io_enq_bits_sink" 4
private def fe19 := net "io_enq_bits_denied" 1
private def fe20 := cat 108 [fe7, fe8, fe9, fe10, fe18, fe19, fe13, fe14]
private def fb21 := bank "Queue2_TLBundleD_a32d128s4k4z4c" "ram_2x147" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe1⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe17⟩,
    ⟨"W0_addr",0,fe5⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe20⟩]
private def fe22 := net "_ram_ext_R0_data" 191
private def fe23 := net "io_enq_bits_param" 3
private def fe24 := cat 108 [fe7, fe23, fe9, fe10, fe11, fe12, fe13, fe14]
private def fb25 := bank "Queue2_TLBundleA_a32d128s4k4z4c" "ram_2x191" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe1⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe22⟩,
    ⟨"W0_addr",0,fe5⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe24⟩]
private def fe26 := net "_ram_ext_R0_data" 175
private def fe27 := cat 108 [fe7, fe23, fe9, fe10, fe11, fe13, fe14]
private def fb28 := bank "Queue2_TLBundleC_a32d128s4k4z4c" "ram_2x175" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe1⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe26⟩,
    ⟨"W0_addr",0,fe5⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe27⟩]
private def fe29 := net "io_deq_bits_sink" 4
private def fb30 := bank "Queue2_TLBundleE_a32d128s4k4z4c" "ram_2x4" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe1⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe29⟩,
    ⟨"W0_addr",0,fe5⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe18⟩]
private def fe31 := net "_ram_ext_R0_data" 41
private def fe32 := net "io_enq_bits_source" 3
private def fe33 := cat 0 [fe8, fe9, fe32, fe11]
private def fb34 := bank "Queue2_TLBundleB_a32d128s3k4z4c" "ram_2x41" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe1⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe31⟩,
    ⟨"W0_addr",0,fe5⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe33⟩]
private def fe35 := net "_ram_ext_R0_data" 144
private def fe36 := cat 108 [fe7, fe8, fe9, fe32, fe18, fe13]
private def fb37 := bank "Queue2_TLBundleD_a32d128s3k4z4c" "ram_2x144" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe1⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe35⟩,
    ⟨"W0_addr",0,fe5⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe36⟩]
private def fe38 := lit 1 0x0
private def fe39 := cat 108 [fe7, fe23, fe9, fe32, fe11, fe12, fe13, fe38]
private def fb40 := bank "Queue2_TLBundleA_a32d128s3k4z4c" "ram_2x190" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe1⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe4⟩,
    ⟨"W0_addr",0,fe5⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe39⟩]
private def fe41 := net "_ram_ext_R0_data" 174
private def fe42 := cat 108 [fe7, fe23, fe9, fe32, fe11, fe13, fe38]
private def fb43 := bank "Queue2_TLBundleC_a32d128s3k4z4c" "ram_2x174" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe1⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe41⟩,
    ⟨"W0_addr",0,fe5⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe42⟩]
private def fe44 := net "_ram_ext_R0_data" 135
private def fe45 := cat 0 [fe7, fe9, fe13]
private def fb46 := bank "Queue2_TLBundleD_a32d128s1k4z4u" "ram_2x135" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe1⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe44⟩,
    ⟨"W0_addr",0,fe5⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe45⟩]
private def fe47 := net "_ram_ext_R0_data" 188
private def fe48 := lit 11 0x40C
private def fe49 := lit 145 0x1FFFE00000000000000000000000000000000
private def fe50 := cat 0 [fe48, fe11, fe49]
private def fb51 := bank "Queue2_TLBundleA_a32d128s1k4z4u" "ram_2x188" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe1⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe47⟩,
    ⟨"W0_addr",0,fe5⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe50⟩]
private def fe52 := net "io_rrd_read_resps_2_REG" 4
private def fe53 := net "_regfile_ext_R0_data" 12
private def fe54 := net "io_rrd_read_resps_1_REG" 4
private def fe55 := net "_regfile_ext_R1_data" 12
private def fe56 := net "io_rrd_read_resps_0_REG" 4
private def fe57 := net "_regfile_ext_R2_data" 12
private def fe58 := net "io_write_ports_2_bits_addr" 7
private def fe59 := part fe58 3 0
private def fe60 := net "io_write_ports_2_valid" 1
private def fe61 := net "io_write_ports_2_bits_data_ldq_idx" 6
private def fe62 := net "io_write_ports_2_bits_data_stq_idx" 6
private def fe63 := cat 0 [fe61, fe62]
private def fe64 := net "io_write_ports_1_bits_addr" 7
private def fe65 := part fe64 3 0
private def fe66 := net "io_write_ports_1_valid" 1
private def fe67 := net "io_write_ports_1_bits_data_ldq_idx" 6
private def fe68 := net "io_write_ports_1_bits_data_stq_idx" 6
private def fe69 := cat 0 [fe67, fe68]
private def fe70 := net "io_write_ports_0_bits_addr" 7
private def fe71 := part fe70 3 0
private def fe72 := net "io_write_ports_0_valid" 1
private def fe73 := net "io_write_ports_0_bits_data_ldq_idx" 6
private def fe74 := net "io_write_ports_0_bits_data_stq_idx" 6
private def fe75 := cat 0 [fe73, fe74]
private def fb76 := bank "FullyPortedRF_5" "regfile_16x12" "regfile_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe52⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe53⟩,
    ⟨"R1_addr",0,fe54⟩,
    ⟨"R1_en",3,fe2⟩,
    ⟨"R1_clk",2,fe3⟩,
    ⟨"R1_data",0,fe55⟩,
    ⟨"R2_addr",0,fe56⟩,
    ⟨"R2_en",3,fe2⟩,
    ⟨"R2_clk",2,fe3⟩,
    ⟨"R2_data",0,fe57⟩,
    ⟨"W0_addr",0,fe59⟩,
    ⟨"W0_en",3,fe60⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe63⟩,
    ⟨"W1_addr",0,fe65⟩,
    ⟨"W1_en",3,fe66⟩,
    ⟨"W1_clk",2,fe3⟩,
    ⟨"W1_data",0,fe69⟩,
    ⟨"W2_addr",0,fe71⟩,
    ⟨"W2_en",3,fe72⟩,
    ⟨"W2_clk",2,fe3⟩,
    ⟨"W2_data",0,fe75⟩]
private def fe77 := net "deq_ptr_value" 4
private def fe78 := net "_ram_ext_R0_data" 72
private def fe79 := net "enq_ptr_value" 4
private def fe80 := net "io_enq_bits_data" 65
private def fe81 := net "io_enq_bits_fflags_valid" 1
private def fe82 := net "io_enq_bits_fflags_bits" 5
private def fe83 := cat 0 [fe80, fe38, fe81, fe82]
private def fb84 := bank "BranchKillableQueue_10" "ram_10x72" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe77⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe78⟩,
    ⟨"W0_addr",0,fe79⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe83⟩]
private def fe85 := net "io_rrd_read_resps_2_REG" 7
private def fe86 := net "io_rrd_read_resps_2" 65
private def fe87 := net "io_rrd_read_resps_1_REG" 7
private def fe88 := net "io_rrd_read_resps_1" 65
private def fe89 := net "io_rrd_read_resps_0_REG" 7
private def fe90 := net "io_rrd_read_resps_0" 65
private def fe91 := net "io_write_ports_1_bits_data" 65
private def fe92 := net "io_write_ports_0_bits_data" 65
private def fb93 := bank "FullyPortedRF" "regfile_96x65" "regfile_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe85⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe86⟩,
    ⟨"R1_addr",0,fe87⟩,
    ⟨"R1_en",3,fe2⟩,
    ⟨"R1_clk",2,fe3⟩,
    ⟨"R1_data",0,fe88⟩,
    ⟨"R2_addr",0,fe89⟩,
    ⟨"R2_en",3,fe2⟩,
    ⟨"R2_clk",2,fe3⟩,
    ⟨"R2_data",0,fe90⟩,
    ⟨"W0_addr",0,fe64⟩,
    ⟨"W0_en",3,fe66⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe91⟩,
    ⟨"W1_addr",0,fe70⟩,
    ⟨"W1_en",3,fe72⟩,
    ⟨"W1_clk",2,fe3⟩,
    ⟨"W1_data",0,fe92⟩]
private def fe94 := net "io_rrd_read_resps_5_REG" 5
private def fe95 := net "io_rrd_read_resps_5" 20
private def fe96 := net "io_rrd_read_resps_4_REG" 5
private def fe97 := net "io_rrd_read_resps_4" 20
private def fe98 := net "io_rrd_read_resps_2_REG" 5
private def fe99 := net "io_rrd_read_resps_2" 20
private def fe100 := net "io_rrd_read_resps_1_REG" 5
private def fe101 := net "io_rrd_read_resps_1" 20
private def fe102 := net "io_rrd_read_resps_0_REG" 5
private def fe103 := net "io_rrd_read_resps_0" 20
private def fe104 := part fe58 4 0
private def fe105 := net "io_write_ports_2_bits_data" 20
private def fe106 := part fe64 4 0
private def fe107 := net "io_write_ports_1_bits_data" 20
private def fe108 := part fe70 4 0
private def fe109 := net "io_write_ports_0_bits_data" 20
private def fb110 := bank "FullyPortedRF_4" "regfile_32x20" "regfile_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe94⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe95⟩,
    ⟨"R1_addr",0,fe96⟩,
    ⟨"R1_en",3,fe2⟩,
    ⟨"R1_clk",2,fe3⟩,
    ⟨"R1_data",0,fe97⟩,
    ⟨"R2_addr",0,fe98⟩,
    ⟨"R2_en",3,fe2⟩,
    ⟨"R2_clk",2,fe3⟩,
    ⟨"R2_data",0,fe99⟩,
    ⟨"R3_addr",0,fe100⟩,
    ⟨"R3_en",3,fe2⟩,
    ⟨"R3_clk",2,fe3⟩,
    ⟨"R3_data",0,fe101⟩,
    ⟨"R4_addr",0,fe102⟩,
    ⟨"R4_en",3,fe2⟩,
    ⟨"R4_clk",2,fe3⟩,
    ⟨"R4_data",0,fe103⟩,
    ⟨"W0_addr",0,fe104⟩,
    ⟨"W0_en",3,fe60⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe105⟩,
    ⟨"W1_addr",0,fe106⟩,
    ⟨"W1_en",3,fe66⟩,
    ⟨"W1_clk",2,fe3⟩,
    ⟨"W1_data",0,fe107⟩,
    ⟨"W2_addr",0,fe108⟩,
    ⟨"W2_en",3,fe72⟩,
    ⟨"W2_clk",2,fe3⟩,
    ⟨"W2_data",0,fe109⟩]
private def fe111 := net "io_rrd_read_resps_5_REG" 6
private def fe112 := net "io_rrd_read_resps_5" 64
private def fe113 := net "io_rrd_read_resps_4_REG" 6
private def fe114 := net "io_rrd_read_resps_4" 64
private def fe115 := net "io_rrd_read_resps_3_REG" 6
private def fe116 := net "io_rrd_read_resps_3" 64
private def fe117 := net "io_rrd_read_resps_2_REG" 6
private def fe118 := net "io_rrd_read_resps_2" 64
private def fe119 := net "io_rrd_read_resps_1_REG" 6
private def fe120 := net "io_rrd_read_resps_1" 64
private def fe121 := net "io_rrd_read_resps_0_REG" 6
private def fe122 := net "io_rrd_read_resps_0" 64
private def fe123 := net "io_write_ports_4_bits_addr" 7
private def fe124 := part fe123 5 0
private def fe125 := net "io_write_ports_4_valid" 1
private def fe126 := net "io_write_ports_4_bits_data" 64
private def fe127 := net "io_write_ports_3_bits_addr" 7
private def fe128 := part fe127 5 0
private def fe129 := net "io_write_ports_3_valid" 1
private def fe130 := net "io_write_ports_3_bits_data" 64
private def fe131 := part fe58 5 0
private def fe132 := net "io_write_ports_2_bits_data" 64
private def fe133 := part fe64 5 0
private def fe134 := net "io_write_ports_1_bits_data" 64
private def fe135 := part fe70 5 0
private def fe136 := net "io_write_ports_0_bits_data" 64
private def fb137 := bank "FullyPortedRF_1" "regfile_50x64" "regfile_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe111⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe112⟩,
    ⟨"R1_addr",0,fe113⟩,
    ⟨"R1_en",3,fe2⟩,
    ⟨"R1_clk",2,fe3⟩,
    ⟨"R1_data",0,fe114⟩,
    ⟨"R2_addr",0,fe115⟩,
    ⟨"R2_en",3,fe2⟩,
    ⟨"R2_clk",2,fe3⟩,
    ⟨"R2_data",0,fe116⟩,
    ⟨"R3_addr",0,fe117⟩,
    ⟨"R3_en",3,fe2⟩,
    ⟨"R3_clk",2,fe3⟩,
    ⟨"R3_data",0,fe118⟩,
    ⟨"R4_addr",0,fe119⟩,
    ⟨"R4_en",3,fe2⟩,
    ⟨"R4_clk",2,fe3⟩,
    ⟨"R4_data",0,fe120⟩,
    ⟨"R5_addr",0,fe121⟩,
    ⟨"R5_en",3,fe2⟩,
    ⟨"R5_clk",2,fe3⟩,
    ⟨"R5_data",0,fe122⟩,
    ⟨"W0_addr",0,fe124⟩,
    ⟨"W0_en",3,fe125⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe126⟩,
    ⟨"W1_addr",0,fe128⟩,
    ⟨"W1_en",3,fe129⟩,
    ⟨"W1_clk",2,fe3⟩,
    ⟨"W1_data",0,fe130⟩,
    ⟨"W2_addr",0,fe131⟩,
    ⟨"W2_en",3,fe60⟩,
    ⟨"W2_clk",2,fe3⟩,
    ⟨"W2_data",0,fe132⟩,
    ⟨"W3_addr",0,fe133⟩,
    ⟨"W3_en",3,fe66⟩,
    ⟨"W3_clk",2,fe3⟩,
    ⟨"W3_data",0,fe134⟩,
    ⟨"W4_addr",0,fe135⟩,
    ⟨"W4_en",3,fe72⟩,
    ⟨"W4_clk",2,fe3⟩,
    ⟨"W4_data",0,fe136⟩]
private def fe138 := net "io_rrd_read_resps_2" 1
private def fe139 := net "io_rrd_read_resps_1" 1
private def fe140 := net "io_rrd_read_resps_0" 1
private def fe141 := net "io_write_ports_0_bits_data" 1
private def fb142 := bank "FullyPortedRF_3" "regfile_32x1" "regfile_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe98⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe138⟩,
    ⟨"R1_addr",0,fe100⟩,
    ⟨"R1_en",3,fe2⟩,
    ⟨"R1_clk",2,fe3⟩,
    ⟨"R1_data",0,fe139⟩,
    ⟨"R2_addr",0,fe102⟩,
    ⟨"R2_en",3,fe2⟩,
    ⟨"R2_clk",2,fe3⟩,
    ⟨"R2_data",0,fe140⟩,
    ⟨"W0_addr",0,fe108⟩,
    ⟨"W0_en",3,fe72⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe141⟩]
private def fe143 := net "finished_committing_row" 1
private def fe144 := net "_next_rob_head_T" 5
private def fe145 := net "rob_head" 5
private def fe146 := mux 0 fe143 fe144 fe145
private def fe147 := net "_rob_compact_uop_mem_ext_R0_data" 90
private def fe148 := net "rob_tail" 5
private def fe149 := net "io_enq_uops_2_is_fencei" 1
private def fe150 := net "io_enq_uops_2_ftq_idx" 5
private def fe151 := net "io_enq_uops_2_uses_ldq" 1
private def fe152 := net "io_enq_uops_2_uses_stq" 1
private def fe153 := net "io_enq_uops_2_dst_rtype" 2
private def fe154 := net "io_enq_uops_2_ldst" 6
private def fe155 := net "io_enq_uops_2_pdst" 7
private def fe156 := net "io_enq_uops_2_stale_pdst" 7
private def fe157 := net "io_enq_uops_1_is_fencei" 1
private def fe158 := net "io_enq_uops_1_ftq_idx" 5
private def fe159 := net "io_enq_uops_1_uses_ldq" 1
private def fe160 := net "io_enq_uops_1_uses_stq" 1
private def fe161 := net "io_enq_uops_1_dst_rtype" 2
private def fe162 := net "io_enq_uops_1_ldst" 6
private def fe163 := net "io_enq_uops_1_pdst" 7
private def fe164 := net "io_enq_uops_1_stale_pdst" 7
private def fe165 := net "io_enq_uops_0_is_fencei" 1
private def fe166 := net "io_enq_uops_0_ftq_idx" 5
private def fe167 := net "io_enq_uops_0_uses_ldq" 1
private def fe168 := net "io_enq_uops_0_uses_stq" 1
private def fe169 := net "io_enq_uops_0_dst_rtype" 2
private def fe170 := net "io_enq_uops_0_ldst" 6
private def fe171 := net "io_enq_uops_0_pdst" 7
private def fe172 := net "io_enq_uops_0_stale_pdst" 7
private def fe173 := cat 108 [fe149, fe150, fe151, fe152, fe153, fe154, fe155, fe156, fe157, fe158, fe159, fe160, fe161, fe162, fe163, fe164, fe165, fe166, fe167, fe168, fe169, fe170, fe171, fe172]
private def fe174 := net "_GEN_31" 3
private def fb175 := bank "Rob" "rob_compact_uop_mem_32x90" "rob_compact_uop_mem_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe146⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe147⟩,
    ⟨"W0_addr",0,fe148⟩,
    ⟨"W0_en",3,fe2⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe173⟩,
    ⟨"W0_mask",0,fe174⟩]
private def fe176 := net "deq_ptr_value" 3
private def fe177 := net "enq_ptr_value" 3
private def fb178 := bank "BranchKillableQueue_9" "ram_8x72" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe176⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe78⟩,
    ⟨"W0_addr",0,fe177⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe83⟩]
private def fe179 := net "io_read_0_bits_addr" 12
private def fe180 := part fe179 11 4
private def fe181 := net "io_read_0_valid" 1
private def fe182 := net "_array_0_0_ext_R0_data" 128
private def fe183 := net "io_write_bits_addr" 12
private def fe184 := part fe183 11 4
private def fe185 := net "io_write_bits_way_en" 8
private def fe186 := bit fe185 0
private def fe187 := net "io_write_valid" 1
private def fe188 := conj fe186 fe187
private def fe189 := net "io_write_bits_data" 128
private def fe190 := net "io_write_bits_wmask" 2
private def fb191 := bank "BoomDuplicatedDataArray" "array_256x128" "array_0_0_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe180⟩,
    ⟨"R0_en",3,fe181⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe182⟩,
    ⟨"W0_addr",0,fe184⟩,
    ⟨"W0_en",3,fe188⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe189⟩,
    ⟨"W0_mask",0,fe190⟩]
private def fe192 := net "_array_1_0_ext_R0_data" 128
private def fe193 := bit fe185 1
private def fe194 := conj fe193 fe187
private def fb195 := bank "BoomDuplicatedDataArray" "array_256x128" "array_1_0_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe180⟩,
    ⟨"R0_en",3,fe181⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe192⟩,
    ⟨"W0_addr",0,fe184⟩,
    ⟨"W0_en",3,fe194⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe189⟩,
    ⟨"W0_mask",0,fe190⟩]
private def fe196 := net "_array_2_0_ext_R0_data" 128
private def fe197 := bit fe185 2
private def fe198 := conj fe197 fe187
private def fb199 := bank "BoomDuplicatedDataArray" "array_256x128" "array_2_0_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe180⟩,
    ⟨"R0_en",3,fe181⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe196⟩,
    ⟨"W0_addr",0,fe184⟩,
    ⟨"W0_en",3,fe198⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe189⟩,
    ⟨"W0_mask",0,fe190⟩]
private def fe200 := net "_array_3_0_ext_R0_data" 128
private def fe201 := bit fe185 3
private def fe202 := conj fe201 fe187
private def fb203 := bank "BoomDuplicatedDataArray" "array_256x128" "array_3_0_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe180⟩,
    ⟨"R0_en",3,fe181⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe200⟩,
    ⟨"W0_addr",0,fe184⟩,
    ⟨"W0_en",3,fe202⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe189⟩,
    ⟨"W0_mask",0,fe190⟩]
private def fe204 := net "_array_4_0_ext_R0_data" 128
private def fe205 := bit fe185 4
private def fe206 := conj fe205 fe187
private def fb207 := bank "BoomDuplicatedDataArray" "array_256x128" "array_4_0_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe180⟩,
    ⟨"R0_en",3,fe181⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe204⟩,
    ⟨"W0_addr",0,fe184⟩,
    ⟨"W0_en",3,fe206⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe189⟩,
    ⟨"W0_mask",0,fe190⟩]
private def fe208 := net "_array_5_0_ext_R0_data" 128
private def fe209 := bit fe185 5
private def fe210 := conj fe209 fe187
private def fb211 := bank "BoomDuplicatedDataArray" "array_256x128" "array_5_0_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe180⟩,
    ⟨"R0_en",3,fe181⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe208⟩,
    ⟨"W0_addr",0,fe184⟩,
    ⟨"W0_en",3,fe210⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe189⟩,
    ⟨"W0_mask",0,fe190⟩]
private def fe212 := net "_array_6_0_ext_R0_data" 128
private def fe213 := bit fe185 6
private def fe214 := conj fe213 fe187
private def fb215 := bank "BoomDuplicatedDataArray" "array_256x128" "array_6_0_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe180⟩,
    ⟨"R0_en",3,fe181⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe212⟩,
    ⟨"W0_addr",0,fe184⟩,
    ⟨"W0_en",3,fe214⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe189⟩,
    ⟨"W0_mask",0,fe190⟩]
private def fe216 := net "_array_7_0_ext_R0_data" 128
private def fe217 := bit fe185 7
private def fe218 := conj fe217 fe187
private def fb219 := bank "BoomDuplicatedDataArray" "array_256x128" "array_7_0_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe180⟩,
    ⟨"R0_en",3,fe181⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe216⟩,
    ⟨"W0_addr",0,fe184⟩,
    ⟨"W0_en",3,fe218⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe189⟩,
    ⟨"W0_mask",0,fe190⟩]
private def fe220 := net "wen" 1
private def fe221 := net "rst_cnt" 7
private def fe222 := bit fe221 6
private def fe223 := net "io_write_bits_idx" 6
private def fe224 := part fe221 5 0
private def fe225 := mux 0 fe222 fe223 fe224
private def fe226 := parens fe225
private def fe227 := net "io_read_bits_idx" 6
private def fe228 := mux 0 fe220 fe226 fe227
private def fe229 := net "tag_array_MPORT_1_en" 1
private def fe230 := disj 0 fe229 fe220
private def fe231 := net "_wdata_T_coh_state" 2
private def fe232 := net "_wdata_T_tag" 20
private def fe233 := cat 108 [fe231, fe232, fe231, fe232, fe231, fe232, fe231, fe232, fe231, fe232, fe231, fe232, fe231, fe232, fe231, fe232]
private def fe234 := net "_tag_array_ext_RW0_rdata" 176
private def fe235 := lit 8 0xFF
private def fe236 := mux 0 fe222 fe185 fe235
private def fb237 := bank "L1MetadataArray" "tag_array_64x176" "tag_array_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"RW0_addr",2,fe228⟩,
    ⟨"RW0_en",4,fe230⟩,
    ⟨"RW0_clk",3,fe3⟩,
    ⟨"RW0_wmode",0,fe220⟩,
    ⟨"RW0_wdata",106,fe233⟩,
    ⟨"RW0_rdata",0,fe234⟩,
    ⟨"RW0_wmask",0,fe236⟩]
private def fe238 := net "_ram_ext_R0_data" 118
private def fe239 := net "io_enq_bits_addr" 40
private def fe240 := net "io_enq_bits_data" 64
private def fe241 := net "io_enq_bits_is_hella" 1
private def fe242 := net "io_enq_bits_way_en" 8
private def fe243 := net "io_enq_bits_sdq_id" 5
private def fe244 := cat 108 [fe239, fe240, fe241, fe242, fe243]
private def fb245 := bank "BranchKillableQueue" "ram_15x118" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe77⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe238⟩,
    ⟨"W0_addr",0,fe79⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe244⟩]
private def fe246 := net "deq_ptr_value" 2
private def fe247 := net "_ram_ext_R0_data" 65
private def fe248 := net "enq_ptr_value" 2
private def fe249 := cat 0 [fe240, fe241]
private def fb250 := bank "BranchKillableQueue_8" "ram_4x65" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe246⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe247⟩,
    ⟨"W0_addr",0,fe248⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe249⟩]
private def fe251 := net "_replay_arb_io_out_bits_sdq_id" 5
private def fe252 := net "io_replay_bits_data" 64
private def fe253 := net "sdq_alloc_id" 5
private def fe254 := net "sdq_enq" 1
private def fe255 := net "io_req_0_bits_data" 64
private def fb256 := bank "BoomMSHRFile" "sdq_17x64" "sdq_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe251⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe252⟩,
    ⟨"W0_addr",0,fe253⟩,
    ⟨"W0_en",3,fe254⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe255⟩]
private def fe257 := net "widx" 8
private def fe258 := net "bim_col_0_r_addr" 8
private def fe259 := mux 0 fe220 fe257 fe258
private def fe260 := net "bim_col_0_r_en" 1
private def fe261 := disj 0 fe260 fe220
private def fe262 := net "wdata_3" 2
private def fe263 := net "wdata_2" 2
private def fe264 := net "wdata_1" 2
private def fe265 := net "wdata_0" 2
private def fe266 := cat 0 [fe262, fe263, fe264, fe265]
private def fe267 := net "_bim_col_0_ext_RW0_rdata" 8
private def fe268 := net "doing_reset" 1
private def fe269 := lit 4 0xF
private def fe270 := net "s1_update_wmask_3" 1
private def fe271 := net "s1_update_wmask_2" 1
private def fe272 := net "s1_update_wmask_1" 1
private def fe273 := net "s1_update_wmask_0" 1
private def fe274 := cat 0 [fe270, fe271, fe272, fe273]
private def fe275 := mux 109 fe268 fe269 fe274
private def fb276 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_0_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"RW0_addr",2,fe259⟩,
    ⟨"RW0_en",4,fe261⟩,
    ⟨"RW0_clk",3,fe3⟩,
    ⟨"RW0_wmode",0,fe220⟩,
    ⟨"RW0_wdata",0,fe266⟩,
    ⟨"RW0_rdata",0,fe267⟩,
    ⟨"RW0_wmask",106,fe275⟩]
private def fe277 := net "wen_1" 1
private def fe278 := net "widx_1" 8
private def fe279 := net "bim_col_1_r_1_addr" 8
private def fe280 := mux 0 fe277 fe278 fe279
private def fe281 := net "bim_col_1_r_1_en" 1
private def fe282 := disj 0 fe281 fe277
private def fe283 := net "wdata_1_3" 2
private def fe284 := net "wdata_1_2" 2
private def fe285 := net "wdata_1_1" 2
private def fe286 := net "wdata_1_0" 2
private def fe287 := cat 0 [fe283, fe284, fe285, fe286]
private def fe288 := net "_bim_col_1_ext_RW0_rdata" 8
private def fb289 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_1_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"RW0_addr",2,fe280⟩,
    ⟨"RW0_en",4,fe282⟩,
    ⟨"RW0_clk",3,fe3⟩,
    ⟨"RW0_wmode",0,fe277⟩,
    ⟨"RW0_wdata",0,fe287⟩,
    ⟨"RW0_rdata",0,fe288⟩,
    ⟨"RW0_wmask",106,fe275⟩]
private def fe290 := net "wen_2" 1
private def fe291 := net "widx_2" 8
private def fe292 := net "bim_col_2_r_2_addr" 8
private def fe293 := mux 0 fe290 fe291 fe292
private def fe294 := net "bim_col_2_r_2_en" 1
private def fe295 := disj 0 fe294 fe290
private def fe296 := net "wdata_2_3" 2
private def fe297 := net "wdata_2_2" 2
private def fe298 := net "wdata_2_1" 2
private def fe299 := net "wdata_2_0" 2
private def fe300 := cat 0 [fe296, fe297, fe298, fe299]
private def fe301 := net "_bim_col_2_ext_RW0_rdata" 8
private def fb302 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_2_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"RW0_addr",2,fe293⟩,
    ⟨"RW0_en",4,fe295⟩,
    ⟨"RW0_clk",3,fe3⟩,
    ⟨"RW0_wmode",0,fe290⟩,
    ⟨"RW0_wdata",0,fe300⟩,
    ⟨"RW0_rdata",0,fe301⟩,
    ⟨"RW0_wmask",106,fe275⟩]
private def fe303 := net "wen_3" 1
private def fe304 := net "widx_3" 8
private def fe305 := net "bim_col_3_r_3_addr" 8
private def fe306 := mux 0 fe303 fe304 fe305
private def fe307 := net "bim_col_3_r_3_en" 1
private def fe308 := disj 0 fe307 fe303
private def fe309 := net "wdata_3_3" 2
private def fe310 := net "wdata_3_2" 2
private def fe311 := net "wdata_3_1" 2
private def fe312 := net "wdata_3_0" 2
private def fe313 := cat 0 [fe309, fe310, fe311, fe312]
private def fe314 := net "_bim_col_3_ext_RW0_rdata" 8
private def fb315 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_3_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"RW0_addr",2,fe306⟩,
    ⟨"RW0_en",4,fe308⟩,
    ⟨"RW0_clk",3,fe3⟩,
    ⟨"RW0_wmode",0,fe303⟩,
    ⟨"RW0_wdata",0,fe313⟩,
    ⟨"RW0_rdata",0,fe314⟩,
    ⟨"RW0_wmask",106,fe275⟩]
private def fe316 := net "wen_4" 1
private def fe317 := net "widx_4" 8
private def fe318 := net "bim_col_4_r_4_addr" 8
private def fe319 := mux 0 fe316 fe317 fe318
private def fe320 := net "bim_col_4_r_4_en" 1
private def fe321 := disj 0 fe320 fe316
private def fe322 := net "wdata_4_3" 2
private def fe323 := net "wdata_4_2" 2
private def fe324 := net "wdata_4_1" 2
private def fe325 := net "wdata_4_0" 2
private def fe326 := cat 0 [fe322, fe323, fe324, fe325]
private def fe327 := net "_bim_col_4_ext_RW0_rdata" 8
private def fb328 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_4_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"RW0_addr",2,fe319⟩,
    ⟨"RW0_en",4,fe321⟩,
    ⟨"RW0_clk",3,fe3⟩,
    ⟨"RW0_wmode",0,fe316⟩,
    ⟨"RW0_wdata",0,fe326⟩,
    ⟨"RW0_rdata",0,fe327⟩,
    ⟨"RW0_wmask",106,fe275⟩]
private def fe329 := net "wen_5" 1
private def fe330 := net "widx_5" 8
private def fe331 := net "bim_col_5_r_5_addr" 8
private def fe332 := mux 0 fe329 fe330 fe331
private def fe333 := net "bim_col_5_r_5_en" 1
private def fe334 := disj 0 fe333 fe329
private def fe335 := net "wdata_5_3" 2
private def fe336 := net "wdata_5_2" 2
private def fe337 := net "wdata_5_1" 2
private def fe338 := net "wdata_5_0" 2
private def fe339 := cat 0 [fe335, fe336, fe337, fe338]
private def fe340 := net "_bim_col_5_ext_RW0_rdata" 8
private def fb341 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_5_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"RW0_addr",2,fe332⟩,
    ⟨"RW0_en",4,fe334⟩,
    ⟨"RW0_clk",3,fe3⟩,
    ⟨"RW0_wmode",0,fe329⟩,
    ⟨"RW0_wdata",0,fe339⟩,
    ⟨"RW0_rdata",0,fe340⟩,
    ⟨"RW0_wmask",106,fe275⟩]
private def fe342 := net "wen_6" 1
private def fe343 := net "widx_6" 8
private def fe344 := net "bim_col_6_r_6_addr" 8
private def fe345 := mux 0 fe342 fe343 fe344
private def fe346 := net "bim_col_6_r_6_en" 1
private def fe347 := disj 0 fe346 fe342
private def fe348 := net "wdata_6_3" 2
private def fe349 := net "wdata_6_2" 2
private def fe350 := net "wdata_6_1" 2
private def fe351 := net "wdata_6_0" 2
private def fe352 := cat 0 [fe348, fe349, fe350, fe351]
private def fe353 := net "_bim_col_6_ext_RW0_rdata" 8
private def fb354 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_6_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"RW0_addr",2,fe345⟩,
    ⟨"RW0_en",4,fe347⟩,
    ⟨"RW0_clk",3,fe3⟩,
    ⟨"RW0_wmode",0,fe342⟩,
    ⟨"RW0_wdata",0,fe352⟩,
    ⟨"RW0_rdata",0,fe353⟩,
    ⟨"RW0_wmask",106,fe275⟩]
private def fe355 := net "wen_7" 1
private def fe356 := net "widx_7" 8
private def fe357 := net "bim_col_7_r_7_addr" 8
private def fe358 := mux 0 fe355 fe356 fe357
private def fe359 := net "bim_col_7_r_7_en" 1
private def fe360 := disj 0 fe359 fe355
private def fe361 := net "wdata_7_3" 2
private def fe362 := net "wdata_7_2" 2
private def fe363 := net "wdata_7_1" 2
private def fe364 := net "wdata_7_0" 2
private def fe365 := cat 0 [fe361, fe362, fe363, fe364]
private def fe366 := net "_bim_col_7_ext_RW0_rdata" 8
private def fb367 := bank "BIMBranchPredictorBank" "bim_col_256x8" "bim_col_7_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"RW0_addr",2,fe358⟩,
    ⟨"RW0_en",4,fe360⟩,
    ⟨"RW0_clk",3,fe3⟩,
    ⟨"RW0_wmode",0,fe355⟩,
    ⟨"RW0_wdata",0,fe365⟩,
    ⟨"RW0_rdata",0,fe366⟩,
    ⟨"RW0_wmask",106,fe275⟩]
private def fe368 := net "io_f0_pc" 40
private def fe369 := part fe368 10 4
private def fe370 := net "io_f0_valid" 1
private def fe371 := net "_btb_data_way_0_ext_R0_data" 56
private def fe372 := net "btb_data_way_1_MPORT_6_addr" 7
private def fe373 := net "btb_data_way_0_MPORT_2_en" 1
private def fe374 := net "_GEN_9" 56
private def fe375 := net "_GEN_10" 4
private def fb376 := bank "BTBBranchPredictorBank" "btb_data_way_128x56" "btb_data_way_0_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe369⟩,
    ⟨"R0_en",3,fe370⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe371⟩,
    ⟨"W0_addr",0,fe372⟩,
    ⟨"W0_en",3,fe373⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe374⟩,
    ⟨"W0_mask",0,fe375⟩]
private def fe377 := net "_btb_data_way_1_ext_R0_data" 56
private def fe378 := net "btb_data_way_1_MPORT_6_en" 1
private def fb379 := bank "BTBBranchPredictorBank" "btb_data_way_128x56" "btb_data_way_1_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe369⟩,
    ⟨"R0_en",3,fe370⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe377⟩,
    ⟨"W0_addr",0,fe372⟩,
    ⟨"W0_en",3,fe378⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe374⟩,
    ⟨"W0_mask",0,fe375⟩]
private def fe380 := net "_btb_ebtb_ext_R0_data" 40
private def fe381 := net "s1_update_idx" 36
private def fe382 := part fe381 6 0
private def fe383 := net "s1_update_wbtb_mask" 4
private def fe384 := anyBit fe383
private def fe385 := net "offset_is_extended" 1
private def fe386 := conj fe384 fe385
private def fe387 := net "s1_update_bits_target" 40
private def fb388 := bank "BTBBranchPredictorBank" "btb_ebtb_128x40" "btb_ebtb_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe369⟩,
    ⟨"R0_en",3,fe370⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe380⟩,
    ⟨"W0_addr",0,fe382⟩,
    ⟨"W0_en",3,fe386⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe387⟩]
private def fe389 := net "_btb_meta_way_0_ext_R0_data" 120
private def fe390 := net "_GEN_8" 120
private def fe391 := net "_GEN_11" 4
private def fb392 := bank "BTBBranchPredictorBank" "btb_meta_way_128x120" "btb_meta_way_0_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe369⟩,
    ⟨"R0_en",3,fe370⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe389⟩,
    ⟨"W0_addr",0,fe372⟩,
    ⟨"W0_en",3,fe373⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe390⟩,
    ⟨"W0_mask",0,fe391⟩]
private def fe393 := net "_btb_meta_way_1_ext_R0_data" 120
private def fb394 := bank "BTBBranchPredictorBank" "btb_meta_way_128x120" "btb_meta_way_1_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe369⟩,
    ⟨"R0_en",3,fe370⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe393⟩,
    ⟨"W0_addr",0,fe372⟩,
    ⟨"W0_en",3,fe378⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe390⟩,
    ⟨"W0_mask",0,fe391⟩]
private def fe395 := net "s1_hashed_idx" 7
private def fe396 := net "io_f1_req_valid" 1
private def fe397 := net "_tage_table_2_ext_R0_data" 44
private def fe398 := net "reset_idx" 7
private def fe399 := net "update_idx" 7
private def fe400 := mux 0 fe268 fe398 fe399
private def fe401 := net "_wen_T" 1
private def fe402 := disj 0 fe268 fe401
private def fe403 := net "io_update_mask_2" 1
private def fe404 := disj 0 fe402 fe403
private def fe405 := net "io_update_mask_3" 1
private def fe406 := disj 0 fe404 fe405
private def fe407 := net "wdata_3" 11
private def fe408 := net "wdata_2" 11
private def fe409 := net "wdata_1" 11
private def fe410 := net "wdata_0" 11
private def fe411 := cat 0 [fe407, fe408, fe409, fe410]
private def fe412 := net "io_update_mask_1" 1
private def fe413 := net "io_update_mask_0" 1
private def fe414 := cat 0 [fe405, fe403, fe412, fe413]
private def fe415 := mux 109 fe268 fe269 fe414
private def fb416 := bank "TageTable" "tage_table_128x44" "tage_table_2_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe395⟩,
    ⟨"R0_en",3,fe396⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe397⟩,
    ⟨"W0_addr",0,fe400⟩,
    ⟨"W0_en",3,fe406⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe411⟩,
    ⟨"W0_mask",106,fe415⟩]
private def fe417 := net "_tage_u_2_ext_R0_data" 8
private def fe418 := net "doing_clear_u" 1
private def fe419 := net "clear_u_ctr" 19
private def fe420 := part fe419 17 11
private def fe421 := net "io_update_pc" 40
private def fe422 := part fe421 10 6
private def fe423 := net "_GEN" 2
private def fe424 := cat 0 [fe422, fe423]
private def fe425 := mux 0 fe418 fe420 fe424
private def fe426 := mux 109 fe268 fe398 fe425
private def fe427 := net "_wdata_T_4" 1
private def fe428 := net "io_update_u_mask_0" 1
private def fe429 := disj 0 fe427 fe428
private def fe430 := net "io_update_u_mask_1" 1
private def fe431 := disj 0 fe429 fe430
private def fe432 := net "io_update_u_mask_2" 1
private def fe433 := disj 0 fe431 fe432
private def fe434 := net "io_update_u_mask_3" 1
private def fe435 := disj 107 fe433 fe434
private def fe436 := net "wdata_1_7" 1
private def fe437 := net "wdata_1_6" 1
private def fe438 := net "wdata_1_5" 1
private def fe439 := net "wdata_1_4" 1
private def fe440 := net "wdata_1_3" 1
private def fe441 := net "wdata_1_2" 1
private def fe442 := net "wdata_1_1" 1
private def fe443 := net "wdata_1_0" 1
private def fe444 := cat 108 [fe436, fe437, fe438, fe439, fe440, fe441, fe442, fe443]
private def fe445 := bit fe419 18
private def fe446 := parens fe445
private def fe447 := complement fe446
private def fe448 := cat 116 [fe445, fe447, fe445, fe447, fe445, fe447, fe445, fe447]
private def fe449 := repeatBits 2 fe434
private def fe450 := repeatBits 2 fe432
private def fe451 := repeatBits 2 fe430
private def fe452 := repeatBits 2 fe428
private def fe453 := cat 116 [fe449, fe450, fe451, fe452]
private def fe454 := mux 113 fe418 fe448 fe453
private def fe455 := mux 109 fe268 fe235 fe454
private def fb456 := bank "TageTable" "tage_u_128x8" "tage_u_2_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe395⟩,
    ⟨"R0_en",3,fe396⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe417⟩,
    ⟨"W0_addr",106,fe426⟩,
    ⟨"W0_en",106,fe435⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe444⟩,
    ⟨"W0_mask",106,fe455⟩]
private def fe457 := net "_tage_table_4_ext_R0_data" 44
private def fb458 := bank "TageTable_1" "tage_table_128x44" "tage_table_4_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe395⟩,
    ⟨"R0_en",3,fe396⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe457⟩,
    ⟨"W0_addr",0,fe400⟩,
    ⟨"W0_en",3,fe406⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe411⟩,
    ⟨"W0_mask",106,fe415⟩]
private def fe459 := net "_tage_u_4_ext_R0_data" 8
private def fe460 := part fe421 10 8
private def fe461 := net "_GEN" 4
private def fe462 := cat 0 [fe460, fe461]
private def fe463 := mux 0 fe418 fe420 fe462
private def fe464 := mux 109 fe268 fe398 fe463
private def fb465 := bank "TageTable_1" "tage_u_128x8" "tage_u_4_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe395⟩,
    ⟨"R0_en",3,fe396⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe459⟩,
    ⟨"W0_addr",106,fe464⟩,
    ⟨"W0_en",106,fe435⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe444⟩,
    ⟨"W0_mask",106,fe455⟩]
private def fe466 := net "s1_hashed_idx" 8
private def fe467 := net "_tage_table_8_ext_R0_data" 48
private def fe468 := net "reset_idx" 8
private def fe469 := net "update_idx" 8
private def fe470 := mux 0 fe268 fe468 fe469
private def fe471 := net "wdata_3" 12
private def fe472 := net "wdata_2" 12
private def fe473 := net "wdata_1" 12
private def fe474 := net "wdata_0" 12
private def fe475 := cat 0 [fe471, fe472, fe473, fe474]
private def fb476 := bank "TageTable_2" "tage_table_256x48" "tage_table_8_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe466⟩,
    ⟨"R0_en",3,fe396⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe467⟩,
    ⟨"W0_addr",0,fe470⟩,
    ⟨"W0_en",3,fe406⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe475⟩,
    ⟨"W0_mask",106,fe415⟩]
private def fe477 := net "_tage_u_8_ext_R0_data" 8
private def fe478 := net "clear_u_ctr" 20
private def fe479 := part fe478 18 11
private def fe480 := mux 0 fe418 fe479 fe469
private def fe481 := mux 0 fe268 fe468 fe480
private def fe482 := bit fe478 19
private def fe483 := parens fe482
private def fe484 := complement fe483
private def fe485 := cat 116 [fe482, fe484, fe482, fe484, fe482, fe484, fe482, fe484]
private def fe486 := mux 113 fe418 fe485 fe453
private def fe487 := mux 109 fe268 fe235 fe486
private def fb488 := bank "TageTable_2" "tage_u_256x8" "tage_u_8_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe466⟩,
    ⟨"R0_en",3,fe396⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe477⟩,
    ⟨"W0_addr",0,fe481⟩,
    ⟨"W0_en",106,fe435⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe444⟩,
    ⟨"W0_mask",106,fe487⟩]
private def fe489 := net "_tage_table_16_ext_R0_data" 48
private def fb490 := bank "TageTable_3" "tage_table_256x48" "tage_table_16_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe466⟩,
    ⟨"R0_en",3,fe396⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe489⟩,
    ⟨"W0_addr",0,fe470⟩,
    ⟨"W0_en",3,fe406⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe475⟩,
    ⟨"W0_mask",106,fe415⟩]
private def fe491 := net "_tage_u_16_ext_R0_data" 8
private def fb492 := bank "TageTable_3" "tage_u_256x8" "tage_u_16_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe466⟩,
    ⟨"R0_en",3,fe396⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe491⟩,
    ⟨"W0_addr",0,fe481⟩,
    ⟨"W0_en",106,fe435⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe444⟩,
    ⟨"W0_mask",106,fe487⟩]
private def fe493 := net "_tage_table_32_ext_R0_data" 52
private def fe494 := net "wdata_3" 13
private def fe495 := net "wdata_2" 13
private def fe496 := net "wdata_1" 13
private def fe497 := net "wdata_0" 13
private def fe498 := cat 0 [fe494, fe495, fe496, fe497]
private def fb499 := bank "TageTable_4" "tage_table_128x52" "tage_table_32_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe395⟩,
    ⟨"R0_en",3,fe396⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe493⟩,
    ⟨"W0_addr",0,fe400⟩,
    ⟨"W0_en",3,fe406⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe498⟩,
    ⟨"W0_mask",106,fe415⟩]
private def fe500 := net "_tage_u_32_ext_R0_data" 8
private def fe501 := mux 0 fe418 fe420 fe399
private def fe502 := mux 0 fe268 fe398 fe501
private def fb503 := bank "TageTable_4" "tage_u_128x8" "tage_u_32_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe395⟩,
    ⟨"R0_en",3,fe396⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe500⟩,
    ⟨"W0_addr",0,fe502⟩,
    ⟨"W0_en",106,fe435⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe444⟩,
    ⟨"W0_mask",106,fe455⟩]
private def fe504 := net "_tage_table_64_ext_R0_data" 52
private def fb505 := bank "TageTable_5" "tage_table_128x52" "tage_table_64_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe395⟩,
    ⟨"R0_en",3,fe396⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe504⟩,
    ⟨"W0_addr",0,fe400⟩,
    ⟨"W0_en",3,fe406⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe498⟩,
    ⟨"W0_mask",106,fe415⟩]
private def fe506 := net "_tage_u_64_ext_R0_data" 8
private def fb507 := bank "TageTable_5" "tage_u_128x8" "tage_u_64_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe395⟩,
    ⟨"R0_en",3,fe396⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe506⟩,
    ⟨"W0_addr",0,fe502⟩,
    ⟨"W0_en",106,fe435⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe444⟩,
    ⟨"W0_mask",106,fe455⟩]
private def fe508 := net "_ram_ext_R0_data" 413
private def fe509 := lit 2 0x0
private def fe510 := net "io_enq_bits_btb_mispredicts" 8
private def fe511 := net "io_enq_bits_pc" 40
private def fe512 := lit 17 0x0
private def fe513 := net "io_enq_bits_ghist_old_history" 64
private def fe514 := net "io_enq_bits_ghist_new_saw_branch_not_taken" 1
private def fe515 := net "io_enq_bits_ghist_new_saw_branch_taken" 1
private def fe516 := lit 40 0x0
private def fe517 := net "io_enq_bits_meta_1" 120
private def fe518 := net "io_enq_bits_meta_0" 120
private def fe519 := cat 108 [fe509, fe510, fe511, fe512, fe513, fe514, fe515, fe516, fe517, fe518]
private def fb520 := bank "Queue2_BranchPredictionUpdate" "ram_2x413" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe1⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe508⟩,
    ⟨"W0_addr",0,fe5⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe519⟩]
private def fe521 := net "bpd_idx" 5
private def fe522 := net "_ghist_0_ext_R0_data" 72
private def fe523 := net "enq_ptr" 5
private def fe524 := net "_GEN" 72
private def fb525 := bank "FetchTargetQueue" "ghist_32x72" "ghist_0_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe521⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe522⟩,
    ⟨"W0_addr",0,fe523⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe524⟩]
private def fe526 := net "idx" 5
private def fe527 := net "_ghist_1_ext_R0_data" 72
private def fb528 := bank "FetchTargetQueue" "ghist_32x72" "ghist_1_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe526⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe527⟩,
    ⟨"W0_addr",0,fe523⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe524⟩]
private def fe529 := net "_meta_ext_R0_data" 240
private def fe530 := net "io_enq_bits_bpd_meta_1" 120
private def fe531 := net "io_enq_bits_bpd_meta_0" 120
private def fe532 := cat 0 [fe530, fe531]
private def fb533 := bank "FetchTargetQueue" "meta_32x240" "meta_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe521⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe529⟩,
    ⟨"W0_addr",0,fe523⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe532⟩]
private def fe534 := net "refill_one_beat" 1
private def fe535 := net "_GEN_1" 8
private def fe536 := net "io_req_bits_addr" 39
private def fe537 := part fe536 11 4
private def fe538 := lit 7 0x0
private def fe539 := bit fe536 3
private def fe540 := cat 0 [fe538, fe539]
private def fe541 := plus fe537 fe540
private def fe542 := mux 0 fe534 fe535 fe541
private def fe543 := net "_GEN_0" 1
private def fe544 := net "wdata_0_0" 64
private def fe545 := repeatBits 8 fe544
private def fe546 := net "_dataArrayB0_ext_RW0_rdata" 512
private def fe547 := net "_wmask_T_1" 8
private def fb548 := bank "ICache" "dataArrayB_256x512" "dataArrayB0_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"RW0_addr",106,fe542⟩,
    ⟨"RW0_en",4,fe543⟩,
    ⟨"RW0_clk",3,fe3⟩,
    ⟨"RW0_wmode",0,fe534⟩,
    ⟨"RW0_wdata",0,fe545⟩,
    ⟨"RW0_rdata",0,fe546⟩,
    ⟨"RW0_wmask",0,fe547⟩]
private def fe549 := mux 0 fe534 fe535 fe537
private def fe550 := net "wdata_1_0" 64
private def fe551 := repeatBits 8 fe550
private def fe552 := net "_dataArrayB1_ext_RW0_rdata" 512
private def fb553 := bank "ICache" "dataArrayB_256x512" "dataArrayB1_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"RW0_addr",2,fe549⟩,
    ⟨"RW0_en",4,fe543⟩,
    ⟨"RW0_clk",3,fe3⟩,
    ⟨"RW0_wmode",0,fe534⟩,
    ⟨"RW0_wdata",0,fe551⟩,
    ⟨"RW0_rdata",0,fe552⟩,
    ⟨"RW0_wmask",0,fe547⟩]
private def fe554 := net "refill_done" 1
private def fe555 := net "refill_paddr" 32
private def fe556 := part fe555 11 6
private def fe557 := net "tag_array_tag_rdata_addr" 6
private def fe558 := mux 0 fe554 fe556 fe557
private def fe559 := net "tag_array_tag_rdata_en" 1
private def fe560 := disj 0 fe559 fe554
private def fe561 := part fe555 31 12
private def fe562 := repeatBits 8 fe561
private def fe563 := net "_tag_array_ext_RW0_rdata" 160
private def fe564 := net "tag_array_MPORT_mask_7" 1
private def fe565 := net "tag_array_MPORT_mask_6" 1
private def fe566 := net "tag_array_MPORT_mask_5" 1
private def fe567 := net "tag_array_MPORT_mask_4" 1
private def fe568 := net "tag_array_MPORT_mask_3" 1
private def fe569 := net "tag_array_MPORT_mask_2" 1
private def fe570 := net "tag_array_MPORT_mask_1" 1
private def fe571 := net "tag_array_MPORT_mask_0" 1
private def fe572 := cat 108 [fe564, fe565, fe566, fe567, fe568, fe569, fe570, fe571]
private def fb573 := bank "ICache" "tag_array_64x160" "tag_array_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"RW0_addr",2,fe558⟩,
    ⟨"RW0_en",4,fe560⟩,
    ⟨"RW0_clk",3,fe3⟩,
    ⟨"RW0_wmode",0,fe534⟩,
    ⟨"RW0_wdata",0,fe562⟩,
    ⟨"RW0_rdata",0,fe563⟩,
    ⟨"RW0_wmask",106,fe572⟩]
private def fe574 := net "io_deq_bits_data" 64
private def fb575 := bank "BranchKillableQueue_11" "ram_8x64" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe176⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe574⟩,
    ⟨"W0_addr",0,fe177⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",0,fe240⟩]
private def fe576 := net "_ram_ext_R0_data" 537
private def fe577 := net "io_enq_bits_uop_inst" 32
private def fe578 := net "io_enq_bits_uop_debug_inst" 32
private def fe579 := net "io_enq_bits_uop_is_rvc" 1
private def fe580 := net "io_enq_bits_uop_debug_pc" 40
private def fe581 := net "io_enq_bits_uop_iq_type_3" 1
private def fe582 := net "io_enq_bits_uop_iq_type_2" 1
private def fe583 := net "io_enq_bits_uop_iq_type_1" 1
private def fe584 := net "io_enq_bits_uop_iq_type_0" 1
private def fe585 := net "io_enq_bits_uop_fu_code_9" 1
private def fe586 := net "io_enq_bits_uop_fu_code_8" 1
private def fe587 := net "io_enq_bits_uop_fu_code_7" 1
private def fe588 := net "io_enq_bits_uop_fu_code_6" 1
private def fe589 := net "io_enq_bits_uop_fu_code_5" 1
private def fe590 := net "io_enq_bits_uop_fu_code_4" 1
private def fe591 := net "io_enq_bits_uop_fu_code_3" 1
private def fe592 := net "io_enq_bits_uop_fu_code_2" 1
private def fe593 := net "io_enq_bits_uop_fu_code_1" 1
private def fe594 := net "io_enq_bits_uop_fu_code_0" 1
private def fe595 := net "io_enq_bits_uop_iw_issued" 1
private def fe596 := net "io_enq_bits_uop_iw_issued_partial_agen" 1
private def fe597 := net "io_enq_bits_uop_iw_issued_partial_dgen" 1
private def fe598 := net "io_enq_bits_uop_iw_p1_speculative_child" 3
private def fe599 := net "io_enq_bits_uop_iw_p2_speculative_child" 3
private def fe600 := net "io_enq_bits_uop_iw_p1_bypass_hint" 1
private def fe601 := net "io_enq_bits_uop_iw_p2_bypass_hint" 1
private def fe602 := net "io_enq_bits_uop_iw_p3_bypass_hint" 1
private def fe603 := net "io_enq_bits_uop_dis_col_sel" 3
private def fe604 := net "io_enq_bits_uop_br_mask" 16
private def fe605 := net "io_enq_bits_uop_br_tag" 4
private def fe606 := net "io_enq_bits_uop_br_type" 4
private def fe607 := net "io_enq_bits_uop_is_sfb" 1
private def fe608 := net "io_enq_bits_uop_is_fence" 1
private def fe609 := net "io_enq_bits_uop_is_fencei" 1
private def fe610 := net "io_enq_bits_uop_is_sfence" 1
private def fe611 := net "io_enq_bits_uop_is_amo" 1
private def fe612 := net "io_enq_bits_uop_is_eret" 1
private def fe613 := net "io_enq_bits_uop_is_sys_pc2epc" 1
private def fe614 := net "io_enq_bits_uop_is_rocc" 1
private def fe615 := net "io_enq_bits_uop_is_mov" 1
private def fe616 := net "io_enq_bits_uop_ftq_idx" 5
private def fe617 := net "io_enq_bits_uop_edge_inst" 1
private def fe618 := net "io_enq_bits_uop_pc_lob" 6
private def fe619 := net "io_enq_bits_uop_taken" 1
private def fe620 := net "io_enq_bits_uop_imm_rename" 1
private def fe621 := net "io_enq_bits_uop_imm_sel" 3
private def fe622 := net "io_enq_bits_uop_pimm" 5
private def fe623 := net "io_enq_bits_uop_imm_packed" 20
private def fe624 := net "io_enq_bits_uop_op1_sel" 2
private def fe625 := net "io_enq_bits_uop_op2_sel" 3
private def fe626 := net "io_enq_bits_uop_fp_ctrl_ldst" 1
private def fe627 := net "io_enq_bits_uop_fp_ctrl_wen" 1
private def fe628 := net "io_enq_bits_uop_fp_ctrl_ren1" 1
private def fe629 := net "io_enq_bits_uop_fp_ctrl_ren2" 1
private def fe630 := net "io_enq_bits_uop_fp_ctrl_ren3" 1
private def fe631 := net "io_enq_bits_uop_fp_ctrl_swap12" 1
private def fe632 := net "io_enq_bits_uop_fp_ctrl_swap23" 1
private def fe633 := net "io_enq_bits_uop_fp_ctrl_typeTagIn" 2
private def fe634 := net "io_enq_bits_uop_fp_ctrl_typeTagOut" 2
private def fe635 := net "io_enq_bits_uop_fp_ctrl_fromint" 1
private def fe636 := net "io_enq_bits_uop_fp_ctrl_toint" 1
private def fe637 := net "io_enq_bits_uop_fp_ctrl_fastpipe" 1
private def fe638 := net "io_enq_bits_uop_fp_ctrl_fma" 1
private def fe639 := net "io_enq_bits_uop_fp_ctrl_div" 1
private def fe640 := net "io_enq_bits_uop_fp_ctrl_sqrt" 1
private def fe641 := net "io_enq_bits_uop_fp_ctrl_wflags" 1
private def fe642 := net "io_enq_bits_uop_fp_ctrl_vec" 1
private def fe643 := net "io_enq_bits_uop_rob_idx" 7
private def fe644 := net "io_enq_bits_uop_ldq_idx" 6
private def fe645 := net "io_enq_bits_uop_stq_idx" 6
private def fe646 := net "io_enq_bits_uop_rxq_idx" 2
private def fe647 := net "io_enq_bits_uop_pdst" 7
private def fe648 := net "io_enq_bits_uop_prs1" 7
private def fe649 := net "io_enq_bits_uop_prs2" 7
private def fe650 := net "io_enq_bits_uop_prs3" 7
private def fe651 := net "io_enq_bits_uop_ppred" 5
private def fe652 := net "io_enq_bits_uop_prs1_busy" 1
private def fe653 := net "io_enq_bits_uop_prs2_busy" 1
private def fe654 := net "io_enq_bits_uop_prs3_busy" 1
private def fe655 := net "io_enq_bits_uop_ppred_busy" 1
private def fe656 := net "io_enq_bits_uop_stale_pdst" 7
private def fe657 := net "io_enq_bits_uop_exception" 1
private def fe658 := net "io_enq_bits_uop_exc_cause" 64
private def fe659 := net "io_enq_bits_uop_mem_cmd" 5
private def fe660 := net "io_enq_bits_uop_mem_size" 2
private def fe661 := net "io_enq_bits_uop_mem_signed" 1
private def fe662 := net "io_enq_bits_uop_uses_ldq" 1
private def fe663 := net "io_enq_bits_uop_uses_stq" 1
private def fe664 := net "io_enq_bits_uop_is_unique" 1
private def fe665 := net "io_enq_bits_uop_flush_on_commit" 1
private def fe666 := net "io_enq_bits_uop_csr_cmd" 3
private def fe667 := net "io_enq_bits_uop_ldst_is_rs1" 1
private def fe668 := net "io_enq_bits_uop_ldst" 6
private def fe669 := net "io_enq_bits_uop_lrs1" 6
private def fe670 := net "io_enq_bits_uop_lrs2" 6
private def fe671 := net "io_enq_bits_uop_lrs3" 6
private def fe672 := net "io_enq_bits_uop_dst_rtype" 2
private def fe673 := net "io_enq_bits_uop_lrs1_rtype" 2
private def fe674 := net "io_enq_bits_uop_lrs2_rtype" 2
private def fe675 := net "io_enq_bits_uop_frs3_en" 1
private def fe676 := net "io_enq_bits_uop_fcn_dw" 1
private def fe677 := net "io_enq_bits_uop_fcn_op" 5
private def fe678 := net "io_enq_bits_uop_fp_val" 1
private def fe679 := net "io_enq_bits_uop_fp_rm" 3
private def fe680 := net "io_enq_bits_uop_fp_typ" 2
private def fe681 := net "io_enq_bits_uop_xcpt_pf_if" 1
private def fe682 := net "io_enq_bits_uop_xcpt_ae_if" 1
private def fe683 := net "io_enq_bits_uop_xcpt_ma_if" 1
private def fe684 := net "io_enq_bits_uop_bp_debug_if" 1
private def fe685 := net "io_enq_bits_uop_bp_xcpt_if" 1
private def fe686 := net "io_enq_bits_uop_debug_fsrc" 3
private def fe687 := net "io_enq_bits_uop_debug_tsrc" 3
private def fe688 := net "io_enq_bits_addr_bits" 40
private def fe689 := net "io_enq_bits_data_bits" 64
private def fe690 := cat 108 [fe577, fe578, fe579, fe580, fe581, fe582, fe583, fe584, fe585, fe586, fe587, fe588, fe589, fe590, fe591, fe592, fe593, fe594, fe595, fe596, fe597, fe598, fe599, fe600, fe601, fe602, fe603, fe604, fe605, fe606, fe607, fe608, fe609, fe610, fe611, fe612, fe613, fe614, fe615, fe616, fe617, fe618, fe619, fe620, fe621, fe622, fe623, fe624, fe625, fe626, fe627, fe628, fe629, fe630, fe631, fe632, fe633, fe634, fe635, fe636, fe637, fe638, fe639, fe640, fe641, fe642, fe643, fe644, fe645, fe646, fe647, fe648, fe649, fe650, fe651, fe652, fe653, fe654, fe655, fe656, fe657, fe658, fe659, fe660, fe661, fe662, fe663, fe664, fe665, fe666, fe667, fe668, fe669, fe670, fe671, fe672, fe673, fe674, fe675, fe676, fe677, fe678, fe679, fe680, fe681, fe682, fe683, fe684, fe685, fe686, fe687, fe688, fe689]
private def fb691 := bank "Queue4_STQEntry" "ram_4x537" "ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"R0_addr",0,fe246⟩,
    ⟨"R0_en",3,fe2⟩,
    ⟨"R0_clk",2,fe3⟩,
    ⟨"R0_data",0,fe576⟩,
    ⟨"W0_addr",0,fe248⟩,
    ⟨"W0_en",3,fe6⟩,
    ⟨"W0_clk",2,fe3⟩,
    ⟨"W0_data",106,fe690⟩]
private def fe692 := net "l2_tlb_ram_MPORT_en" 1
private def fe693 := net "r_idx" 9
private def fe694 := net "l2_tlb_ram_s1_rdata_addr" 9
private def fe695 := mux 0 fe692 fe693 fe694
private def fe696 := net "s0_valid" 1
private def fe697 := disj 0 fe696 fe692
private def fe698 := net "l2_refill" 1
private def fe699 := net "r_req_addr" 27
private def fe700 := part fe699 26 9
private def fe701 := net "r_pte_ppn" 44
private def fe702 := part fe701 19 0
private def fe703 := net "r_pte_d" 1
private def fe704 := net "r_pte_a" 1
private def fe705 := net "r_pte_u" 1
private def fe706 := net "r_pte_x" 1
private def fe707 := net "r_pte_w" 1
private def fe708 := net "r_pte_r" 1
private def fe709 := cat 110 [fe700, fe702, fe703, fe704, fe705, fe706, fe707, fe708]
private def fe710 := parity fe709
private def fe711 := cat 108 [fe710, fe700, fe702, fe703, fe704, fe705, fe706, fe707, fe708]
private def fe712 := net "_l2_tlb_ram_ext_RW0_rdata" 45
private def fb713 := bank "PTW" "l2_tlb_ram_512x45" "l2_tlb_ram_ext" [
    ⟨"fcClear",0,fe0⟩,
    ⟨"RW0_addr",2,fe695⟩,
    ⟨"RW0_en",4,fe697⟩,
    ⟨"RW0_clk",3,fe3⟩,
    ⟨"RW0_wmode",0,fe698⟩,
    ⟨"RW0_wdata",106,fe711⟩,
    ⟨"RW0_rdata",0,fe712⟩]
def firrtl : List Instance := [
  ⟨"buffer.nodeIn_b_q.ram_ext", fb16⟩,
  ⟨"buffer.nodeIn_d_q.ram_ext", fb21⟩,
  ⟨"buffer.nodeOut_a_q.ram_ext", fb25⟩,
  ⟨"buffer.nodeOut_c_q.ram_ext", fb28⟩,
  ⟨"buffer.nodeOut_e_q.ram_ext", fb30⟩,
  ⟨"buffer_1.nodeIn_b_q.ram_ext", fb34⟩,
  ⟨"buffer_1.nodeIn_d_q.ram_ext", fb37⟩,
  ⟨"buffer_1.nodeOut_a_q.ram_ext", fb40⟩,
  ⟨"buffer_1.nodeOut_c_q.ram_ext", fb43⟩,
  ⟨"buffer_1.nodeOut_e_q.ram_ext", fb30⟩,
  ⟨"buffer_2.nodeIn_d_q.ram_ext", fb46⟩,
  ⟨"buffer_2.nodeOut_a_q.ram_ext", fb51⟩,
  ⟨"core.bregfile.regfile_ext", fb76⟩,
  ⟨"core.fp_pipeline.fp_exe_unit_0.queue.ram_ext", fb84⟩,
  ⟨"core.fp_pipeline.fregfile.rfs_0.rf.regfile_ext", fb93⟩,
  ⟨"core.immregfile.regfile_ext", fb110⟩,
  ⟨"core.iregfile.rfs_0.rf.regfile_ext", fb137⟩,
  ⟨"core.iregfile.rfs_1.rf.regfile_ext", fb137⟩,
  ⟨"core.pregfile.regfile_ext", fb142⟩,
  ⟨"core.rob.rob_compact_uop_mem_ext", fb175⟩,
  ⟨"core.unique_exe_unit_0.io_ifpu_resp_queue.ram_ext", fb178⟩,
  ⟨"dcache.data.array_0_0_ext", fb191⟩,
  ⟨"dcache.data.array_1_0_ext", fb195⟩,
  ⟨"dcache.data.array_2_0_ext", fb199⟩,
  ⟨"dcache.data.array_3_0_ext", fb203⟩,
  ⟨"dcache.data.array_4_0_ext", fb207⟩,
  ⟨"dcache.data.array_5_0_ext", fb211⟩,
  ⟨"dcache.data.array_6_0_ext", fb215⟩,
  ⟨"dcache.data.array_7_0_ext", fb219⟩,
  ⟨"dcache.meta_0.tag_array_ext", fb237⟩,
  ⟨"dcache.mshrs.mshrs_0.rpq.main.ram_ext", fb245⟩,
  ⟨"dcache.mshrs.mshrs_1.rpq.main.ram_ext", fb245⟩,
  ⟨"dcache.mshrs.mshrs_2.rpq.main.ram_ext", fb245⟩,
  ⟨"dcache.mshrs.mshrs_3.rpq.main.ram_ext", fb245⟩,
  ⟨"dcache.mshrs.respq.ram_ext", fb250⟩,
  ⟨"dcache.mshrs.sdq_ext", fb256⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_0_ext", fb276⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_1_ext", fb289⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_2_ext", fb302⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_3_ext", fb315⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_4_ext", fb328⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_5_ext", fb341⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_6_ext", fb354⟩,
  ⟨"frontend.bpd.banked_predictors_0.bim.bim_col_7_ext", fb367⟩,
  ⟨"frontend.bpd.banked_predictors_0.btb.btb_data_way_0_ext", fb376⟩,
  ⟨"frontend.bpd.banked_predictors_0.btb.btb_data_way_1_ext", fb379⟩,
  ⟨"frontend.bpd.banked_predictors_0.btb.btb_ebtb_ext", fb388⟩,
  ⟨"frontend.bpd.banked_predictors_0.btb.btb_meta_way_0_ext", fb392⟩,
  ⟨"frontend.bpd.banked_predictors_0.btb.btb_meta_way_1_ext", fb394⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_0_1.tage_table_2_ext", fb416⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_0_1.tage_u_2_ext", fb456⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_1_1.tage_table_4_ext", fb458⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_1_1.tage_u_4_ext", fb465⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_2_1.tage_table_8_ext", fb476⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_2_1.tage_u_8_ext", fb488⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_3_1.tage_table_16_ext", fb490⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_3_1.tage_u_16_ext", fb492⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_4_1.tage_table_32_ext", fb499⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_4_1.tage_u_32_ext", fb503⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_5_1.tage_table_64_ext", fb505⟩,
  ⟨"frontend.bpd.banked_predictors_0.tage.tt_5_1.tage_u_64_ext", fb507⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_0_ext", fb276⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_1_ext", fb289⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_2_ext", fb302⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_3_ext", fb315⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_4_ext", fb328⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_5_ext", fb341⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_6_ext", fb354⟩,
  ⟨"frontend.bpd.banked_predictors_1.bim.bim_col_7_ext", fb367⟩,
  ⟨"frontend.bpd.banked_predictors_1.btb.btb_data_way_0_ext", fb376⟩,
  ⟨"frontend.bpd.banked_predictors_1.btb.btb_data_way_1_ext", fb379⟩,
  ⟨"frontend.bpd.banked_predictors_1.btb.btb_ebtb_ext", fb388⟩,
  ⟨"frontend.bpd.banked_predictors_1.btb.btb_meta_way_0_ext", fb392⟩,
  ⟨"frontend.bpd.banked_predictors_1.btb.btb_meta_way_1_ext", fb394⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_0_1.tage_table_2_ext", fb416⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_0_1.tage_u_2_ext", fb456⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_1_1.tage_table_4_ext", fb458⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_1_1.tage_u_4_ext", fb465⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_2_1.tage_table_8_ext", fb476⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_2_1.tage_u_8_ext", fb488⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_3_1.tage_table_16_ext", fb490⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_3_1.tage_u_16_ext", fb492⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_4_1.tage_table_32_ext", fb499⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_4_1.tage_u_32_ext", fb503⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_5_1.tage_table_64_ext", fb505⟩,
  ⟨"frontend.bpd.banked_predictors_1.tage.tt_5_1.tage_u_64_ext", fb507⟩,
  ⟨"frontend.f4_btb_corrections.ram_ext", fb520⟩,
  ⟨"frontend.ftq.ghist_0_ext", fb525⟩,
  ⟨"frontend.ftq.ghist_1_ext", fb528⟩,
  ⟨"frontend.ftq.meta_ext", fb533⟩,
  ⟨"frontend.icache.dataArrayB0_ext", fb548⟩,
  ⟨"frontend.icache.dataArrayB1_ext", fb553⟩,
  ⟨"frontend.icache.tag_array_ext", fb573⟩,
  ⟨"lsu.retry_queue.ram_ext", fb575⟩,
  ⟨"lsu.stq_execute_queue.ram_ext", fb691⟩,
  ⟨"ptw.l2_tlb_ram_ext", fb713⟩]
end

meta section
open Lean Elab Command

-- Only discovery and byte capture happen here. Visit hierarchy from the
-- actual root, count replicas separately, retain complete instance blocks
-- in source order, and collect the width token at each sampled net use.
private def capture (id : Name) (file : String) : CommandElabM Unit := do
  let bytes ← IO.FS.readBinFile file
  let some text := String.fromUTF8? bytes | throwError "non-UTF8 BOOM source"
  let mut modules : Std.HashMap String String := {}
  let mut leaves : Std.HashSet String := {}
  for chunk in (text.splitOn "\nmodule ").tail! do
    let name := (chunk.takeWhile (· != '(')).copy
    if modules.contains name then throwError "duplicate {name}"
    let [body,_] := chunk.splitOn "\nendmodule\n" | throwError "invalid module {name}"
    if body.contains " Memory[0:" then leaves := leaves.insert name
    modules := modules.insert name body
  let mut pending := [("BoomTile","")]
  let mut rows := #[]
  for _ in [:32] do
    let mut next := []
    for (owner,path) in pending do
      let some body := modules[owner]? | throwError "missing {owner}"
      let memOwner := body.contains "_ext ("
      let mut names : Std.HashMap String String := {}
      let mut blocks := #[]
      let mut block := ""
      let mut inst := ""
      let mut active := false
      for line in body.splitOn "\n" do
        if active then
          block := block ++ line ++ "\n"
          if line == "  );" then
            blocks := blocks.push (inst,block)
            active := false
        else if line.endsWith " (" then
          if let ["","",child,key,"("] := line.splitOn " " then
            if leaves.contains child then
              active := true
              inst := path ++ key
              block := line ++ "\n"
            else if modules.contains child then
              next := (child,path ++ key ++ ".") :: next
        else if memOwner &&
            (line.startsWith "  input " || line.startsWith "  output " ||
             line.startsWith "  wire " || line.startsWith "  var logic ") then
          let xs := (line.splitOn " ").filter (!·.isEmpty)
          let fields := if xs.head! == "var" then xs.drop 2 else xs.drop 1
          let wide := fields.head!.startsWith "["
          let word := fields[if wide then 1 else 0]!
          let sym := (word.takeWhile (fun c => c.isAlphanum || c == '_')).copy
          if names.contains sym then throwError "duplicate net {owner}.{sym}"
          names := names.insert sym (if wide then fields.head! else "")
      if active then throwError "unterminated memory instance in {owner}"
      for (key,span) in blocks do
        if ["core.rob.rob_debug_wdata_ext","core.rob.rob_debug_wdata_1_ext",
            "core.rob.rob_debug_wdata_2_ext"].contains key then continue
        let mut decls := ""
        for line in (span.splitOn "\n").tail! do
          let rhs := if line.startsWith "    ." then (line.dropWhile (· != '(')).copy else line
          for word in rhs.split (fun c => !(c.isAlphanum || c == '_' || c == '\'')) do
            let sym := word.copy
            if sym.isEmpty || sym.toList.head!.isDigit then continue
            let some ty := names[sym]? | throwError "missing {owner}.{sym}"
            decls := decls ++ ty ++ sym ++ ";"
        let raw := (key ++ "\nmodule " ++ owner ++ "(\n" ++ decls ++ span).toUTF8.data
        let val := mkApp2 (mkConst ``Bytes.mk) (mkRawNatLit raw.size)
          (mkRawNatLit (raw.foldr (fun c n => c.toNat + 256*n) 0))
        rows := rows.push (key,val)
    pending := next
    if pending.isEmpty then break
  unless pending.isEmpty do throwError "memory hierarchy too deep"
  let data := (rows.toList.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd
  let ty := mkConst ``Bytes
  let result := data.foldr (fun e tail => mkApp3 (mkConst ``List.cons [.zero]) ty e tail)
    (mkApp (mkConst ``List.nil [.zero]) ty)
  liftCoreM <| Lean.addDecl (forceExpose := true) <| .defnDecl {
    name := id, levelParams := [], type := mkApp (mkConst ``List [.zero]) ty,
    hints := .regular 1, safety := .safe, value := result }
end

run_cmd capture `CIRCTSSA.MemorySource.rawHW "hw.BoomTile.sv"
run_cmd capture `CIRCTSSA.MemorySource.rawRef "firrtl.BoomTile.sv"

noncomputable section
theorem sourceHW : rawHW = hw.map source := by decide +kernel
theorem sourceRef : rawRef = firrtl.map source := by decide +kernel
end
end CIRCTSSA.MemorySource
