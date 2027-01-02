import BoomROBText
import Lean.Elab.Command
meta import Lean.Elab.Command
meta import Init

/- The cycle counter, ROB head and ROB tail. The clocked statement
   constructors carry both the original text and their synchronous
   semantics. These writers only observe current values, including
   when an implicit hold follows a false enable. The upstream CSR
   read mux, commit and enqueue decisions remain
   inputs to the local equations. -/
namespace CIRCTSSA.Shell.More
open Channels
open Private.Ports (regs pins)
open BoomSRAM (Bytes join)
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

structure Field (α : Type) where
  text : Bytes
  value : α

def mux {n : Nat} (c : Field Bool) (x y : Field (BitVec n)) (gap : Bytes := " ") :=
  Field.mk (join [c.text,gap,"? ",x.text,gap,": ",y.text])
    (bif c.value then x.value else y.value)

def put {n : Nat} (name : Bytes) (x : Field (BitVec n)) (gap : Bytes := " ") (pad : Bytes := "      ") :=
  Field.mk (join [pad,name," <=",gap,x.text,";\n"]) x.value

def branch {n : Nat} (c : Field Bool) (x y : Field (BitVec n)) :=
  Field.mk (join ["if (",c.text,")\n",x.text,"    else ",y.text])
    (bif c.value then x.value else y.value)

def enabled {n : Nat} (c : Field Bool) (x : Field (BitVec n)) (prior : BitVec n) :=
  Field.mk (join ["if (",c.text,")\n",x.text]) (bif c.value then x.value else prior)

def writer {n : Nat} (hw : Bool) (clock name : Bytes) (clear reset : Bool)
    (body : Field (BitVec n)) :=
  let kind : Bytes := if hw then "always_ff" else "always"
  Field.mk (join ["  ",kind," @(posedge ",clock,") begin\n    if (fcClear) begin\n      ",
    name," <= '0;\n    end else begin\n    if (reset)\n      ",name," <= ",
    Bytes.dec n,"'h0;\n    else",body.text,
    "  end // ",kind," @(posedge)\n  end // fcClear\n"])
    (bif clear || reset then BitVec.ofNat n 0 else body.value)

def sep {n : Nat} (s : Bytes) (b : Field (BitVec n)) := { b with text := s ++ b.text }

-- Split high/low counter, with a write override for both halves.
-- The carry is from the original six low bits on this edge.
structure Count where
  clear : Bool
  reset : Bool
  hi : BitVec 58
  lo : BitVec 6
  inhibit : Bool
  stall : Bool
  write : Bool
  bits : BitVec 64
  mask : BitVec 64
  deriving Inhabited

def count (hw : Bool) (c : Count) :=
  let low := (0#1 ++ c.lo) + (0#6 ++ BitVec.ofBool (!c.stall))
  let carry := low.getLsbD 6 && !c.inhibit
  let en := Field.mk (if hw then "_GEN_10" else "_GEN_51") c.write
  let wlo := if hw then Field.mk "_GEN_13" ((c.bits &&& c.mask).extractLsb' 0 6)
    else Field.mk "_GEN_46" (c.bits.extractLsb' 0 6 &&& c.mask.extractLsb' 0 6)
  let whi := if hw then Field.mk "_GEN_11" ((c.bits &&& c.mask).extractLsb' 6 58)
    else Field.mk "_wdata_T_2[63:6] & _wdata_T_6[63:6]"
      (c.bits.extractLsb' 6 58 &&& c.mask.extractLsb' 6 58)
  let bump := Field.mk "large_1 + 58'h1" (c.hi + 1#58)
  let l := if hw then
      sep "\n" (put "small_1" (mux en wlo (mux ⟨"~_reg_mcountinhibit_0", !c.inhibit⟩
        ⟨"_GEN_9[5:0]", low.extractLsb' 0 6⟩ ⟨"small_1", c.lo⟩)))
    else
      let go := put "small_1" ⟨"nextSmall_1[5:0]", low.extractLsb' 0 6⟩
      let hold := Field.mk ((Bytes.str "if (reg_mcountinhibit[0]) begin\n    end\n    else\n") ++ go.text)
        (bif c.inhibit then c.lo else go.value)
      sep " " (branch en (put "small_1" wlo) hold)
  let h := if hw then
      sep "\n" (put "large_1" (mux en whi (mux ⟨"_GEN_9[6] & ~_reg_mcountinhibit_0", carry⟩
        bump ⟨"large_1", c.hi⟩)) "\n        ")
    else
      sep " " (branch en (put "large_1" whi)
        (enabled ⟨"nextSmall_1[6] & ~(reg_mcountinhibit[0])", carry⟩ (put "large_1" bump) c.hi))
  let small := writer hw "io_ungated_clock" "small_1" c.clear c.reset l
  let large := writer hw "io_ungated_clock" "large_1" c.clear c.reset h
  Field.mk (small.text ++ large.text) (large.value ++ small.value)

structure Rob where
  clear : Bool
  reset : Bool
  head : BitVec 5
  tail : BitVec 5
  state : BitVec 2
  redirect : Bool
  target : BitVec 7
  partiallyFilled : Bool
  valid : BitVec 3
  commit : BitVec 3
  enqueue : BitVec 3
  stall : Bool
  deriving Inhabited

def finished (r : Rob) :=
  (r.commit != 0#3) && ((r.commit ^^^ r.valid) == 0#3) &&
    !(r.partiallyFilled && (r.head == r.tail) && !r.redirect)

def front (hw : Bool) (r : Rob) :=
  let inc := r.head + 1#5
  let body := if hw then
      sep "\n" (put "rob_head" ⟨"_GEN_2059", bif finished r then inc else r.head⟩)
    else
      sep " " (enabled ⟨"finished_committing_row",finished r⟩ (put "rob_head" ⟨"_next_rob_head_T",inc⟩) r.head)
  writer hw "clock" "rob_head" r.clear r.reset body

def back (hw : Bool) (r : Rob) :=
  let zero := r.state == 0#2
  let ready := r.state == 1#2
  let rollback := r.state == 3#2
  let advance := (r.enqueue != 0#3) && !r.stall
  let addr := r.target.extractLsb' 2 5 + 1#5
  let next := r.tail + 1#5
  let head := Field.mk "rob_head" r.head
  let branchKill := Field.mk "io_brupdate_b2_mispredict" r.redirect
  let body := if hw then
      let jump := mux branchKill ⟨"_io_brupdate_b2_uop_rob_idx_6to2 + 5'h1",addr⟩
        ⟨"rob_tail",r.tail⟩ "\n                  "
      let push := mux ⟨"_GEN_2058",!r.redirect && advance⟩ ⟨"_GEN_2057",next⟩ jump "\n              "
      let rewind := mux ⟨"_GEN_2064",!zero && !ready && rollback⟩ head push "\n          "
      sep "\n" (put "rob_tail" rewind "\n        ")
    else
      let jump := put "rob_tail" ⟨"io_brupdate_b2_uop_rob_idx[6:2] + 5'h1",addr⟩ " " "        "
      let push := put "rob_tail" ⟨"rob_tail + 5'h1",next⟩ " " "        "
      let rewind := put "rob_tail" head
      let body := join [" if (_GEN_2012 | ~io_rollback_0) begin\n      if (",branchKill.text,
        ")\n", jump.text, "      else if (_GEN_2009)\n",push.text,
        "    end\n    else\n",rewind.text]
      Field.mk body (bif (zero || ready) || !rollback then
         (bif branchKill.value then jump.value else bif advance then push.value else r.tail)
         else rewind.value)
  writer hw "clock" "rob_tail" r.clear r.reset body

-- Text is independent of the runtime net valuation.
def writers (hw : Bool) (c : Count) (r : Rob) :=
  (count hw c).text ++ (front hw r).text ++ (back hw r).text

theorem static (hw : Bool) (c : Count) (r : Rob) :
    writers hw c r = writers hw default default := by cases hw <;> rfl

-- Normalize the priority-encoded writer trees emitted for conditional
-- nonblocking assignments. The old, new and incremented data may be
-- completely unrelated. Prove selection separately from arithmetic.
theorem highPriority (clear reset write carry : Bool) (old data inc : BitVec 58) :
    (bif clear || reset then 0#58 else bif write then data else bif carry then inc else old) =
    (let live := !clear && !reset
     let free := !write && live
     bif free && !carry then old else
       bif carry && free then inc else bif live && write then data else 0#58) := by
  cases clear <;> cases reset <;> cases write <;> cases carry <;> rfl

theorem lowPriority (clear reset write inhibit : Bool) (old data inc : BitVec 6) :
    (bif clear || reset then 0#6 else bif write then data else bif inhibit then old else inc) =
    (let live := !clear && !reset
     let free := !write && live
     bif free && inhibit then old else bif !inhibit && free then inc else
       bif (!reset && clear) || !(live && write) then 0#6 else data) := by
  cases clear <;> cases reset <;> cases write <;> cases inhibit <;> rfl

theorem headPriority (clear reset done : Bool) (old inc : BitVec 5) :
    (bif clear || reset then 0#5 else bif done then inc else old) =
    (let kill := !reset && clear
     let live := !clear && !reset
     bif (kill || !live) || done then
       (bif kill || !(live && done) then 0#5 else inc)
     else old) := by
  cases clear <;> cases reset <;> cases done <;> rfl

theorem tailPriority (clear reset ordinary redirect enqueue : Bool) (old head inc target : BitVec 5) :
    (bif clear || reset then 0#5 else bif ordinary then
      (bif redirect then target else bif enqueue then inc else old) else head) =
    (let kill := !reset && clear
     let live := !clear && !reset
     let go := ordinary && live
     let jump := redirect && go
     let rewind := live && !ordinary
     let push := !redirect && go
     bif (((jump || kill) || rewind) || !push) || enqueue then
       (bif jump then target else bif kill then 0#5 else bif rewind then head else
         bif push then (bif enqueue then inc else old) else 0#5)
     else old) := by
  cases clear <;> cases reset <;> cases ordinary <;> cases redirect <;> cases enqueue <;> rfl

def decode (addr : BitVec 12) :=
  let low := addr ^^^ 4095#12
  let atBit := fun (v : BitVec 12) (n : Nat) => BitVec.ofBool (v.getLsbD n)
  (atBit low 1 ++ atBit low 2 ++ atBit low 3 ++ atBit low 4 ++ atBit low 5 ++
    atBit low 6 ++ atBit low 7 ++ atBit addr 8 ++ atBit addr 9 ++ atBit low 10 ++
    atBit addr 11) == 2047#11

def counter (k : Status.Locations) (f : Values) (inhibit wfi cease valid command writeData : Nat)
    (native : Bool) (addrIndex : Nat) (rdata : BitVec 64) : Count :=
  let cmd := BitVec.ofNat 3 (f command) &&& (bit f valid ++ 3#2)
  let addr := (BitVec.ofNat 64 (f addrIndex)).extractLsb' 0 12
  let valid := cmd != 0#3
  let conflict := fun a => valid && (addr == a) && false
  let stall := conflict 3858#12 || conflict 1985#12 || conflict 2056#12 || conflict 2048#12
  let allow := if native then !stall else true
  let wen := (cmd == 6#3) || (cmd == 7#3) || (cmd == 5#3)
  let data := BitVec.ofNat 64 (f writeData)
  let bits := (bif cmd.getLsbD 1 then rdata else 0#64) ||| data
  let mask := (bif cmd.extractLsb' 0 2 == 3#2 then data else 0#64) ^^^ 18446744073709551615#64
  ⟨FIFO.high f 28, top k.delay f, BitVec.ofNat 58 (f k.high), BitVec.ofNat 6 (f k.low),
   (BitVec.ofNat 5 (f inhibit)).getLsbD 0, FIFO.high f wfi || FIFO.high f cease,
   (wen && allow) && decode addr, bits, mask⟩

def queue (k : Status.Locations) (f : Values) (state mispredict idx part : Nat)
    (committing enqueuing : BitVec 3) (stall : Bool) : Rob :=
  let h := BitVec.ofNat 5 (f k.head)
  let column := fun (indices : List Nat) =>
    Status.row (Status.column (fun i => bit f (k.validBase + indices.getD i 0)) 31) h
  ⟨FIFO.high f 28, top k.delay f, h, BitVec.ofNat 5 (f k.tail),
    BitVec.ofNat 2 (f state), FIFO.high f mispredict, BitVec.ofNat 7 (f idx), FIFO.high f part,
    column Status.lane2 ++ column Status.lane1 ++ column Status.lane0,
    committing, enqueuing, stall⟩

theorem swap (clear reset : Bool) : (clear || reset) = (reset || clear) := by
  cases clear <;> cases reset <;> rfl

namespace HW
noncomputable def cycle (f : Values) :=
  open PrivateHW.CSRProof in
  counter Status.hw f 7145 7239 7117 29827 29721 29715 true 29714 (x103064 f)

noncomputable def inputs (f : Values) :=
  open PrivateHW.RegisterProof in
  queue Status.hw f 18558 6638 6743 17927 (x184944 f) (x179991 f) (x57992 f)

noncomputable def time (f : Values) := (count true (cycle f)).value
noncomputable def head (f : Values) := (front true (inputs f)).value
noncomputable def tail (f : Values) := (back true (inputs f)).value

theorem bank1 (f : Values) :
    time f = PrivateHW.read1 (CIRCTSSA.Private.Next.edge PrivateHW.tile PrivateHW.rows
        (regs PrivateHW.tile f) (pins PrivateHW.tile f)).2 := by
  rw [PrivateHW.bank1]
  simp only [time,count,writer,sep,put,mux,cycle,counter,invert,if_true]
  rw [swap (FIFO.high f 28)]
  rfl

theorem bank2 (f : Values) :
    head f = PrivateHW.read2 (CIRCTSSA.Private.Next.edge PrivateHW.tile PrivateHW.rows
        (regs PrivateHW.tile f) (pins PrivateHW.tile f)).2 := by
  rw [PrivateHW.bank2]
  simp only [head,front,writer,sep,put,finished,inputs,queue,Status.atHead,invert,if_true]
  rw [swap (FIFO.high f 28)]
  rfl

theorem bank3 (f : Values) :
    tail f = PrivateHW.read3 (CIRCTSSA.Private.Next.edge PrivateHW.tile PrivateHW.rows
        (regs PrivateHW.tile f) (pins PrivateHW.tile f)).2 := by
  rw [PrivateHW.bank3]
  simp only [tail,back,writer,sep,put,mux,inputs,queue,invert,if_true]
  rw [swap (FIFO.high f 28)]
  rfl
end HW

namespace FIRRTL
noncomputable def cycle (f : Values) :=
  open PrivateFIRRTL.CSRProof in
  counter Status.ref f 5689 5778 5665 13748 13744 13742 false 13741 (x75617 f)

noncomputable def inputs (f : Values) :=
  open PrivateFIRRTL.RegisterProof in
  queue Status.ref f 12355 5594 5605 11835 (x142240 f) (x137775 f) (x37600 f)

noncomputable def time (f : Values) := (count false (cycle f)).value
noncomputable def head (f : Values) := (front false (inputs f)).value
noncomputable def tail (f : Values) := (back false (inputs f)).value

theorem bank1 (f : Values) :
    time f = PrivateFIRRTL.read1 (CIRCTSSA.Private.Next.edge PrivateFIRRTL.tile PrivateFIRRTL.rows
        (regs PrivateFIRRTL.tile f) (pins PrivateFIRRTL.tile f)).2 := by
  rw [PrivateFIRRTL.bank1]
  simp only [time,count,writer,sep,put,branch,enabled,cycle,counter,Bool.false_eq_true,if_false,Bool.and_true]
  rw [swap (FIFO.high f 28), highPriority, lowPriority]
  simp only [invert]
  rfl

theorem bank2 (f : Values) :
    head f = PrivateFIRRTL.read2 (CIRCTSSA.Private.Next.edge PrivateFIRRTL.tile PrivateFIRRTL.rows
        (regs PrivateFIRRTL.tile f) (pins PrivateFIRRTL.tile f)).2 := by
  rw [PrivateFIRRTL.bank2]
  simp only [head,front,writer,sep,enabled,put,finished,inputs,queue,Status.atHead,Bool.false_eq_true,if_false]
  rw [swap (FIFO.high f 28), headPriority]
  simp only [invert]
  rfl

theorem bank3 (f : Values) :
    tail f = PrivateFIRRTL.read3 (CIRCTSSA.Private.Next.edge PrivateFIRRTL.tile PrivateFIRRTL.rows
        (regs PrivateFIRRTL.tile f) (pins PrivateFIRRTL.tile f)).2 := by
  rw [PrivateFIRRTL.bank3]
  simp only [tail,back,writer,sep,put,inputs,queue,Bool.false_eq_true,if_false]
  rw [swap (FIFO.high f 28), tailPriority]
  simp only [invert]
  rfl
end FIRRTL

-- Check the definitions that feed each local update as well as the
-- complete clocked statements. The scanned fields are in file order.
def nativeFeeds : Bytes := join [
  Bytes.str "  wire      [11:0] _GEN_123 = ~io_rw_addr;\n",
  Bytes.str "  assign _GEN_117 = _GEN_123[3];\n",
  Bytes.str "  assign _GEN_116 = _GEN_123[4];\n",
  Bytes.str "  assign _GEN_115 = _GEN_123[5];\n",
  Bytes.str "  assign _GEN_114 = _GEN_123[6];\n",
  Bytes.str "  assign _GEN_113 = _GEN_123[7];\n",
  Bytes.str "  assign _GEN_111 = _GEN_123[10];\n",
  Bytes.str "  assign _io_rw_addr_8 = io_rw_addr[8];\n",
  Bytes.str "  assign _io_rw_addr_9 = io_rw_addr[9];\n",
  Bytes.str "  wire             _GEN_142 = |io_rw_cmd;\n",
  Bytes.str "  wire             _GEN_143 = _GEN_142 & io_rw_addr == 12'hF12;\n",
  Bytes.str "  wire             _GEN_144 = _GEN_142 & io_rw_addr == 12'h7C1;\n",
  Bytes.str "  wire             _GEN_145 = _GEN_142 & io_rw_addr == 12'h808;\n",
  Bytes.str "  wire             _GEN_146 = _GEN_142 & io_rw_addr == 12'h800;\n",
  Bytes.str "  wire             _GEN_147 =\n",
  Bytes.str "    _GEN_143 & io_customCSRs_3_stall | _GEN_144 & io_customCSRs_2_stall | _GEN_145\n",
  Bytes.str "    & io_customCSRs_1_stall | _GEN_146 & io_customCSRs_0_stall;\n",
  Bytes.str "  assign _GEN_92 = (io_rw_cmd == 3'h6 | (&io_rw_cmd) | io_rw_cmd == 3'h5) & ~_GEN_147;\n",
  Bytes.str "  wire             _GEN_154 =\n",
  Bytes.str "    &{_GEN_123[1],\n",
  Bytes.str "      _GEN_123[2],\n",
  Bytes.str "      _GEN_117,\n",
  Bytes.str "      _GEN_116,\n",
  Bytes.str "      _GEN_115,\n",
  Bytes.str "      _GEN_114,\n",
  Bytes.str "      _GEN_113,\n",
  Bytes.str "      _io_rw_addr_8,\n",
  Bytes.str "      _io_rw_addr_9,\n",
  Bytes.str "      _GEN_111,\n",
  Bytes.str "      io_rw_addr[11]};\n",
  Bytes.str "  wire      [63:0] _GEN_181 = ~((&(io_rw_cmd[1:0])) ? io_rw_wdata : 64'h0);\n",
  Bytes.str "  assign _GEN_58 = ((io_rw_cmd[1] ? _GEN_180 : 64'h0) | io_rw_wdata) & _GEN_181;\n",
  Bytes.str "  assign _GEN_13 = _GEN_58[5:0];\n",
  Bytes.str "  assign _GEN_11 = _GEN_58[63:6];\n",
  Bytes.str "  assign _GEN_10 = _GEN_92 & _GEN_154;\n",
  Bytes.str "  assign _reg_mcountinhibit_0 = reg_mcountinhibit[0];\n",
  Bytes.str "  wire             _GEN_182 = reg_wfi | io_status_cease_r;\n",
  Bytes.str "  assign _GEN_9 = {1'h0, small_1} + {6'h0, ~_GEN_182};\n",
  Bytes.str "  wire      [2:0]        _GEN_2194 = {io_enq_valids_2, io_enq_valids_1, io_enq_valids_0};\n",
  Bytes.str "  assign _GEN_2076 = rob_state == 2'h0;\n",
  Bytes.str "  assign _GEN_2075 = rob_state == 2'h1;\n",
  Bytes.str "  assign _GEN_2074 = ~_GEN_2076 & ~_GEN_2075;\n",
  Bytes.str "  assign _GEN_2073 = &rob_state;\n",
  Bytes.str "  wire                   _GEN_2195 = rob_head == rob_tail;\n",
  Bytes.str "  wire      [2:0]        _GEN_2196 = {_GEN_2070, _GEN_2068, _GEN_2066};\n",
  Bytes.str "  assign _GEN_2064 = _GEN_2074 & _GEN_2073;\n",
  Bytes.str "  wire      [2:0]        _GEN_2211 = {_GEN_2063, _GEN_2062, _GEN_2061};\n",
  Bytes.str "  assign _GEN_2060 =\n",
  Bytes.str "    (|_GEN_2211) & (_GEN_2211 ^ _GEN_2196) == 3'h0\n",
  Bytes.str "    & ~(r_partial_row & _GEN_2195 & ~io_brupdate_b2_mispredict);\n",
  Bytes.str "  assign _GEN_2059 = _GEN_2060 ? rob_head + 5'h1 : rob_head;\n",
  Bytes.str "  wire                   _GEN_2212 = |_GEN_2194;\n",
  Bytes.str "  wire                   _GEN_2213 = _GEN_2212 & ~io_enq_partial_stall;\n",
  Bytes.str "  assign _GEN_2058 = ~io_brupdate_b2_mispredict & _GEN_2213;\n",
  Bytes.str "  assign _GEN_2057 = rob_tail + 5'h1;\n",
  Bytes.str "  assign _io_brupdate_b2_uop_rob_idx_6to2 = io_brupdate_b2_uop_rob_idx[6:2];\n",
  Bytes.str "  assign io_csr_resp_valid = c_valid_REG;\n",
  Bytes.str "  assign io_csr_resp_bits_uop_csr_cmd = c_bits_uop_REG_csr_cmd;\n",
  Bytes.str "  assign io_csr_resp_bits_data = c_bits_data_REG;\n",
  Bytes.str "  assign io_csr_resp_bits_addr = c_bits_addr_REG[11:0];\n",
  Bytes.str "    .io_rw_addr                 (_unique_exe_unit_0_io_csr_resp_bits_addr),\n",
  Bytes.str "    .io_rw_cmd\n",
  Bytes.str "      (_unique_exe_unit_0_io_csr_resp_bits_uop_csr_cmd\n",
  Bytes.str "       & {_unique_exe_unit_0_io_csr_resp_valid, 2'h3}),\n",
  Bytes.str "    .io_rw_wdata                (_unique_exe_unit_0_io_csr_resp_bits_data),\n",
  Bytes.str "    .io_customCSRs_0_stall      (1'h0),\n",
  Bytes.str "    .io_customCSRs_1_stall      (1'h0),\n",
  Bytes.str "    .io_customCSRs_2_stall      (1'h0),\n",
  Bytes.str "    .io_customCSRs_3_stall      (1'h0),\n"]

def referenceFeeds : Bytes := join [
  Bytes.str "  wire      [6:0]  nextSmall_1 = {1'h0, small_1} + {6'h0, ~io_csr_stall_0};\n",
  Bytes.str "  wire      [11:0] decoded_addr_decoded_decoded_invInputs = ~io_rw_addr;\n",
  Bytes.str "  wire             decoded_addr_104_2 =\n",
  Bytes.str "    &{decoded_addr_decoded_decoded_invInputs[1],\n",
  Bytes.str "      decoded_addr_decoded_decoded_invInputs[2],\n",
  Bytes.str "      decoded_addr_decoded_decoded_invInputs[3],\n",
  Bytes.str "      decoded_addr_decoded_decoded_invInputs[4],\n",
  Bytes.str "      decoded_addr_decoded_decoded_invInputs[5],\n",
  Bytes.str "      decoded_addr_decoded_decoded_invInputs[6],\n",
  Bytes.str "      decoded_addr_decoded_decoded_invInputs[7],\n",
  Bytes.str "      io_rw_addr[8],\n",
  Bytes.str "      io_rw_addr[9],\n",
  Bytes.str "      decoded_addr_decoded_decoded_invInputs[10],\n",
  Bytes.str "      io_rw_addr[11]};\n",
  Bytes.str "  wire      [63:0] _wdata_T_2 = (io_rw_cmd[1] ? io_rw_rdata_0 : 64'h0) | io_rw_wdata;\n",
  Bytes.str "  wire      [63:0] _wdata_T_6 = ~((&(io_rw_cmd[1:0])) ? io_rw_wdata : 64'h0);\n",
  Bytes.str "  assign io_csr_stall_0 = reg_wfi | io_status_cease_r;\n",
  Bytes.str "  wire             _csr_wen_T_4 = io_rw_cmd == 3'h6 | (&io_rw_cmd) | io_rw_cmd == 3'h5;\n",
  Bytes.str "  wire      [5:0]  _GEN_46 = _wdata_T_2[5:0] & _wdata_T_6[5:0];\n",
  Bytes.str "  wire             _GEN_51 = _csr_wen_T_4 & decoded_addr_104_2;\n",
  Bytes.str "  wire      [2:0]       _GEN_31 = {io_enq_valids_2, io_enq_valids_1, io_enq_valids_0};\n",
  Bytes.str "  wire                  io_rollback_0 = &rob_state;\n",
  Bytes.str "  wire                  _empty_T = rob_head == rob_tail;\n",
  Bytes.str "  wire                  finished_committing_row =\n",
  Bytes.str "    (|{will_commit_2, will_commit_1, will_commit_0})\n",
  Bytes.str "    & ({will_commit_2, will_commit_1, will_commit_0}\n",
  Bytes.str "       ^ {_GEN_1522[rob_head], _GEN_1066[rob_head], _GEN_32[rob_head]}) == 3'h0\n",
  Bytes.str "    & ~(r_partial_row & _empty_T & ~io_brupdate_b2_mispredict);\n",
  Bytes.str "  wire      [4:0]       _next_rob_head_T = rob_head + 5'h1;\n",
  Bytes.str "  wire                  _io_ready_T = rob_state == 2'h1;\n",
  Bytes.str "  wire                  _GEN_2003 = |_GEN_31;\n",
  Bytes.str "  wire                  _GEN_2009 = _GEN_2003 & ~io_enq_partial_stall;\n",
  Bytes.str "  wire                  _GEN_2012 = rob_state == 2'h0 | _io_ready_T;\n",
  Bytes.str "  assign io_csr_resp_valid = c_valid_REG;\n",
  Bytes.str "  assign io_csr_resp_bits_uop_csr_cmd = c_bits_uop_REG_csr_cmd;\n",
  Bytes.str "  assign io_csr_resp_bits_data = c_bits_data_REG;\n",
  Bytes.str "  assign io_csr_resp_bits_addr = c_bits_addr_REG[11:0];\n",
  Bytes.str "    .io_rw_addr                 (_unique_exe_unit_0_io_csr_resp_bits_addr),\n",
  Bytes.str "    .io_rw_cmd\n",
  Bytes.str "      (_unique_exe_unit_0_io_csr_resp_bits_uop_csr_cmd\n",
  Bytes.str "       & {_unique_exe_unit_0_io_csr_resp_valid, 2'h3}),\n",
  Bytes.str "    .io_rw_wdata                (_unique_exe_unit_0_io_csr_resp_bits_data),\n"]

end

meta section
open Lean Elab Command

def feedNames (hw csr : Bool) : List String :=
  if csr then
    if hw then ["_GEN_9","_GEN_10","_GEN_11","_GEN_13","_GEN_58","_GEN_92","_GEN_181","_GEN_182",
      "_reg_mcountinhibit_0","_GEN_154","_GEN_123","_GEN_117","_GEN_116","_GEN_115","_GEN_114",
      "_GEN_113","_io_rw_addr_8","_io_rw_addr_9","_GEN_111","_GEN_147","_GEN_142","_GEN_143",
      "_GEN_144","_GEN_145","_GEN_146"]
    else ["nextSmall_1","_GEN_51","_GEN_46","_wdata_T_2","_wdata_T_6","io_csr_stall_0","_csr_wen_T_4",
      "decoded_addr_104_2","decoded_addr_decoded_decoded_invInputs"]
  else
    if hw then ["_GEN_2059","_GEN_2058","_GEN_2057","_GEN_2064","_GEN_2060","_GEN_2073",
      "_GEN_2074","_GEN_2075","_GEN_2076","_GEN_2211","_GEN_2196","_GEN_2195","_GEN_2213",
      "_GEN_2212","_GEN_2194","_io_brupdate_b2_uop_rob_idx_6to2"]
    else ["finished_committing_row","_next_rob_head_T","_GEN_2012","_GEN_2009","io_rollback_0",
      "_io_ready_T","_GEN_2003","_empty_T","_GEN_31"]

def capture (id : Name) (path : String) (hw : Bool) : CommandElabM Unit := do
  let txt ← IO.FS.readFile path
  let mut bodies := ""
  let mut defs := ""
  for (name,csr) in [("CSRFile",true),("Rob",false)] do
    let [_,tail] := txt.splitOn ("\nmodule " ++ name ++ "(\n") | throwError "expected one {name}"
    let body :: _ :: _ := tail.splitOn "\nendmodule" | throwError "unterminated {name}"
    let ls := (body.splitOn "\n").toArray
    let mut pending := feedNames hw csr
    let mut targets := if csr then ["small_1","large_1"] else ["rob_head","rob_tail"]
    for i in [:ls.size] do
      let line := ls[i]!
      if line.startsWith "  always" then
        let some assignment := ls[i+2]? | throwError "truncated {name} block"
        let some key := targets.find? (fun n => assignment.startsWith ("      " ++ n ++ " <="))
          | continue
        let mut j := i
        while j < ls.size && ls[j]! != "  end // fcClear" do j := j+1
        unless j < ls.size do throwError "unterminated {key}"
        bodies := bodies ++ String.intercalate "\n" (ls.extract i (j+1)).toList ++ "\n"
        targets := targets.erase key
      if line.startsWith "  assign " || line.startsWith "  wire " then
        let lhs := (line.splitOn " =").head!
        let key := (lhs.splitOn " ").getLast!
        unless (feedNames hw csr).contains key do continue
        unless pending.contains key do throwError "duplicate {name}.{key}"
        let mut j := i
        while j < ls.size && !(ls[j]!.endsWith ";") do j := j+1
        unless j < ls.size do throwError "unterminated {key}"
        defs := defs ++ String.intercalate "\n" (ls.extract i (j+1)).toList ++ "\n"
        pending := pending.erase key
    unless pending.isEmpty && targets.isEmpty do throwError "missing {name} nets {pending}, writers {targets}"
  for line in txt.splitOn "\n" do
    if ["  assign io_csr_resp_valid =", "  assign io_csr_resp_bits_addr =",
        "  assign io_csr_resp_bits_data =", "  assign io_csr_resp_bits_uop_csr_cmd =",
        "    .io_rw_addr ","    .io_rw_cmd", "    .io_rw_wdata ",
        "      (_unique_exe_unit_0_io_csr_resp_bits_uop_csr_cmd",
        "       & {_unique_exe_unit_0_io_csr_resp_valid"].any (fun s => line.startsWith s) ||
        (line.startsWith "    .io_customCSRs_" && line.contains "_stall ") then
      defs := defs ++ line ++ "\n"
  let data := (bodies ++ defs).toUTF8.data
  let value := mkApp2 (mkConst ``Bytes.mk) (mkRawNatLit data.size)
    (mkRawNatLit (data.foldr (fun c n => c.toNat + 256*n) 0))
  liftCoreM <| Lean.addDecl (forceExpose := true) <| .defnDecl {
    name := id, levelParams := [], type := mkConst ``Bytes, hints := .regular 1, safety := .safe, value }
end

run_cmd capture `CIRCTSSA.Shell.More.rawHW "hw.BoomTile.sv" true
run_cmd capture `CIRCTSSA.Shell.More.rawRef "firrtl.BoomTile.sv" false

noncomputable def text (hw : Bool) (c : Count) (r : Rob) :=
  writers hw c r ++ (if hw then nativeFeeds else referenceFeeds)

noncomputable def accepts (hw : Bool) (source : Bytes) :=
  decide (source = text hw default default)

theorem capturedHW : accepts true rawHW = true := by
  rw [accepts,decide_eq_true_eq]
  decide +kernel

theorem capturedRef : accepts false rawRef = true := by
  rw [accepts,decide_eq_true_eq]
  decide +kernel

theorem checked (hw : Bool) (source : Bytes) (ok : accepts hw source = true)
    (c : Count) (r : Rob) : source = text hw c r := by
  rw [accepts,decide_eq_true_eq] at ok
  rw [ok,text,text,static hw c r]

end CIRCTSSA.Shell.More
