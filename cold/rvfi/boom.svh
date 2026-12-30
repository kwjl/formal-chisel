// Large BOOM v4 exports a zero trace bus. Instead, keep the dispatch
// metadata by physical ROB entry, and sample the actual register-file
// write ports and live load/store queues on architectural retirement.
reg [39:0] dispatch_pc [0:127];
reg [31:0] dispatch_insn [0:127];
reg [4:0] dispatch_ldq [0:127], dispatch_stq [0:127];
reg [63:0] physical [0:127];
reg [127:0] allocated, written;

`define LSU `RVFI_TILE.lsu
`define ROB `RVFI_TILE.core.rob
`define RF `RVFI_TILE.core.iregfile
assign retiring = {`ROB.io_commit_arch_valids_2,`ROB.io_commit_arch_valids_1,`ROB.io_commit_arch_valids_0};
wire [23:0] ld_valid, st_valid;
wire [6:0] ld_rob [0:23], st_rob [0:23];
wire [39:0] ld_addr [0:23], st_addr [0:23];
wire [1:0] ld_size [0:23], st_size [0:23];
wire [63:0] st_data [0:23];
`define QUEUE(N) \
  assign ld_valid[N] = `LSU.ldq_valid_``N & `LSU.ldq_addr_``N``_valid; \
  assign st_valid[N] = `LSU.stq_valid_``N & `LSU.stq_addr_``N``_valid & `LSU.stq_data_``N``_valid; \
  assign ld_rob[N] = `LSU.ldq_uop_``N``_rob_idx; \
  assign st_rob[N] = `LSU.stq_uop_``N``_rob_idx; \
  assign ld_addr[N] = `LSU.ldq_addr_``N``_bits; \
  assign st_addr[N] = `LSU.stq_addr_``N``_bits; \
  assign ld_size[N] = `LSU.ldq_uop_``N``_mem_size; \
  assign st_size[N] = `LSU.stq_uop_``N``_mem_size; \
  assign st_data[N] = `LSU.stq_data_``N``_bits;
`QUEUE(0)  `QUEUE(1)  `QUEUE(2)  `QUEUE(3)  `QUEUE(4)  `QUEUE(5)
`QUEUE(6)  `QUEUE(7)  `QUEUE(8)  `QUEUE(9)  `QUEUE(10) `QUEUE(11)
`QUEUE(12) `QUEUE(13) `QUEUE(14) `QUEUE(15) `QUEUE(16) `QUEUE(17)
`QUEUE(18) `QUEUE(19) `QUEUE(20) `QUEUE(21) `QUEUE(22) `QUEUE(23)

`define WRITE(N) \
  if (`RF.io_write_ports_``N``_valid) begin \
    physical[`RF.io_write_ports_``N``_bits_addr] <= `RF.io_write_ports_``N``_bits_data; \
    written[`RF.io_write_ports_``N``_bits_addr] <= 1; \
  end

// Physical zero can back a nonzero architectural register. Invalidate
// every allocated integer tag so no new owner inherits the prior write.
`define DISPATCH(N) \
  if (`ROB.io_enq_valids_``N) begin \
    allocated[`ROB.io_enq_uops_``N``_rob_idx] <= 1; \
    dispatch_pc[`ROB.io_enq_uops_``N``_rob_idx] <= `RVFI_TILE.core.io_lsu_dis_uops_``N``_bits_debug_pc; \
    dispatch_insn[`ROB.io_enq_uops_``N``_rob_idx] <= `RVFI_TILE.core.io_lsu_dis_uops_``N``_bits_debug_inst; \
    dispatch_ldq[`ROB.io_enq_uops_``N``_rob_idx] <= `RVFI_TILE.core.io_lsu_dis_uops_``N``_bits_ldq_idx[4:0]; \
    dispatch_stq[`ROB.io_enq_uops_``N``_rob_idx] <= `RVFI_TILE.core.io_lsu_dis_uops_``N``_bits_stq_idx[4:0]; \
    if (`ROB.io_enq_uops_``N``_dst_rtype == 0) \
      written[`ROB.io_enq_uops_``N``_pdst] <= 0; \
  end

task automatic commit;
  input [1:0] port;
  input [6:0] pdst;
  input [5:0] ldst;
  input [1:0] dest;
  input load, store;
  reg [6:0] idx;
  reg [4:0] l, s, rd;
  begin
    idx = {`ROB.rob_head,port};
    if (allocated[idx] !== 1) $fatal(1,"missing BOOM ROB allocation %h",idx);
    allocated[idx] <= 0;
`ifdef PAIR_RVFI
    // A retired FENCE rw,rw occupies an STQ entry without store data.
    if (dispatch_insn[idx] == 32'h0330000f) store = 0;
`endif
    l = dispatch_ldq[idx];
    s = dispatch_stq[idx];
    rd = (dest == 0) ? ldst[4:0] : 0;
    if (rd != 0 && written[pdst] !== 1)
      $fatal(1,"unwritten BOOM register %h at PC %h",pdst,dispatch_pc[idx]);
    if (load && (ld_valid[l] !== 1 || ld_rob[l] !== idx))
      $fatal(1,"BOOM load queue mismatch at ROB %h index %h",idx,l);
    if (store && (st_valid[s] !== 1 || st_rob[s] !== idx))
      $fatal(1,"BOOM store queue mismatch at ROB %h index %h",idx,s);
    retire(orders[port],dispatch_pc[idx],dispatch_insn[idx],rd,physical[pdst],load,store,
      load ? ld_addr[l] : st_addr[s],load ? ld_size[l] : st_size[s],st_data[s]);
  end
endtask

`define COMMIT(N) \
  if (`ROB.io_commit_arch_valids_``N) \
    commit(N,`ROB.io_commit_uops_``N``_pdst,`ROB.io_commit_uops_``N``_ldst, \
           `ROB.io_commit_uops_``N``_dst_rtype,`ROB.io_commit_uops_``N``_uses_ldq, \
           `ROB.io_commit_uops_``N``_uses_stq);
`ifndef PAIR_RVFI
`include "pins.svh"
`endif
always @(posedge clock) begin
`ifndef PAIR_RVFI
  if (!reset && pins != 0) sample_pins();
`endif
  if (reset) begin
    allocated <= 0;
    written <= 0;
  end else begin
    if ((^retiring) === 1'bx) $fatal(1,"unknown BOOM architectural valid");
    if (`ROB.io_com_xcpt_valid !== 0) $fatal(1,"BOOM exception");
    `COMMIT(0)
    `COMMIT(1)
    `COMMIT(2)
    `WRITE(0)
    `WRITE(1)
    `WRITE(2)
    `WRITE(3)
    `WRITE(4)
    `DISPATCH(0)
    `DISPATCH(1)
    `DISPATCH(2)
  end
end
`undef LSU
`undef ROB
`undef RF
`undef QUEUE
`undef WRITE
`undef COMMIT
`undef DISPATCH
