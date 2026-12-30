// One copy per real tile. Keep the shared ROB, RF and queue observer.
// The litmus includes fences, mhartid and a final MMIO marker. Retain
// every architectural retirement even if it has no regular memory effect.
wire [2:0] retiring;
wire [63:0] orders [0:2];
RVFIOrder orderer(clock,reset,retiring,orders[0],orders[1],orders[2]);
integer logfd;
initial begin
  logfd = $fopen(`RVFI_LOG, "w");
  if (!logfd) $fatal(1, "cannot create hart log");
end
`ifdef ATOMIC_RVFI
reg done = 0;
`include "reservation.svh"
`endif
task automatic retire;
  input [63:0] rank;
  input [39:0] pc;
  input [31:0] insn;
  input [4:0] rd;
  input [63:0] rddata;
  input load, store;
  input [39:0] addr;
  input [1:0] size;
  input [63:0] storedata;
  begin
`ifdef ATOMIC_RVFI
    // Record each program through the first terminal JAL. An SC carries
    // its attempted value even when its result indicates a failed store.
    if (done) disable retire;
    if (insn == 32'h0000006f) done = 1;
    if (insn[6:0] == 7'h2f) begin
      if (insn !== 32'h1002b62f && insn !== 32'h18b2b62f && insn !== 32'h00b2b62f)
        $fatal(1, "unsupported atomic instruction %h", insn);
`ifdef RVFI_ROCKET
      // Rocket takes the value from WB and the operand from S1.
      if (load !== 1 || store !== 0) $fatal(1, "Rocket atomic without WB");
`else
      // BOOM takes LR from the LDQ and AMO/SC from the STQ.
      if (load !== (insn[31:27] == 2) || store !== (insn[31:27] != 2))
        $fatal(1, "BOOM atomic queue mismatch");
`endif
      load = 1;
      store = insn[31:27] != 2;
    end else
`endif
    if (load !== (insn[6:0] == 7'h03) || store !== (insn[6:0] == 7'h23))
      $fatal(1, "unexpected load/store flags at %h",pc);
    $fdisplay(logfd,"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d",
      cycle,rank,pc,insn,rd,rd == 0 ? 64'd0 : rddata,load,store,
      load || store ? addr : 40'd0,load || store ? size : 2'd0,store ? storedata : 64'd0);
  end
endtask
`ifdef RVFI_ROCKET
`include "rocket.svh"
`else
`include "boom.svh"
`endif
