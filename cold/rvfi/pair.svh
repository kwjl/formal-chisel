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
    if (load !== (insn[6:0] == 7'h03) || store !== (insn[6:0] == 7'h23))
      $fatal(1, "unexpected load/store flags at %h",pc);
    $fdisplay(logfd,"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d",
      cycle,rank,pc,insn,rd,rd == 0 ? 64'd0 : rddata,load,store,
      load || store ? addr : 40'd0,load || store ? size : 2'd0,store ? storedata : 64'd0);
  end
endtask
`include "boom.svh"
