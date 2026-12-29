// Simulation-only RVFI subset. Transactions use right-aligned memory data
// and masks based at the effective address. The boot trampoline retires first.
wire [2:0] retiring;
wire [63:0] orders [0:2];
RVFIOrder orderer(clock,reset,retiring,orders[0],orders[1],orders[2]);
integer observed = 0;
task automatic retire;
  input [63:0] rvfi_order;
  input [39:0] pc;
  input [31:0] insn;
  input [4:0] rd;
  input [63:0] rddata;
  input load, store;
  input [39:0] addr;
  input [1:0] size;
  input [63:0] storedata;
  reg [7:0] rm, wm;
  reg [63:0] ea, value, rdata, wdata;
  reg [63:0] bytes;
  begin
    if (rvfi_order !== observed) $fatal(1,"noncontiguous RVFI order");
    if ((^{pc,insn,rd,load,store}) === 1'bx || insn[1:0] != 2'b11)
      $fatal(1, "unknown retirement or compressed instruction at %h", pc);
    case (insn[6:0])
      7'h03, 7'h13, 7'h17, 7'h1b, 7'h33, 7'h37, 7'h3b, 7'h67, 7'h6f:
        if (rd != insn[11:7]) $fatal(1,"wrong integer destination at %h", pc);
      7'h23, 7'h63:
        if (rd != 0) $fatal(1,"unexpected integer write at %h", pc);
      default: $fatal(1,"unsupported retirement at %h", pc);
    endcase
    if (load != (insn[6:0] == 7'h03) || store != (insn[6:0] == 7'h23))
      $fatal(1, "unsupported or inconsistent memory class at %h", pc);
    if (load || store) begin
      if ((^{addr,size}) === 1'bx || size != insn[13:12] || addr[39:16] != 24'h008000 ||
          ((addr & ((1 << size)-1)) != 0) || (load && rd == 0))
        $fatal(1, "unsupported memory event at %h", pc);
    end
    rm = load ? ((9'd1 << (1 << size))-1) : 0;
    wm = store ? ((9'd1 << (1 << size))-1) : 0;
    ea = (load || store) ? {{24{addr[39]}},addr} : 0;
    value = rd == 0 ? 0 : rddata;
    bytes = 64'hffffffffffffffff >> (64-(8 << size));
    rdata = load ? value & bytes : 0;
    wdata = store ? storedata & bytes : 0;
    if ((^{value,ea,rm,wm,rdata,wdata}) === 1'bx)
      $fatal(1, "unknown data in retirement at %h", pc);
    $display("RVFI %h %h %h %h %h %h %h %h %h %h",rvfi_order,{{24{pc[39]}},pc},
      insn,rd,value,ea,rm,wm,rdata,wdata);
    observed = observed + 1;
    if (observed == count + 3) begin
      $display("PASS RVFI %0d instructions",observed);
      $finish;
    end
  end
endtask
