// Single memory at address 0 holds the first store for the following load.
// Instruction fetches use 0x80000000. Both stage-3 variants are synchronous.
module test;
  reg clock=0, reset=1;
  always #5 clock=~clock;
  reg [31:0] instructions [0:63];
  reg [31:0] expected [0:8];
  reg seen_reset_vector=0;
  integer cycles=0, i, writes=0;
  initial begin
    for (i=0;i<64;i=i+1) instructions[i]=32'h00000013;
    instructions[0] =32'h01300093; // addi x1,x0,19
    instructions[1] =32'h01700113; // addi x2,x0,23
    `ifdef REMAP_ADD
    instructions[2] =32'h0020818b; // add using the custom opcode in the modified source
    `else
    instructions[2] =32'h002081b3; // add x3,x1,x2
    `endif
    instructions[3] =32'h00302023; // sw x3,0(x0)
    instructions[4] =32'h00002203; // lw x4,0(x0)
    instructions[5] =32'h00120213; // addi x4,x4,1
    instructions[6] =32'h00420463; // beq x4,x4,8
    instructions[7] =32'h00002623; // sw x0,12(x0), must be skipped
    instructions[8] =32'h00402223; // sw x4,4(x0)
    instructions[9] =32'hf14022f3; // csrrs x5,mhartid,x0
    instructions[10]=32'h00502423; // sw x5,8(x0)
    instructions[11]=32'h34021073; // csrrw x0,mscratch,x4
    instructions[12]=32'h34002373; // csrrs x6,mscratch,x0
    instructions[13]=32'h00602623; // sw x6,12(x0)
    instructions[14]=32'h41335393; // srai x7,x6,19
    instructions[15]=32'hff938393; // addi x7,x7,-7
    instructions[16]=32'h4013d393; // srai x7,x7,1
    instructions[17]=32'h00702823; // sw x7,16(x0)
    instructions[18]=32'h80000437; // lui x8,0x80000
    instructions[19]=32'h06440413; // addi x8,x8,100
    instructions[20]=32'h30541073; // csrrw x0,mtvec,x8
    instructions[21]=32'h00000073; // ecall
    instructions[22]=32'h00802e23; // sw x8,28(x0), after mret
    instructions[23]=32'h0240006f; // jal x0,36
    instructions[25]=32'h342024f3; // csrrs x9,mcause,x0
    instructions[26]=32'h00902a23; // sw x9,20(x0)
    instructions[27]=32'h34102573; // csrrs x10,mepc,x0
    instructions[28]=32'h00a02c23; // sw x10,24(x0)
    instructions[29]=32'h00450513; // addi x10,x10,4
    instructions[30]=32'h34151073; // csrrw x0,mepc,x10
    instructions[31]=32'h30200073; // mret
    instructions[32]=32'h03c40413; // addi x8,x8,60
    instructions[33]=32'h30541073; // csrrw x0,mtvec,x8
    instructions[34]=32'h08000593; // addi x11,x0,128
    instructions[35]=32'h30459073; // csrrw x0,mie,x11
    instructions[36]=32'h30046073; // csrrsi x0,mstatus,8
    instructions[37]=32'h0000006f; // jal x0,0
    instructions[40]=32'h342024f3; // csrrs x9,mcause,x0
    instructions[41]=32'h02902023; // sw x9,32(x0)
    instructions[42]=32'h0000006f; // jal x0,0
    expected[0]=42;
    expected[1]=43;
    expected[2]=9;
    expected[3]=43;
    expected[4]=-4;
    expected[5]=11;
    expected[6]=32'h80000054;
    expected[7]=32'h80000064;
    expected[8]=32'h80000007;
    repeat (5) @(negedge clock);
    reset=0;
  end
  wire [31:0] pc, addr, wdata;
  wire ireq, dreq, wr;
  wire [2:0] typ;
  reg [31:0] saved=0;
  reg [31:0] ir=0;
  reg iv=0, dv=0;
  `ifdef SINGLE
  assign pc=addr;
  assign ireq=dreq;
  wire [31:0] response=addr[31]?instructions[pc[7:2]]:saved;
  `else
  wire [31:0] response=instructions[pc[7:2]];
  `endif
  always @(posedge clock) begin
    ir<=response;
    iv<=!reset && ireq;
    dv<=!reset && dreq;
  end
  localparam syncMem=`STAGE==3;
  `CORE cpu(
    .clock(clock), .reset(reset), .io_hartid(32'd9), .io_reset_vector(32'h80000000),
    .io_interrupt_msip(1'b0),.io_interrupt_mtip(1'b1),.io_interrupt_meip(1'b0),
    .io_dcpath_halt(1'b0),.io_ddpath_resetpc(1'b0),.io_ddpath_addr(5'd0),
    .io_ddpath_validreq(1'b0),.io_ddpath_wdata(32'd0),
    `ifdef SINGLE
    .io_mem_req_ready(1'b1), .io_mem_req_valid(dreq), .io_mem_req_bits_addr(addr),
    .io_mem_req_bits_data(wdata), .io_mem_req_bits_fcn(wr), .io_mem_req_bits_typ(typ),
    .io_mem_resp_valid(syncMem ? iv : (!reset && dreq)), .io_mem_resp_bits_data(syncMem ? ir : response)
    `else
    .io_imem_req_ready(1'b1), .io_imem_req_valid(ireq), .io_imem_req_bits_addr(pc),
    .io_imem_resp_valid(syncMem ? iv : (!reset && ireq)),
    .io_imem_resp_bits_data(syncMem ? ir : response),
    .io_dmem_req_ready(1'b1), .io_dmem_req_valid(dreq), .io_dmem_req_bits_addr(addr),
    .io_dmem_req_bits_data(wdata), .io_dmem_req_bits_fcn(wr), .io_dmem_req_bits_typ(typ),
    .io_dmem_resp_valid(syncMem ? dv : dreq), .io_dmem_resp_bits_data(saved)
    `endif
  );
  always @(posedge clock) if (!reset) begin
    cycles <= cycles+1;
    if (syncMem && ireq && pc==32'h80000000) begin
      if (seen_reset_vector) $fatal(1, "Replayed fetch on synchronous port");
      seen_reset_vector<=1;
    end
    if (cycles==300) $fatal(1, "Timeout after %0d stores", writes);
    if (dreq && wr) begin
      if (typ!==3 || addr!==(4*writes)) $fatal(1, "Bad store at %h, type %h", addr, typ);
      if (wdata!==expected[writes]) $fatal(1, "Bad store at %h, data %h", addr, wdata);
      if (writes==0) saved<=wdata;
      if (writes==8) begin
        $display("PASS");
        $finish;
      end
      writes<=writes+1;
    end
  end
endmodule
