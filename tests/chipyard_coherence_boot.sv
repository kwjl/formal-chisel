// Two native harts exchange a word through
// their L1 data caches. Only the writeback can update backing memory.
module test;
  reg clock = 0, reset = 1;
  always #5 clock = ~clock;
  integer cycle = 0;
  wire valid, fault;
  wire [31:0] address;
  wire [127:0] wdata;
  wire [15:0] wmask;
  wire ready = cycle[1:0] != 0;
  wire error = 0;
  reg [127:0] mem [0:3];

  // csrr a0,mhartid | auipc t0,2 | addi t0,t0,-4 | bnez a0,reader
  // li a1,73        | sw a1,0(t0) | fence rw,rw   | j .
  // reader: lw a2,0(t0) | beqz a2,reader | lui a3,0x100 | sw a2,0(a3)
  // Reset trampoline at the integrated system's reset vector.
  // li t0,1 | slli t0,t0,31 | jr t0
  wire [127:0] rdata = address == 32'h10000 ? 128'h00000013_00028067_01f29293_00100293 :
                       address == 32'h80000000 ? 128'h00051a63_ffc28293_00002297_f1402573 :
                       address == 32'h80000010 ? 128'h0000006f_0330000f_00b2a023_04900593 :
                       address == 32'h80000020 ? 128'h00c6a023_001006b7_fe060ee3_0002a603 :
                       address == 32'h80000030 ? {4{32'h0000006f}} :
                       (address & ~32'd63) == 32'h80002000 ? mem[address[5:4]] : 128'd0;
  wire [1:0] msip = 0, mtip = 0, meip = 0, seip = 0;
  `include "tiles.svh"

  reg saw_probe = 0;
  integer lane;
  initial for (lane=0; lane<4; lane=lane+1) mem[lane] = 0;
  always @(posedge clock) begin
    cycle <= cycle + 1;
    if (cycle == 24) reset <= 0;
    if (cycle == 3000) $fatal(1, "transfer timeout");
    if (!reset) begin
      if (fault) $fatal(1, "coherence fault");
      if (auto_buffer_out_c_valid[0] && auto_buffer_out_c_ready[0] &&
          auto_buffer_out_c_bits_opcode[0] == 5 &&
          auto_buffer_out_c_bits_address[0] == 32'h80002000)
        saw_probe <= 1;
      if (valid && ready && |wmask) begin
        if (address == 32'h100000) begin
          if (wdata[31:0] !== 73 || wmask !== 16'hf || !saw_probe)
            $fatal(1, "incorrect message from hart 1");
          $display("PASS handoff via dirty probe at cycle %0d", cycle);
          $finish;
        end
        if ((address & ~32'd63) !== 32'h80002000) $fatal(1, "unexpected write at %h", address);
        for (lane=0; lane<16; lane=lane+1)
          if (wmask[lane]) mem[address[5:4]][8*lane+:8] <= wdata[8*lane+:8];
      end
    end
  end
endmodule
