// Use only the external AXI port to provide a payload. A hart must boot,
// read the FDT header through a1, and write its own software interrupt.
module test;
  bit clock = 1, reset = 0;
  always #5 clock = ~clock;
  wire fault, ar, rready, aw, w;
  wire [31:0] addr;
  wire [7:0] len;
  wire [2:0] size;
  bit reading, second;
  logic [31:0] base;
  bit [3:0] rid;
  integer cycle = 0, reads = 0;
  wire ready = !reading && (cycle%3 != 0);
  wire valid = reading && (cycle%4 != 0);
  reg [63:0] payload;
  always @* begin
    case ({base[7:4], second})
      0: payload = 64'h00251393_02000337; // CLINT base, hart offset
      1: payload = 64'h0005ae03_00730333; // add offset, lw t3,0(a1)
      2: payload = 64'hdd0e8e93_edfe1eb7; // li t4,0xedfe0dd0
      3: payload = 64'h00100f13_01de1663; // bne t3,t4,spin; li t5,1
      4: payload = 64'h0000006f_01e32023; // sw t5,0(t1); spin
      default: payload = 64'h00000013_00000013;
    endcase
  end
  NativeSystem dut (
    .clock(clock), .reset(reset), .external_irq(1'b0), .fault(fault),
    .mem_axi4_0_ar_ready(ready), .mem_axi4_0_ar_valid(ar),
    .mem_axi4_0_ar_bits_addr(addr), .mem_axi4_0_ar_bits_len(len), .mem_axi4_0_ar_bits_size(size),
    .mem_axi4_0_r_ready(rready), .mem_axi4_0_r_valid(valid),
    .mem_axi4_0_r_bits_id(rid), .mem_axi4_0_r_bits_resp(2'b0),
    .mem_axi4_0_r_bits_data(payload), .mem_axi4_0_r_bits_last(second),
    .mem_axi4_0_aw_ready(1'b0), .mem_axi4_0_w_ready(1'b0), .mem_axi4_0_aw_valid(aw), .mem_axi4_0_w_valid(w),
    .mem_axi4_0_b_valid(1'b0), .mem_axi4_0_b_bits_id(4'b0), .mem_axi4_0_b_bits_resp(2'b0)
  );
  initial begin
    @(negedge clock); reset = 1;
    repeat (24) @(negedge clock);
    reset = 0;
    repeat (12000) @(negedge clock);
    $fatal(1, "boot timeout, reads %d msip %h", reads, dut.msip);
  end
  always @(posedge clock) begin
    cycle <= cycle + 1;
    if (!reset && cycle > 24) begin
      if (aw || w || fault) $fatal(1, "unexpected write or protocol error");
      if (ar && ready) begin
        if (addr[3:0] != 0 || addr[31:24] != 8'h80 || len != 1 || size != 3)
          $fatal(1, "bad AXI read at %h",addr);
        reads <= reads + 1;
        base <= addr;
        rid <= dut.mem_axi4_0_ar_bits_id;
        reading <= 1;
        second <= 0;
      end
      if (valid && rready) begin
        reading <= !second;
        second <= !second;
      end
      if (&dut.msip && reads >= 3) begin
        $display("PASS native system boot through AXI, DTB + CLINT (%d harts)", $bits(dut.msip));
        $finish;
      end
    end
  end
endmodule
