// One Big Rocket hart boots over AXI and tests a generated 32-bit register.
// All comparisons also run on the CPU. A mismatch branches to the loop at
// 0x80000050 without writing CLINT. Observe the bus to diagnose bad strobes.
module test;
  timeunit 1ns;
  timeprecision 1ps;
  bit clock = 1, reset = 0;
  always #5 clock = ~clock; // 100 MHz

  wire fault, ar, rready, aw, w;
  wire [31:0] addr;
  wire [7:0] len;
  wire [2:0] size;
  bit reading, second;
  logic [31:0] base;
  logic [3:0] rid;
  integer cycle = 0, step = 0;
  wire ready = !reading && (cycle % 3 != 0);
  wire valid = reading && (cycle % 4 != 0);
  logic [63:0] payload;

  // Little-endian RV64I, two 32-bit instructions per AXI beat. Select by
  // full byte address so speculative line fills cannot alias the program.
  always_comb begin
    case ({base[31:4], second, 3'b000})
      32'h80000000: payload = 64'h0002a303_100002b7; // t0 = 0x10000000, lw t1,0(t0)
      32'h80000008: payload = 64'h04731263_02500393; // t2 = 37, bne t1,t2,spin
      32'h80000010: payload = 64'h67838393_123453b7; // t2 = 0x12345678
      32'h80000018: payload = 64'h0ff0000f_0072a023; // sw t2,0(t0), fence
      32'h80000020: payload = 64'h02731663_0002a303; // lw t1,0(t0), bne t1,t2,spin
      32'h80000028: payload = 64'h01c280a3_0ab00e13; // t3 = 0xab, sb t3,1(t0)
      32'h80000030: payload = 64'h0002a303_0ff0000f; // fence, lw t1,0(t0)
      32'h80000038: payload = 64'hb7838393_1234b3b7; // t2 = 0x1234ab78
      32'h80000040: payload = 64'h020002b7_00731863; // bne t1,t2,spin, t0 = CLINT
      32'h80000048: payload = 64'h0062a023_00100313; // t1 = 1, sw t1,0(t0)
      32'h80000050: payload = 64'h00000013_0000006f; // spin, nop
      default:      payload = 64'h00000013_00000013;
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
    if ($bits(dut.msip) != 1) $fatal(1, "expected exactly one hart");
    @(negedge clock);
    reset = 1;
    repeat (24) @(negedge clock);
    reset = 0;
    repeat (12000) @(negedge clock);
    $fatal(1, "MMIO boot timeout at transaction %0d", step);
  end

  always @(posedge clock) begin
    cycle <= cycle + 1;
    if (!reset && cycle > 24) begin
      if (aw || w || fault) $fatal(1, "unexpected AXI write or coherence fault");
      if (ar && ready) begin
        if (addr[3:0] != 0 || addr[31:28] != 8 || len != 1 || size != 3)
          $fatal(1, "bad AXI read at %h", addr);
        base <= addr;
        rid <= dut.mem_axi4_0_ar_bits_id;
        reading <= 1;
        second <= 0;
      end
      if (valid && rready) begin
        reading <= !second;
        second <= !second;
      end

      if (dut.valid && dut.ready) begin
        if (dut.error) $fatal(1, "bus error at %h", dut.address);
        if (dut.address[31:4] == 28'h1000000) begin
          case (step)
            0, 2, 4: begin
              if (dut.wmask !== 16'h0 || dut.address[3:0] !== 0)
                $fatal(1, "expected register read at transaction %0d", step);
              if (dut.rdata[31:0] !== (step == 0 ? 32'd37 :
                  step == 2 ? 32'h12345678 : 32'h1234ab78))
                $fatal(1, "bad readback %h at transaction %0d", dut.rdata[31:0], step);
            end
            1: if (dut.address[3:0] !== 4'd0 ||
                   dut.wmask !== 16'h000f || dut.wdata[31:0] !== 32'h12345678)
                 $fatal(1, "bad full-word write");
            3: if (dut.address[3:0] !== 4'd1 ||
                   dut.wmask !== 16'h0002 || dut.wdata[15:8] !== 8'hab)
                 $fatal(1, "bad byte write, strobe %h", dut.wmask);
            default: $fatal(1, "extra register access");
          endcase
          step <= step + 1;
        end else if (dut.address == 32'h02000000) begin
          if (step != 5 || dut.wmask !== 16'h000f || dut.wdata[31:0] !== 32'd1)
            $fatal(1, "unexpected CLINT access at transaction %0d", step);
          step <= step + 1;
        end
      end
      if (dut.msip[0]) begin
        if (step != 6) $fatal(1, "MSIP signaled before MMIO checks completed");
        $display("PASS product MMIO boot through AXI, reset, word and byte writes, MSIP");
        $finish;
      end
    end
  end
endmodule
