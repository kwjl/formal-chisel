// One instruction driver and independent byte-addressed data port per hart.
// sim.py supplies the parameter values, hart port list and program images.
module bench;
  localparam H = `CORES;
  localparam W = `ISSUE;
  reg clock = 0, reset = 1;
  integer phase, cycle;
  wire [31:0] insn [0:H-1], commit_insn [0:H-1];
  wire [63:0] pc [0:H-1], mem_addr [0:H-1], mem_wdata [0:H-1], mem_rdata [0:H-1];
  wire [63:0] commit_pc [0:H-1], commit_data [0:H-1];
  wire [4:0] commit_rd [0:H-1];
  wire [1:0] mem_size [0:H-1];
  wire [H-1:0] insn_ready, insn_valid, mem_ready, mem_valid, mem_write, commit_valid, trap;
  wire [W-1:0] issue_valid [0:H-1];
  wire [64*W-1:0] issue_pc [0:H-1];

  Cluster dut(.clock(clock), .reset(reset),
    `include "ports.svh"
  );

  always #5 clock = !clock;
  initial begin
    for (phase = 0; phase < `PHASES; phase = phase + 1) begin
      reset = 1;
      cycle = 0;
      repeat (2) @(negedge clock);
      reset = 0;
      while (trap !== {H{1'b1}}) begin
        @(negedge clock);
        cycle = cycle + 1;
        if (cycle > 8000) $fatal(1, "timeout in phase %0d, trap=%b", phase, trap);
      end
      repeat (6) @(negedge clock);
    end
    $finish;
  end

  for (genvar h = 0; h < H; h = h + 1) begin : hart
    reg [31:0] rom [0:1024*`PHASES-1];
    reg [511:0] ram;
    reg blocked, trapped, held;
    reg [130:0] request;
    wire [8:0] offset = {mem_addr[h][5:0], 3'b000};
    initial $readmemh($sformatf("hart%0d.hex", h), rom);
    assign insn[h] = (pc[h] < 4096) ? rom[1024*phase + pc[h][11:2]] : 0;
    assign insn_valid[h] = held || (cycle + h) % 11 != 7;
    // Hold back the very first LD so younger operations can bypass a dependency.
    assign mem_ready[h] = cycle >= 20 + h && (cycle + h) % 7 >= 3;
    assign mem_rdata[h] = ram >> offset;

    always @(posedge clock) begin
      if (reset) begin
        ram <= 64'h8000_0001_0000_00fe + h;
        trapped <= 0;
        blocked <= 0;
        held <= 0;
      end else begin
        if ((^{trap[h], insn_ready[h], mem_valid[h], commit_valid[h], issue_valid[h], pc[h]}) === 1'bx)
          $fatal(1, "unknown control or PC on hart %0d, cycle %0d", h, cycle);
        if (trapped && !trap[h]) $fatal(1, "hart %0d cleared trap before reset", h);
        if (trap[h] && (commit_valid[h] || mem_valid[h])) $fatal(1, "hart %0d acted on trap", h);
        if ((mem_valid[h] && mem_ready[h]) !== (commit_valid[h] &&
            (commit_insn[h][6:0] == 7'h03 || commit_insn[h][6:0] == 7'h23)))
          $fatal(1, "hart %0d memory handshake and retirement disagree", h);
        if (blocked && (!mem_valid[h] ||
            {mem_write[h], mem_addr[h], mem_size[h], mem_wdata[h]} !== request))
          $fatal(1, "hart %0d changed blocked request", h);

        trapped <= trap[h];
        held <= insn_valid[h] && !insn_ready[h];
        blocked <= mem_valid[h] && !mem_ready[h];
        request <= {mem_write[h], mem_addr[h], mem_size[h], mem_wdata[h]};
        if (mem_valid[h] && mem_ready[h]) begin
          $display("M %0d %0d %h %h %h %h", h, phase, mem_write[h], mem_addr[h],
                   mem_size[h], mem_write[h] ? mem_wdata[h] : 64'b0);
          if (mem_write[h]) case (mem_size[h])
            0: ram[offset +:  8] <= mem_wdata[h][7:0];
            1: ram[offset +: 16] <= mem_wdata[h][15:0];
            2: ram[offset +: 32] <= mem_wdata[h][31:0];
            3: ram[offset +: 64] <= mem_wdata[h];
          endcase
        end
        if (commit_valid[h])
          $display("C %0d %0d %h %h %h %h", h, phase, commit_pc[h], commit_insn[h],
                   commit_rd[h], commit_rd[h] == 0 ? 64'b0 : commit_data[h]);
        if (phase == 0) begin
          if (insn_valid[h] && insn_ready[h] && pc[h] < 40)
            $display("D %0d %0d %h", h, cycle, pc[h]);
          for (integer lane = 0; lane < W; lane = lane + 1)
            if (issue_valid[h][lane])
              $display("I %0d %0d %h", h, cycle, issue_pc[h][64*lane +: 64]);
        end
      end
    end
  end
endmodule
