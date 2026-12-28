// Execute the SystemBuild ROM on the standalone Ibex. A two-store payload
// after the jump exposes both boot arguments without probing private state.
module test;
  bit clk = 1;
  bit rst_n, ivalid, dvalid, started, saw_hart;
  logic [31:0] rom [0:63];
  logic [31:0] idata, iaddr, daddr, wdata;
  logic [3:0] be;
  logic ireq, dreq, we;
  always #1 clk = ~clk;

  ChipyardIbex cpu (
    .clk_i(clk), .rst_ni(rst_n), .scan_rst_ni(1'b1), .test_en_i(1'b0),
    .ram_cfg_i_ram_cfg_en(1'b0), .ram_cfg_i_ram_cfg('0),
    .ram_cfg_i_rf_cfg_en(1'b0), .ram_cfg_i_rf_cfg('0),
    .hart_id_i(32'd37), .boot_addr_i(32'h10000), .fetch_enable_i(1'b1),
    .instr_req_o(ireq), .instr_gnt_i(ireq), .instr_rvalid_i(ivalid),
    .instr_addr_o(iaddr), .instr_rdata_i(idata), .instr_err_i(1'b0),
    .data_req_o(dreq), .data_gnt_i(dreq), .data_rvalid_i(dvalid),
    .data_we_o(we), .data_be_o(be), .data_addr_o(daddr), .data_wdata_o(wdata),
    .data_rdata_i('0), .data_err_i(1'b0), .debug_req_i(1'b0),
    .irq_software_i(1'b0), .irq_timer_i(1'b0), .irq_external_i(1'b0),
    .irq_fast_i('0), .irq_nm_i(1'b0)
  );

  initial begin
    $readmemh("rom.hex", rom);
    // Give the clock-gated core an explicit falling edge on its async reset.
    rst_n = 1;
    @(negedge clk);
    rst_n = 0;
    repeat (5) @(negedge clk);
    rst_n = 1;
    repeat (300) @(negedge clk);
    $fatal(1, "Ibex did not reach the payload");
  end

  always @(posedge clk) begin
    ivalid <= ireq;
    dvalid <= dreq;
    if (rst_n && ireq) begin
      if (!started && iaddr !== 32'h10080) $fatal(1, "first fetch %h", iaddr);
      started <= 1;
      if (iaddr[31:8] == 24'h000100)
        idata <= rom[iaddr[7:2]];
      else case (iaddr)
        32'h80000000: idata <= 32'h00a02023; // sw a0,0(zero)
        32'h80000004: idata <= 32'h00b02223; // sw a1,4(zero)
        default:      idata <= 32'h0000006f; // j .
      endcase
    end
    if (rst_n && dreq) begin
      if (!we || be !== 4'hf) $fatal(1, "unexpected data access");
      if (!saw_hart) begin
        if (daddr !== 0 || wdata !== 37) $fatal(1, "bad hart ID %h", wdata);
        saw_hart <= 1;
      end else begin
        if (daddr !== 4 || wdata !== 32'h10100) $fatal(1, "bad DTB pointer %h", wdata);
        $display("PASS Ibex reset, DRAM jump, hart ID and DTB pointer");
        $finish;
      end
    end
  end
endmodule
