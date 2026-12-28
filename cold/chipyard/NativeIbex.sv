// Ibex can receive its next grant as it consumes the previous response.
// A stalled transfer keeps ownership of the request port until accepted.
module NativeIbex(
  input wire clock, reset, msip, mtip, meip, seip,
  output wire valid,
  output wire [31:0] address,
  output wire [127:0] wdata,
  output wire [15:0] wmask,
  input wire ready,
  input wire [127:0] rdata,
  input wire error
);
  wire i_req, d_req, d_we;
  wire [31:0] i_addr, d_addr, d_data;
  wire [3:0] d_be;
  reg prefer_data, held, held_data;
  wire data = held ? held_data : d_req && (!i_req || prefer_data);
  assign valid = !reset && (data ? d_req : i_req);
  assign address = data ? d_addr : i_addr;
  assign wdata = {4{d_data}};
  assign wmask = data && d_we ? {12'b0, d_be} << {d_addr[3:2], 2'b0} : 16'b0;
  wire fire = valid && ready;
  reg i_valid, d_valid, response_error;
  reg [31:0] response;
  always @(posedge clock) begin
    if (reset) begin
      held <= 0;
      prefer_data <= 1;
      i_valid <= 0;
      d_valid <= 0;
      response_error <= 0;
    end else begin
      held <= valid && !ready;
      held_data <= data;
      i_valid <= fire && !data;
      d_valid <= fire && data;
      response_error <= fire && error;
      if (fire) begin
        prefer_data <= !data;
        response <= rdata[32*address[3:2]+:32];
      end
    end
  end

  // Machine-mode only. No supervisor IRQ or debug request.
  ChipyardIbex cpu (
    .clk_i(clock), .rst_ni(!reset), .test_en_i(1'b0), .scan_rst_ni(1'b1),
    .ram_cfg_i_ram_cfg_en(1'b0), .ram_cfg_i_ram_cfg(4'b0),
    .ram_cfg_i_rf_cfg_en(1'b0), .ram_cfg_i_rf_cfg(4'b0),
    .hart_id_i(32'd0), .boot_addr_i(32'h10000), .fetch_enable_i(1'b1),
    .instr_req_o(i_req), .instr_gnt_i(fire && !data), .instr_addr_o(i_addr),
    .instr_rvalid_i(i_valid), .instr_rdata_i(response), .instr_err_i(i_valid && response_error),
    .data_req_o(d_req), .data_gnt_i(fire && data), .data_addr_o(d_addr),
    .data_we_o(d_we), .data_be_o(d_be), .data_wdata_o(d_data),
    .data_rvalid_i(d_valid), .data_rdata_i(response), .data_err_i(d_valid && response_error),
    .irq_software_i(msip), .irq_timer_i(mtip), .irq_external_i(meip),
    .irq_fast_i(15'b0), .irq_nm_i(1'b0), .debug_req_i(1'b0),
    .crash_dump_o_current_pc(), .crash_dump_o_next_pc(),
    .crash_dump_o_last_data_addr(), .crash_dump_o_exception_addr(),
    .alert_minor_o(), .alert_major_o(), .core_sleep_o()
  );
endmodule
