// Adapt the Chipyard Ibex instruction and data ports to a blocking word
// master. Ibex issues aligned requests and handles split accesses in its LSU.
// The caller supplies the boot page. The first fetch is at page + 0x80.
module WordIbex(
  input wire clock,
  input wire reset,
  input wire [9:0] io_hartid,
  input wire [31:0] io_reset_vector,
  input wire io_msip,
  input wire io_mtip,
  input wire io_meip,
  input wire io_seip,
  output wire io_valid,
  output wire [31:0] io_address,
  output wire [31:0] io_wdata,
  output wire [3:0] io_wmask,
  input wire io_ready,
  input wire [31:0] io_rdata,
  input wire io_error
);
  wire i_req, d_req, d_we;
  wire [31:0] i_addr, d_addr, d_data;
  wire [3:0] d_be;

  // Retain the selected port across stalls. On completion grant the
  // request and deliver its response to that same port one cycle later.
  reg prefer_data, stalled, saved_data_port;
  wire data = stalled ? saved_data_port : d_req && (!i_req || prefer_data);
  assign io_valid = !reset && (data ? d_req : i_req);
  assign io_address = data ? d_addr : i_addr;
  assign io_wdata = data && d_we ? d_data : 32'b0;
  assign io_wmask = data && d_we ? d_be : 4'b0;
  wire fire = io_valid && io_ready;
  reg i_valid, d_valid, response_error;
  reg [31:0] response;
  always @(posedge clock) begin
    if (reset) begin
      stalled <= 0;
      prefer_data <= 1;
      i_valid <= 0;
      d_valid <= 0;
      response_error <= 0;
    end else begin
      stalled <= io_valid && !io_ready;
      saved_data_port <= data;
      i_valid <= fire && !data;
      d_valid <= fire && data;
      response_error <= fire && io_error;
      if (fire) begin
        prefer_data <= !data;
        response <= io_rdata;
      end
    end
  end

  // Machine mode only. The common ABI's supervisor interrupt is unused.
  ChipyardIbex cpu (
    .clk_i(clock), .rst_ni(!reset), .test_en_i(1'b0), .scan_rst_ni(1'b1),
    .ram_cfg_i_ram_cfg_en(1'b0), .ram_cfg_i_ram_cfg(4'b0),
    .ram_cfg_i_rf_cfg_en(1'b0), .ram_cfg_i_rf_cfg(4'b0),
    .hart_id_i({22'b0, io_hartid}), .boot_addr_i(io_reset_vector), .fetch_enable_i(1'b1),
    .instr_req_o(i_req), .instr_gnt_i(fire && !data), .instr_addr_o(i_addr),
    .instr_rvalid_i(i_valid), .instr_rdata_i(response), .instr_err_i(i_valid && response_error),
    .data_req_o(d_req), .data_gnt_i(fire && data), .data_addr_o(d_addr),
    .data_we_o(d_we), .data_be_o(d_be), .data_wdata_o(d_data),
    .data_rvalid_i(d_valid), .data_rdata_i(response), .data_err_i(d_valid && response_error),
    .irq_software_i(io_msip), .irq_timer_i(io_mtip), .irq_external_i(io_meip),
    .irq_fast_i(15'b0), .irq_nm_i(1'b0), .debug_req_i(1'b0),
    .crash_dump_o_current_pc(), .crash_dump_o_next_pc(),
    .crash_dump_o_last_data_addr(), .crash_dump_o_exception_addr(),
    .alert_minor_o(), .alert_major_o(), .core_sleep_o()
  );
endmodule
