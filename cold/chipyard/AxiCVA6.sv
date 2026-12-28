// Connect Chipyard's RV64 CVA6 to the reusable AXI4 tile interface.
// Keep IDs and all five channel handshakes independent through this boundary.
module AxiCVA6(
  input wire clock,
  input wire reset,
  input wire [9:0] io_hartid,
  input wire [31:0] io_reset_vector,
  input wire io_msip,
  input wire io_mtip,
  input wire io_meip,
  input wire io_seip,
  output wire io_axi_arvalid,
  input wire io_axi_arready,
  output wire [3:0] io_axi_arid,
  output wire [63:0] io_axi_araddr,
  output wire [7:0] io_axi_arlen,
  output wire [2:0] io_axi_arsize,
  output wire [1:0] io_axi_arburst,
  output wire io_axi_arlock,
  output wire io_axi_awvalid,
  input wire io_axi_awready,
  output wire [3:0] io_axi_awid,
  output wire [63:0] io_axi_awaddr,
  output wire [7:0] io_axi_awlen,
  output wire [2:0] io_axi_awsize,
  output wire [1:0] io_axi_awburst,
  output wire io_axi_awlock,
  output wire io_axi_wvalid,
  input wire io_axi_wready,
  output wire [63:0] io_axi_wdata,
  output wire [7:0] io_axi_wstrb,
  output wire io_axi_wlast,
  input wire io_axi_rvalid,
  output wire io_axi_rready,
  input wire [3:0] io_axi_rid,
  input wire [63:0] io_axi_rdata,
  input wire [1:0] io_axi_rresp,
  input wire io_axi_rlast,
  input wire io_axi_bvalid,
  output wire io_axi_bready,
  input wire [3:0] io_axi_bid,
  input wire [1:0] io_axi_bresp
);
  // The pinned axi_riscv_atomics_wrap consumes AMOs and LR/SC locally.
  // Route any unexpected ATOP to the bridge's unsupported-lock error path
  // so it cannot silently become an ordinary write.
  wire awlock;
  wire [5:0] awatop;
  assign io_axi_awlock = awlock | (|awatop);

  ChipyardCVA6 cpu (
    .clk_i(clock), .rst_ni(!reset),
    .hart_id_i({54'b0, io_hartid}), .boot_addr_i({32'b0, io_reset_vector}),
    .irq_i({io_seip, io_meip}), .ipi_i(io_msip), .time_irq_i(io_mtip),
    .debug_req_i(1'b0), .trace_o(),
    .axi_req_o_ar_valid(io_axi_arvalid), .axi_resp_i_ar_ready(io_axi_arready),
    .axi_req_o_ar_bits_id(io_axi_arid), .axi_req_o_ar_bits_addr(io_axi_araddr),
    .axi_req_o_ar_bits_len(io_axi_arlen), .axi_req_o_ar_bits_size(io_axi_arsize),
    .axi_req_o_ar_bits_burst(io_axi_arburst), .axi_req_o_ar_bits_lock(io_axi_arlock),
    .axi_req_o_ar_bits_cache(), .axi_req_o_ar_bits_prot(), .axi_req_o_ar_bits_qos(),
    .axi_req_o_ar_bits_region(), .axi_req_o_ar_bits_user(),
    .axi_req_o_aw_valid(io_axi_awvalid), .axi_resp_i_aw_ready(io_axi_awready),
    .axi_req_o_aw_bits_id(io_axi_awid), .axi_req_o_aw_bits_addr(io_axi_awaddr),
    .axi_req_o_aw_bits_len(io_axi_awlen), .axi_req_o_aw_bits_size(io_axi_awsize),
    .axi_req_o_aw_bits_burst(io_axi_awburst), .axi_req_o_aw_bits_lock(awlock),
    .axi_req_o_aw_bits_atop(awatop), .axi_req_o_aw_bits_cache(), .axi_req_o_aw_bits_prot(),
    .axi_req_o_aw_bits_qos(), .axi_req_o_aw_bits_region(), .axi_req_o_aw_bits_user(),
    .axi_req_o_w_valid(io_axi_wvalid), .axi_resp_i_w_ready(io_axi_wready),
    .axi_req_o_w_bits_data(io_axi_wdata), .axi_req_o_w_bits_strb(io_axi_wstrb),
    .axi_req_o_w_bits_last(io_axi_wlast), .axi_req_o_w_bits_user(),
    .axi_resp_i_r_valid(io_axi_rvalid), .axi_req_o_r_ready(io_axi_rready),
    .axi_resp_i_r_bits_id(io_axi_rid), .axi_resp_i_r_bits_data(io_axi_rdata),
    .axi_resp_i_r_bits_resp(io_axi_rresp), .axi_resp_i_r_bits_last(io_axi_rlast),
    .axi_resp_i_r_bits_user(1'b0),
    .axi_resp_i_b_valid(io_axi_bvalid), .axi_req_o_b_ready(io_axi_bready),
    .axi_resp_i_b_bits_id(io_axi_bid), .axi_resp_i_b_bits_resp(io_axi_bresp),
    .axi_resp_i_b_bits_user(1'b0)
  );
endmodule
