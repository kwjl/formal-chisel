// CVA6's axi_riscv_atomics_wrap resolves LR/SC and AMOs before this bridge.
// A single active burst preserves ordering across reads, writes and MMIO.
module NativeCVA6(
  input wire clock, reset, msip, mtip, meip, seip,
  output wire valid,
  output wire [31:0] address,
  output wire [127:0] wdata,
  output wire [15:0] wmask,
  input wire ready,
  input wire [127:0] rdata,
  input wire error
);
  wire arvalid, arready, awvalid, awready, wvalid, wready, wlast;
  wire rvalid, rready, rlast, bvalid, bready, arlock, awlock;
  wire [3:0] arid, awid, rid, bid;
  wire [63:0] araddr, awaddr, axi_wdata, axi_rdata;
  wire [7:0] arlen, awlen, wstrb;
  wire [2:0] arsize, awsize;
  wire [1:0] arburst, awburst, rresp, bresp;
  wire [5:0] awatop;

  ChipyardCVA6 cpu (
    .clk_i(clock), .rst_ni(!reset), .hart_id_i(64'd0), .boot_addr_i(64'h10000),
    .irq_i({seip, meip}), .ipi_i(msip), .time_irq_i(mtip), .debug_req_i(1'b0), .trace_o(),
    .axi_req_o_ar_valid(arvalid), .axi_resp_i_ar_ready(arready),
    .axi_req_o_ar_bits_id(arid), .axi_req_o_ar_bits_addr(araddr),
    .axi_req_o_ar_bits_len(arlen), .axi_req_o_ar_bits_size(arsize),
    .axi_req_o_ar_bits_burst(arburst), .axi_req_o_ar_bits_lock(arlock),
    .axi_req_o_ar_bits_cache(), .axi_req_o_ar_bits_prot(), .axi_req_o_ar_bits_qos(),
    .axi_req_o_ar_bits_region(), .axi_req_o_ar_bits_user(),
    .axi_req_o_aw_valid(awvalid), .axi_resp_i_aw_ready(awready),
    .axi_req_o_aw_bits_id(awid), .axi_req_o_aw_bits_addr(awaddr),
    .axi_req_o_aw_bits_len(awlen), .axi_req_o_aw_bits_size(awsize),
    .axi_req_o_aw_bits_burst(awburst), .axi_req_o_aw_bits_lock(awlock),
    .axi_req_o_aw_bits_atop(awatop), .axi_req_o_aw_bits_cache(), .axi_req_o_aw_bits_prot(),
    .axi_req_o_aw_bits_qos(), .axi_req_o_aw_bits_region(), .axi_req_o_aw_bits_user(),
    .axi_req_o_w_valid(wvalid), .axi_resp_i_w_ready(wready),
    .axi_req_o_w_bits_data(axi_wdata), .axi_req_o_w_bits_strb(wstrb),
    .axi_req_o_w_bits_last(wlast), .axi_req_o_w_bits_user(),
    .axi_resp_i_r_valid(rvalid), .axi_req_o_r_ready(rready),
    .axi_resp_i_r_bits_id(rid), .axi_resp_i_r_bits_data(axi_rdata),
    .axi_resp_i_r_bits_resp(rresp), .axi_resp_i_r_bits_last(rlast),
    .axi_resp_i_r_bits_user(1'b0), .axi_resp_i_b_valid(bvalid), .axi_req_o_b_ready(bready),
    .axi_resp_i_b_bits_id(bid), .axi_resp_i_b_bits_resp(bresp), .axi_resp_i_b_bits_user(1'b0)
  );
  NativeAXI64 bridge (.*);
endmodule

module NativeAXI64(
  input wire clock, reset,
  output wire valid, output wire [31:0] address,
  output wire [127:0] wdata, output wire [15:0] wmask,
  input wire ready, input wire [127:0] rdata, input wire error,
  input wire arvalid, awvalid, wvalid, wlast, arlock, awlock, rready, bready,
  input wire [3:0] arid, awid,
  input wire [63:0] araddr, awaddr, axi_wdata,
  input wire [7:0] arlen, awlen, wstrb,
  input wire [2:0] arsize, awsize,
  input wire [1:0] arburst, awburst,
  input wire [5:0] awatop,
  output wire arready, awready, wready,
  output wire rvalid, rlast, bvalid,
  output wire [3:0] rid, bid,
  output reg [63:0] axi_rdata,
  output reg [1:0] rresp, bresp
);
  localparam IDLE=3'd0, READ=3'd1, READ_RESP=3'd2, WRITE=3'd3, WRITE_RESP=3'd4;
  localparam FIXED=2'd0, INCR=2'd1, WRAP=2'd2;
  localparam OKAY=2'b00, SLVERR=2'b10, DECERR=2'b11;
  reg [2:0] state;
  reg prefer_write, bad, atomic_read;
  reg [3:0] id;
  reg [7:0] remaining;
  reg [31:0] addr;
  reg [2:0] size;
  reg [1:0] burst;
  reg [31:0] wrap_mask;

  assign arready = !reset && state == IDLE && (!awvalid || !prefer_write);
  assign awready = !reset && state == IDLE && (!arvalid || prefer_write);
  wire accept_aw = awready && awvalid;
  wire [63:0] start = accept_aw ? awaddr : araddr;
  wire [7:0] len = accept_aw ? awlen : arlen;
  wire [2:0] width = accept_aw ? awsize : arsize;
  wire [1:0] kind = accept_aw ? awburst : arburst;
  wire [31:0] span = ({24'b0, len} + 1) << width;
  wire [31:0] align_mask = (32'd1 << width) - 1;
  wire [31:0] page_end = ({20'b0, start[11:0]} & ~align_mask) + span;
  // Reject a bad address before issuing any beat. Never truncate an
  // out-of-range 64-bit request into a valid 32-bit physical address.
  wire bad_address = |start[63:32] || width > 3 || kind == 3 ||
    (kind == FIXED && len > 15) || (kind == INCR && page_end > 4096) ||
    (kind == WRAP && (|(start[31:0] & align_mask) ||
       !(len == 1 || len == 3 || len == 7 || len == 15))) ||
    (accept_aw ? (awlock || |awatop) : arlock);

  wire [31:0] step = 32'd1 << size;
  wire [31:0] aligned = addr & ~(step - 1);
  wire [31:0] increment = aligned + step;
  wire [31:0] following = burst == FIXED ? addr : burst == WRAP ?
    (addr & ~wrap_mask) | (increment & wrap_mask) : increment;
  wire [7:0] allowed = ((8'hff >> (8 - step)) << aligned[2:0]) & (8'hff << addr[2:0]);
  wire malformed = (wlast != (remaining == 0)) || |(wstrb & ~allowed);
  // An all-zero AXI strobe is a no-op. Sending it to the platform
  // would convert it into a read, possibly claiming an interrupt.
  wire skip = bad || malformed || !(|wstrb);
  wire issue_write = state == WRITE && wvalid && !skip;
  assign valid = !reset && ((state == READ && !bad) || issue_write);
  assign address = addr;
  assign wdata = {2{axi_wdata}};
  assign wmask = !issue_write ? 16'd0 : addr[3] ? {wstrb, 8'd0} : {8'd0, wstrb};
  assign wready = !reset && state == WRITE && (skip || ready);
  assign rvalid = state == READ_RESP;
  assign rlast = remaining == 0;
  assign rid = id;
  assign bvalid = state == WRITE_RESP;
  assign bid = id;

  always @(posedge clock) begin
    if (reset) begin
      state <= IDLE;
      prefer_write <= 0;
    end else case (state)
      IDLE: if (accept_aw || (arvalid && arready)) begin
        prefer_write <= !accept_aw;
        state <= accept_aw ? WRITE : READ;
        id <= accept_aw ? awid : arid;
        addr <= start[31:0];
        remaining <= len;
        size <= width;
        burst <= kind;
        wrap_mask <= span - 1;
        bad <= bad_address;
        atomic_read <= accept_aw && awatop[5];
        bresp <= bad_address ? DECERR : OKAY;
      end
      READ: if (bad || ready) begin
        state <= READ_RESP;
        rresp <= bad ? DECERR : error ? SLVERR : OKAY;
        axi_rdata <= bad || error ? 64'd0 : addr[3] ? rdata[127:64] : rdata[63:0];
      end
      READ_RESP: if (rready) begin
        if (rlast) state <= IDLE;
        else begin
          state <= READ;
          remaining <= remaining - 1;
          addr <= following;
        end
      end
      WRITE: if (wvalid && wready) begin
        if (!bad && (malformed || (!skip && error))) bresp <= SLVERR;
        if (malformed) bad <= 1;
        if (wlast || remaining == 0) state <= WRITE_RESP;
        else begin
          remaining <= remaining - 1;
          addr <= following;
        end
      end
      WRITE_RESP: if (bready) begin
        // The actual CVA6 port always has ATOP zero. Fail closed if
        // a substituted master requests an atomic with a read result.
        remaining <= 0;
        state <= atomic_read ? READ : IDLE;
      end
      default: state <= IDLE;
    endcase
  end
endmodule
