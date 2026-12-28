// Demonstrate the coherent CPU interface with the pinned Ibex core and
// a single unified 64-byte write-back line. Only DRAM is cached. A miss
// acquires exclusive permission and a replacement releases it before refill.
// The CPU holds its word request stable until io_ready.
module TLCIbex(
  input wire clock,
  input wire reset,
  input wire [9:0] io_hartid,
  input wire [31:0] io_reset_vector,
  input wire io_msip,
  input wire io_mtip,
  input wire io_meip,
  input wire io_seip,
  output wire [31:0] io_tl_a_bits_address,
  output wire io_tl_a_bits_corrupt,
  output wire [127:0] io_tl_a_bits_data,
  output wire [15:0] io_tl_a_bits_mask,
  output wire [2:0] io_tl_a_bits_opcode,
  output wire [2:0] io_tl_a_bits_param,
  output wire [3:0] io_tl_a_bits_size,
  output wire [1:0] io_tl_a_bits_source,
  input wire io_tl_a_ready,
  output wire io_tl_a_valid,
  input wire [31:0] io_tl_b_bits_address,
  input wire io_tl_b_bits_corrupt,
  input wire [127:0] io_tl_b_bits_data,
  input wire [15:0] io_tl_b_bits_mask,
  input wire [2:0] io_tl_b_bits_opcode,
  input wire [1:0] io_tl_b_bits_param,
  input wire [3:0] io_tl_b_bits_size,
  input wire [1:0] io_tl_b_bits_source,
  output wire io_tl_b_ready,
  input wire io_tl_b_valid,
  output wire [31:0] io_tl_c_bits_address,
  output wire io_tl_c_bits_corrupt,
  output wire [127:0] io_tl_c_bits_data,
  output wire [2:0] io_tl_c_bits_opcode,
  output wire [2:0] io_tl_c_bits_param,
  output wire [3:0] io_tl_c_bits_size,
  output wire [1:0] io_tl_c_bits_source,
  input wire io_tl_c_ready,
  output wire io_tl_c_valid,
  input wire io_tl_d_bits_corrupt,
  input wire [127:0] io_tl_d_bits_data,
  input wire io_tl_d_bits_denied,
  input wire [2:0] io_tl_d_bits_opcode,
  input wire [1:0] io_tl_d_bits_param,
  input wire [3:0] io_tl_d_bits_sink,
  input wire [3:0] io_tl_d_bits_size,
  input wire [1:0] io_tl_d_bits_source,
  output wire io_tl_d_ready,
  input wire io_tl_d_valid,
  output wire [3:0] io_tl_e_bits_sink,
  input wire io_tl_e_ready,
  output wire io_tl_e_valid
);
  wire io_valid, io_ready, io_error;
  wire [31:0] io_address, io_wdata, io_rdata;
  wire [3:0] io_wmask;
  WordIbex core (.*);

  localparam [2:0] IDLE = 0, ACCESS = 1, FILL = 2, FINISH = 3,
                   EVICT = 4, RELEASE_ACK = 5, SNOOP = 6, FAILED = 7;
  reg [2:0] state;
  reg owned, dirty, failed, probe_hit;
  reg [25:0] tag, probe_tag;
  reg [1:0] probe_source, beat;
  reg [3:0] sink;
  reg [511:0] line;
  wire write = |io_wmask;
  wire cacheable = io_address[31];
  wire hit = owned && tag == io_address[31:6];
  wire idle = !reset && state == IDLE;
  wire request = idle && !io_tl_b_valid && io_valid;
  wire [3:0] word_mask = write ? io_wmask : 4'hf;
  wire [8:0] offset = {io_address[5:2], 5'b0};
  wire d_fire = io_tl_d_ready && io_tl_d_valid;
  wire d_error = io_tl_d_bits_denied || io_tl_d_bits_corrupt;

  // A. Source 1 belongs to the cache, source 0 to uncached accesses.
  assign io_tl_a_valid = request && (!cacheable || !owned);
  assign io_tl_a_bits_opcode = cacheable ? 3'd6 : write ? 3'd1 : 3'd4;
  assign io_tl_a_bits_param = cacheable ? 3'd1 : 3'd0; // NtoT
  assign io_tl_a_bits_address = cacheable ? {io_address[31:6], 6'd0} : io_address;
  assign io_tl_a_bits_size = cacheable ? 4'd6 : 4'd2;
  assign io_tl_a_bits_source = {1'b0, cacheable};
  assign io_tl_a_bits_mask = cacheable ? 16'hffff : {12'd0, word_mask} << {io_address[3:2], 2'b0};
  assign io_tl_a_bits_data = {4{io_wdata}};
  assign io_tl_a_bits_corrupt = 1'b0;

  // B/C. Honor a probe before allowing another CPU hit. A pending
  // voluntary release completes first. A subsequent probe sees NtoN.
  wire snoop = state == SNOOP;
  wire present = !snoop || probe_hit;
  wire send_data = present && dirty;
  assign io_tl_b_ready = idle;
  assign io_tl_c_valid = !reset && (snoop || state == EVICT);
  assign io_tl_c_bits_opcode = {1'b1, !snoop, send_data};
  assign io_tl_c_bits_param = present ? 3'd1 : 3'd5; // TtoN or NtoN
  assign io_tl_c_bits_address = {snoop ? probe_tag : tag, 6'd0};
  assign io_tl_c_bits_source = snoop ? probe_source : 2'd1;
  assign io_tl_c_bits_size = 4'd6;
  assign io_tl_c_bits_data = line[{beat, 7'd0} +: 128];
  assign io_tl_c_bits_corrupt = 1'b0;

  // D/E. Error responses are drained too. Never install a partial line.
  assign io_tl_d_ready = !reset && (state == ACCESS || state == FILL || state == RELEASE_ACK);
  assign io_tl_e_valid = !reset && state == FINISH;
  assign io_tl_e_bits_sink = sink;
  assign io_ready = (request && cacheable && hit) || (state == ACCESS && d_fire) || state == FAILED;
  assign io_rdata = cacheable ? line[offset +: 32] : io_tl_d_bits_data[offset[6:0] +: 32];
  assign io_error = state == FAILED || (state == ACCESS && d_fire &&
    (d_error || io_tl_d_bits_source != 0 || io_tl_d_bits_size != 2 ||
     io_tl_d_bits_opcode != (write ? 3'd0 : 3'd1)));

  integer lane;
  always @(posedge clock) begin
    if (reset) begin
      state <= IDLE;
      owned <= 0;
      dirty <= 0;
      beat <= 0;
    end else case (state)
      IDLE: begin
        beat <= 0;
        if (io_tl_b_valid) begin
          probe_source <= io_tl_b_bits_source;
          probe_tag <= io_tl_b_bits_address[31:6];
          probe_hit <= owned && tag == io_tl_b_bits_address[31:6];
          state <= SNOOP;
        end else if (request && cacheable && hit) begin
          if (write) begin
            dirty <= 1;
            for (lane = 0; lane < 4; lane = lane + 1)
              if (io_wmask[lane]) line[offset + lane*8 +: 8] <= io_wdata[lane*8 +: 8];
          end
        end else if (request && cacheable && owned) begin
          state <= EVICT;
        end else if (io_tl_a_valid && io_tl_a_ready) begin
          failed <= 0;
          if (cacheable) tag <= io_address[31:6];
          state <= cacheable ? FILL : ACCESS;
        end
      end
      ACCESS: if (d_fire) state <= IDLE;
      FILL: if (d_fire) begin
        line[{beat, 7'd0} +: 128] <= io_tl_d_bits_data;
        failed <= failed || d_error || io_tl_d_bits_source != 1 ||
                  io_tl_d_bits_opcode != 5 || io_tl_d_bits_size != 6 || io_tl_d_bits_param != 0;
        sink <= io_tl_d_bits_sink;
        beat <= beat + 1'b1;
        if (beat == 3) state <= FINISH;
      end
      FINISH: if (io_tl_e_ready) begin
        owned <= !failed;
        dirty <= 0;
        state <= failed ? FAILED : IDLE;
      end
      EVICT, SNOOP: if (io_tl_c_ready) begin
        beat <= beat + 1'b1;
        if (!send_data || beat == 3) begin
          if (present) begin
            owned <= 0;
            dirty <= 0;
          end
          state <= snoop ? IDLE : RELEASE_ACK;
        end
      end
      RELEASE_ACK: if (d_fire) begin
        state <= (d_error || io_tl_d_bits_opcode != 6 || io_tl_d_bits_source != 1) ? FAILED : IDLE;
      end
      FAILED: state <= IDLE;
      default: state <= IDLE;
    endcase
  end
endmodule
