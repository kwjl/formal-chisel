// Record the complete data-bearing transfers at both sides of the tile
// buffers. A data-array write need not coincide with its D beat.
wire grab_a = auto_buffer_out_a_valid[0] && auto_buffer_out_a_ready[0] &&
              auto_buffer_out_a_bits_opcode[0] == 6;
wire grab_d = auto_buffer_out_d_valid[0] && auto_buffer_out_d_ready[0] &&
              auto_buffer_out_d_bits_opcode[0] == 5;
wire grab_c = auto_buffer_out_c_valid[0] && auto_buffer_out_c_ready[0] &&
              auto_buffer_out_c_bits_opcode[0] == 7;
`define DC tile_0.dcache
`ifdef BOOM
`define REFILL(N) (`DC.mshrs.mshrs_``N``.io_refill_valid && `DC.mshrs.mshrs_``N``.io_refill_ready)
wire [3:0] grant_sources = {`REFILL(3),`REFILL(2),`REFILL(1),`REFILL(0)};
wire [39:0] grant_request = grant_sources[0] ? `DC.mshrs.mshrs_0.req_addr :
                            grant_sources[1] ? `DC.mshrs.mshrs_1.req_addr :
                            grant_sources[2] ? `DC.mshrs.mshrs_2.req_addr :
                                               `DC.mshrs.mshrs_3.req_addr;
wire grab_fill = `DC._dataWriteArb_io_out_valid && !`DC.s3_valid;
wire [11:0] fill_row = `DC._dataWriteArb_io_out_bits_addr;
wire [7:0] fill_way = `DC._dataWriteArb_io_out_bits_way_en;
wire [1:0] fill_mask = `DC._dataWriteArb_io_out_bits_wmask;
wire [127:0] fill_payload = `DC._dataWriteArb_io_out_bits_data;
`undef REFILL
`else
wire [3:0] grant_sources = 4'h1 << `DC.auto_out_d_bits_source;
wire [39:0] grant_request = `DC.s2_req_addr;
wire grab_fill = `DC.data.io_req_valid && `DC.data.io_req_bits_write && !`DC.dataArb_io_in_0_valid;
wire [11:0] fill_row = `DC.data.io_req_bits_addr;
wire [7:0] fill_way = {4'h0,`DC.data.io_req_bits_way_en};
wire [1:0] fill_mask = `DC.data.io_req_bits_wordMask & {2{&`DC.data.io_req_bits_eccMask}};
wire [127:0] fill_payload = `DC.data.io_req_bits_wdata;
`endif
`undef DC
task automatic sample_refill;
  begin
    $fwrite(pins,"T %0d %0d", cycle, {grab_fill,grab_d,grab_c,grab_a});
    if (grab_a)
      $fwrite(pins," %0d %0d %0d",auto_buffer_out_a_bits_source[0],
              auto_buffer_out_a_bits_size[0],auto_buffer_out_a_bits_address[0]);
    if (grab_c)
      $fwrite(pins," %0d %0d %0d %0d %0d",auto_buffer_out_c_bits_source[0],
              auto_buffer_out_c_bits_size[0],auto_buffer_out_c_bits_address[0],
              auto_buffer_out_c_bits_corrupt[0],auto_buffer_out_c_bits_data[0]);
    if (grab_d)
      $fwrite(pins," %0d %0d %0d %0d %0d",auto_buffer_out_d_bits_source[0],
              auto_buffer_out_d_bits_sink[0],auto_buffer_out_d_bits_size[0],
              auto_buffer_out_d_bits_denied[0] || auto_buffer_out_d_bits_corrupt[0],
              auto_buffer_out_d_bits_data[0]);
    if (grab_fill)
      $fwrite(pins," %0d %0d %0d %0d %0d %0d", grant_sources,grant_request,
              fill_row,fill_way,fill_mask,fill_payload);
    $fdisplay(pins,"");
  end
endtask
