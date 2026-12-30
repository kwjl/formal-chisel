// Rocket's commit and integer write port are both in WB. Sample S1 store
// data one cycle earlier. Reject scoreboard completions until correlated.
assign retiring = {2'b0,tile_0.core.csr_io_retire};
wire integer_write = tile_0.core.csr_io_retire && tile_0.core.wb_ctrl_wxd &&
                     tile_0.core.wb_reg_raw_inst[11:7] != 0;
reg [63:0] store_s2;
`include "pins.svh"
always @(posedge clock) begin
  if (!reset && pins != 0) sample_pins();
  store_s2 <= tile_0.core.io_dmem_s1_data_data;
  if (!reset) begin
    if ((^retiring) === 1'bx) $fatal(1,"unknown Rocket architectural valid");
    if (tile_0.core.csr_io_exception !== 0) $fatal(1,"Rocket exception");
    if (tile_0.core.ll_wen !== 0) $fatal(1,"unmatched late Rocket writeback");
    if (tile_0.core.rf_ext.W0_en !== integer_write)
      $fatal(1,"Rocket register write enable mismatch");
    // Rocket stores nonzero register xN at inverted five-bit address N.
    if (integer_write && (~tile_0.core.rf_ext.W0_addr !== tile_0.core.xrfWriteBundle_wrdst ||
        tile_0.core.rf_ext.W0_data !== tile_0.core.xrfWriteBundle_wrdata))
      $fatal(1,"Rocket register write port mismatch");
    if (tile_0.core.csr_io_retire) begin
      if (tile_0.core.wb_ctrl_wxd && tile_0.core.wb_ctrl_mem &&
          (tile_0.core.io_dmem_resp_valid !== 1 || tile_0.core.io_dmem_resp_bits_has_data !== 1))
        $fatal(1,"unmatched Rocket load at %h",tile_0.core.wb_reg_pc);
      retire(orders[0],tile_0.core.wb_reg_pc, tile_0.core.wb_reg_raw_inst,
        tile_0.core.wb_ctrl_wxd ? tile_0.core.xrfWriteBundle_wrdst : 5'd0,
        tile_0.core.xrfWriteBundle_wrdata, tile_0.core.wb_ctrl_mem && tile_0.core.wb_ctrl_wxd,
        tile_0.core.wb_ctrl_mem && !tile_0.core.wb_ctrl_wxd,
        tile_0.core.wb_reg_wdata[39:0],tile_0.core.wb_reg_mem_size,store_s2);
    end
  end
end
