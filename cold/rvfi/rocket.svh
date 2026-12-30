// Rocket's commit and integer write port are both in WB. Sample S1 store
// data one cycle earlier. Reject scoreboard completions until correlated.
assign retiring = {2'b0,`RVFI_TILE.core.csr_io_retire};
wire integer_write = `RVFI_TILE.core.csr_io_retire && `RVFI_TILE.core.wb_ctrl_wxd &&
                     `RVFI_TILE.core.wb_reg_raw_inst[11:7] != 0;
reg [63:0] store_s2;
`ifndef PAIR_RVFI
`include "pins.svh"
`endif
always @(posedge clock) begin
`ifndef PAIR_RVFI
  if (!reset && pins != 0) sample_pins();
`endif
  store_s2 <= `RVFI_TILE.core.io_dmem_s1_data_data;
  if (!reset) begin
    if ((^retiring) === 1'bx) $fatal(1,"unknown Rocket architectural valid");
    if (`RVFI_TILE.core.csr_io_exception !== 0) $fatal(1,"Rocket exception");
    if (`RVFI_TILE.core.ll_wen !== 0) $fatal(1,"unmatched late Rocket writeback");
    if (`RVFI_TILE.core.rf_ext.W0_en !== integer_write)
      $fatal(1,"Rocket register write enable mismatch");
    // Rocket stores nonzero register xN at inverted five-bit address N.
    if (integer_write && (~`RVFI_TILE.core.rf_ext.W0_addr !== `RVFI_TILE.core.xrfWriteBundle_wrdst ||
        `RVFI_TILE.core.rf_ext.W0_data !== `RVFI_TILE.core.xrfWriteBundle_wrdata))
      $fatal(1,"Rocket register write port mismatch");
    if (`RVFI_TILE.core.csr_io_retire) begin
      if (`RVFI_TILE.core.wb_ctrl_wxd && `RVFI_TILE.core.wb_ctrl_mem &&
          (`RVFI_TILE.core.io_dmem_resp_valid !== 1 || `RVFI_TILE.core.io_dmem_resp_bits_has_data !== 1))
        $fatal(1,"unmatched Rocket load at %h",`RVFI_TILE.core.wb_reg_pc);
      retire(orders[0],`RVFI_TILE.core.wb_reg_pc, `RVFI_TILE.core.wb_reg_raw_inst,
        `RVFI_TILE.core.wb_ctrl_wxd ? `RVFI_TILE.core.xrfWriteBundle_wrdst : 5'd0,
        `RVFI_TILE.core.xrfWriteBundle_wrdata, `RVFI_TILE.core.wb_ctrl_mem && `RVFI_TILE.core.wb_ctrl_wxd,
        `RVFI_TILE.core.wb_ctrl_mem && !`RVFI_TILE.core.wb_ctrl_wxd,
        `RVFI_TILE.core.wb_reg_wdata[39:0],`RVFI_TILE.core.wb_reg_mem_size,store_s2);
    end
  end
end
