// Observe existing combinational ID signals without altering the product.
module RocketIntegerProbe(input clock, output [11:0] controls);
  Rocket_Rocket dut(.clock(clock));
  assign controls = {dut.id_ctrl_csr, dut.id_ctrl_fp, dut.id_ctrl_jalr, dut.id_ctrl_jal,
                     dut.id_ctrl_mem, dut.id_ctrl_div, dut.id_ctrl_amo, dut.id_ctrl_wxd,
                     dut.id_ctrl_rxs2, dut.id_ctrl_rxs1};
endmodule
