// Name the internal cut points at the Rocket DCache grant path.
module RocketRefillProbe (
  input clock,
  output store, fill, insert, publish, arb2, arb4, arb6, acquire, nack, fire,
  output [11:0] fillAddr,
  output [21:0] tag, tag2, tag7,
  output [5:0] idx4, idx5, idx6,
  output [19:0] phys,
  output [3:0] victim, wb
);
  Rocket_DCache dut (.clock(clock));
  assign store = dut.dataArb_io_in_0_valid;
  assign fill = dut.dataArb_io_in_1_valid;
  assign insert = dut.dataArb_io_in_1_bits_write;
  assign publish = dut.metaArb_io_in_3_valid;
  assign fillAddr = dut.dataArb_io_in_1_bits_addr;
  assign tag = dut.metaArb_io_in_3_bits_data;
  assign arb2 = dut.metaArb_io_in_2_valid;
  assign arb4 = dut.metaArb_io_in_4_valid;
  assign arb6 = dut.metaArb_io_in_6_valid;
  assign tag2 = dut.metaArb_io_in_2_bits_data;
  assign tag7 = dut.metaArb_io_in_7_bits_data;
  assign idx4 = dut.metaArb_io_in_4_bits_idx;
  assign idx5 = dut.metaArb_io_in_5_bits_idx;
  assign idx6 = dut.metaArb_io_in_6_bits_idx;
  assign acquire = dut.tl_out_a_valid;
  assign phys = dut.s1_tag;
  assign nack = dut.s1_nack;
  assign fire = dut._io_errors_bus_valid_T;
  assign victim = dut.s2_victim_or_hit_way;
  assign wb = dut.releaseWay;
endmodule
