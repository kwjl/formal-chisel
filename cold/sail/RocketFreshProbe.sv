// Observe only the data arbiter, tag comparison and response controls.
module RocketFreshProbe (
  input clock,
  output store, drain, fill, insert, releaseRead, writeback, accepted, uncached,
  output [11:0] storeAddr, fillAddr, releaseAddr,
  output [1:0] halves,
  output [3:0] ways, releaseWays, hit,
  output [7:0] lanes,
  output [127:0] payload,
  output [19:0] physical,
  output readMeta, writeMeta
);
  Rocket_DCache dut (.clock(clock));
  assign store = dut.dataArb_io_in_0_valid;
  assign drain = dut.pstore_drain;
  assign storeAddr = dut._dataArb_io_in_0_bits_wordMask_wordMask_T;
  assign halves = dut.dataArb_io_in_0_bits_wordMask;
  assign ways = dut.dataArb_io_in_0_bits_way_en;
  assign lanes = dut.dataArb_io_in_0_bits_eccMask;
  assign payload = dut.dataArb_io_in_0_bits_wdata;
  assign fill = dut.dataArb_io_in_1_valid;
  assign insert = dut.dataArb_io_in_1_bits_write;
  assign fillAddr = dut.dataArb_io_in_1_bits_addr;
  assign releaseRead = dut.dataArb_io_in_2_valid;
  assign releaseAddr = dut.dataArb_io_in_2_bits_addr;
  assign writeback = dut.inWriteback;
  assign releaseWays = dut.releaseWay;
  assign physical = dut.s1_tag;
  assign hit = dut.s1_hit_way;
  assign accepted = dut._io_errors_bus_valid_T;
  assign uncached = dut.grantIsUncachedData;
  assign readMeta = dut.metaArb_io_out_valid;
  assign writeMeta = dut.metaArb_io_out_bits_write;
endmodule
