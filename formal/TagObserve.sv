// Read-only hierarchical observations preserve named combinational cuts.
// CIRCT traces the actual registers and module pins separately. The names
// of observed nets are declared in formal/modules.json, in Lean argument order.
module TagLSU(input clock, output [76:0] observe,
    output [0:0] tap_send_iresp,
    output [0:0] tap_send_fresp,
    output [0:0] tap_wb_ldst_forward_valid_0,
    output [15:0] tap_iresp_0_bits_uop_br_mask,
    output [63:0] tap__GEN_1287,
    output [0:0] tap_addr_matches_0_0,
    output [0:0] tap_addr_matches_0_1,
    output [0:0] tap_addr_matches_0_2,
    output [0:0] tap_addr_matches_0_3,
    output [0:0] tap_addr_matches_0_4,
    output [0:0] tap_addr_matches_0_5,
    output [0:0] tap_addr_matches_0_6,
    output [0:0] tap_addr_matches_0_7,
    output [0:0] tap_addr_matches_0_8,
    output [0:0] tap_addr_matches_0_9,
    output [0:0] tap_addr_matches_0_10,
    output [0:0] tap_addr_matches_0_11,
    output [0:0] tap_addr_matches_0_12,
    output [0:0] tap_addr_matches_0_13,
    output [0:0] tap_addr_matches_0_14,
    output [0:0] tap_addr_matches_0_15,
    output [0:0] tap_addr_matches_0_16,
    output [0:0] tap_addr_matches_0_17,
    output [0:0] tap_addr_matches_0_18,
    output [0:0] tap_addr_matches_0_19,
    output [0:0] tap_addr_matches_0_20,
    output [0:0] tap_addr_matches_0_21,
    output [0:0] tap_addr_matches_0_22,
    output [0:0] tap_addr_matches_0_23,
    output [0:0] tap_age_matches_0_0,
    output [0:0] tap_age_matches_0_1,
    output [0:0] tap_age_matches_0_2,
    output [0:0] tap_age_matches_0_3,
    output [0:0] tap_age_matches_0_4,
    output [0:0] tap_age_matches_0_5,
    output [0:0] tap_age_matches_0_6,
    output [0:0] tap_age_matches_0_7,
    output [0:0] tap_age_matches_0_8,
    output [0:0] tap_age_matches_0_9,
    output [0:0] tap_age_matches_0_10,
    output [0:0] tap_age_matches_0_11,
    output [0:0] tap_age_matches_0_12,
    output [0:0] tap_age_matches_0_13,
    output [0:0] tap_age_matches_0_14,
    output [0:0] tap_age_matches_0_15,
    output [0:0] tap_age_matches_0_16,
    output [0:0] tap_age_matches_0_17,
    output [0:0] tap_age_matches_0_18,
    output [0:0] tap_age_matches_0_19,
    output [0:0] tap_age_matches_0_20,
    output [0:0] tap_age_matches_0_21,
    output [0:0] tap_age_matches_0_22,
    output [0:0] tap_age_matches_0_23,
    output [23:0] tap_fast_stq_valids,
    output [7:0] tap_mask_union,
    output [7:0] tap_mask_union_1,
    output [7:0] tap_mask_union_2,
    output [7:0] tap_mask_union_3,
    output [7:0] tap_mask_union_4,
    output [7:0] tap_mask_union_5,
    output [7:0] tap_mask_union_6,
    output [7:0] tap_mask_union_7,
    output [7:0] tap_mask_union_8,
    output [7:0] tap_mask_union_9,
    output [7:0] tap_mask_union_10,
    output [7:0] tap_mask_union_11,
    output [7:0] tap_mask_union_12,
    output [7:0] tap_mask_union_13,
    output [7:0] tap_mask_union_14,
    output [7:0] tap_mask_union_15,
    output [7:0] tap_mask_union_16,
    output [7:0] tap_mask_union_17,
    output [7:0] tap_mask_union_18,
    output [7:0] tap_mask_union_19,
    output [7:0] tap_mask_union_20,
    output [7:0] tap_mask_union_21,
    output [7:0] tap_mask_union_22,
    output [7:0] tap_mask_union_23,
    output [7:0] tap__lcam_mask_mask_T_14,
    output [4:0] tap_logic_io_youngest);
  LSU dut(.clock(clock));
  assign observe[0] = dut.s0_kills_0;
  assign observe[1] = dut.dmem_req_0_valid;
  assign observe[2] = dut._GEN_1003;
  assign observe[3] = dut._GEN_1005;
  assign observe[4] = dut._GEN_1006;
  assign observe[5] = dut._GEN_1012;
  assign observe[6] = dut._GEN_1014;
  assign observe[7] = dut._GEN_1015;
  assign observe[8] = dut._GEN_1021;
  assign observe[9] = dut._GEN_1023;
  assign observe[10] = dut._GEN_1024;
  assign observe[11] = dut._GEN_1030;
  assign observe[12] = dut._GEN_1032;
  assign observe[13] = dut._GEN_1033;
  assign observe[14] = dut._GEN_1039;
  assign observe[15] = dut._GEN_1041;
  assign observe[16] = dut._GEN_1042;
  assign observe[17] = dut._GEN_1048;
  assign observe[18] = dut._GEN_1050;
  assign observe[19] = dut._GEN_1051;
  assign observe[20] = dut._GEN_1057;
  assign observe[21] = dut._GEN_1059;
  assign observe[22] = dut._GEN_1060;
  assign observe[23] = dut._GEN_1066;
  assign observe[24] = dut._GEN_1068;
  assign observe[25] = dut._GEN_1069;
  assign observe[26] = dut._GEN_1075;
  assign observe[27] = dut._GEN_1077;
  assign observe[28] = dut._GEN_1078;
  assign observe[29] = dut._GEN_1084;
  assign observe[30] = dut._GEN_1086;
  assign observe[31] = dut._GEN_1087;
  assign observe[32] = dut._GEN_1093;
  assign observe[33] = dut._GEN_1095;
  assign observe[34] = dut._GEN_1096;
  assign observe[35] = dut._GEN_1102;
  assign observe[36] = dut._GEN_1104;
  assign observe[37] = dut._GEN_1105;
  assign observe[38] = dut._GEN_1111;
  assign observe[39] = dut._GEN_1113;
  assign observe[40] = dut._GEN_1114;
  assign observe[41] = dut._GEN_1120;
  assign observe[42] = dut._GEN_1122;
  assign observe[43] = dut._GEN_1123;
  assign observe[44] = dut._GEN_1130;
  assign observe[45] = dut._GEN_1258;
  assign observe[46] = dut._GEN_889;
  assign observe[47] = dut._GEN_891;
  assign observe[48] = dut._GEN_892;
  assign observe[49] = dut._GEN_922;
  assign observe[50] = dut._GEN_924;
  assign observe[51] = dut._GEN_925;
  assign observe[52] = dut._GEN_931;
  assign observe[53] = dut._GEN_933;
  assign observe[54] = dut._GEN_934;
  assign observe[55] = dut._GEN_940;
  assign observe[56] = dut._GEN_942;
  assign observe[57] = dut._GEN_943;
  assign observe[58] = dut._GEN_949;
  assign observe[59] = dut._GEN_951;
  assign observe[60] = dut._GEN_952;
  assign observe[61] = dut._GEN_958;
  assign observe[62] = dut._GEN_960;
  assign observe[63] = dut._GEN_961;
  assign observe[64] = dut._GEN_967;
  assign observe[65] = dut._GEN_969;
  assign observe[66] = dut._GEN_970;
  assign observe[67] = dut._GEN_976;
  assign observe[68] = dut._GEN_978;
  assign observe[69] = dut._GEN_979;
  assign observe[70] = dut._GEN_985;
  assign observe[71] = dut._GEN_987;
  assign observe[72] = dut._GEN_988;
  assign observe[73] = dut._GEN_994;
  assign observe[74] = dut._GEN_996;
  assign observe[75] = dut._GEN_997;
  assign observe[76] = dut.lcam_younger_load_mask_0_0;
  assign tap_send_iresp = dut.send_iresp;
  assign tap_send_fresp = dut.send_fresp;
  assign tap_wb_ldst_forward_valid_0 = dut.wb_ldst_forward_valid_0;
  assign tap_iresp_0_bits_uop_br_mask = dut.iresp_0_bits_uop_br_mask;
  assign tap__GEN_1287 = dut._GEN_1287;
  assign tap_addr_matches_0_0 = dut.addr_matches_0_0;
  assign tap_addr_matches_0_1 = dut.addr_matches_0_1;
  assign tap_addr_matches_0_2 = dut.addr_matches_0_2;
  assign tap_addr_matches_0_3 = dut.addr_matches_0_3;
  assign tap_addr_matches_0_4 = dut.addr_matches_0_4;
  assign tap_addr_matches_0_5 = dut.addr_matches_0_5;
  assign tap_addr_matches_0_6 = dut.addr_matches_0_6;
  assign tap_addr_matches_0_7 = dut.addr_matches_0_7;
  assign tap_addr_matches_0_8 = dut.addr_matches_0_8;
  assign tap_addr_matches_0_9 = dut.addr_matches_0_9;
  assign tap_addr_matches_0_10 = dut.addr_matches_0_10;
  assign tap_addr_matches_0_11 = dut.addr_matches_0_11;
  assign tap_addr_matches_0_12 = dut.addr_matches_0_12;
  assign tap_addr_matches_0_13 = dut.addr_matches_0_13;
  assign tap_addr_matches_0_14 = dut.addr_matches_0_14;
  assign tap_addr_matches_0_15 = dut.addr_matches_0_15;
  assign tap_addr_matches_0_16 = dut.addr_matches_0_16;
  assign tap_addr_matches_0_17 = dut.addr_matches_0_17;
  assign tap_addr_matches_0_18 = dut.addr_matches_0_18;
  assign tap_addr_matches_0_19 = dut.addr_matches_0_19;
  assign tap_addr_matches_0_20 = dut.addr_matches_0_20;
  assign tap_addr_matches_0_21 = dut.addr_matches_0_21;
  assign tap_addr_matches_0_22 = dut.addr_matches_0_22;
  assign tap_addr_matches_0_23 = dut.addr_matches_0_23;
  assign tap_age_matches_0_0 = dut.age_matches_0_0;
  assign tap_age_matches_0_1 = dut.age_matches_0_1;
  assign tap_age_matches_0_2 = dut.age_matches_0_2;
  assign tap_age_matches_0_3 = dut.age_matches_0_3;
  assign tap_age_matches_0_4 = dut.age_matches_0_4;
  assign tap_age_matches_0_5 = dut.age_matches_0_5;
  assign tap_age_matches_0_6 = dut.age_matches_0_6;
  assign tap_age_matches_0_7 = dut.age_matches_0_7;
  assign tap_age_matches_0_8 = dut.age_matches_0_8;
  assign tap_age_matches_0_9 = dut.age_matches_0_9;
  assign tap_age_matches_0_10 = dut.age_matches_0_10;
  assign tap_age_matches_0_11 = dut.age_matches_0_11;
  assign tap_age_matches_0_12 = dut.age_matches_0_12;
  assign tap_age_matches_0_13 = dut.age_matches_0_13;
  assign tap_age_matches_0_14 = dut.age_matches_0_14;
  assign tap_age_matches_0_15 = dut.age_matches_0_15;
  assign tap_age_matches_0_16 = dut.age_matches_0_16;
  assign tap_age_matches_0_17 = dut.age_matches_0_17;
  assign tap_age_matches_0_18 = dut.age_matches_0_18;
  assign tap_age_matches_0_19 = dut.age_matches_0_19;
  assign tap_age_matches_0_20 = dut.age_matches_0_20;
  assign tap_age_matches_0_21 = dut.age_matches_0_21;
  assign tap_age_matches_0_22 = dut.age_matches_0_22;
  assign tap_age_matches_0_23 = dut.age_matches_0_23;
  assign tap_fast_stq_valids = dut.fast_stq_valids;
  assign tap_mask_union = dut.mask_union;
  assign tap_mask_union_1 = dut.mask_union_1;
  assign tap_mask_union_2 = dut.mask_union_2;
  assign tap_mask_union_3 = dut.mask_union_3;
  assign tap_mask_union_4 = dut.mask_union_4;
  assign tap_mask_union_5 = dut.mask_union_5;
  assign tap_mask_union_6 = dut.mask_union_6;
  assign tap_mask_union_7 = dut.mask_union_7;
  assign tap_mask_union_8 = dut.mask_union_8;
  assign tap_mask_union_9 = dut.mask_union_9;
  assign tap_mask_union_10 = dut.mask_union_10;
  assign tap_mask_union_11 = dut.mask_union_11;
  assign tap_mask_union_12 = dut.mask_union_12;
  assign tap_mask_union_13 = dut.mask_union_13;
  assign tap_mask_union_14 = dut.mask_union_14;
  assign tap_mask_union_15 = dut.mask_union_15;
  assign tap_mask_union_16 = dut.mask_union_16;
  assign tap_mask_union_17 = dut.mask_union_17;
  assign tap_mask_union_18 = dut.mask_union_18;
  assign tap_mask_union_19 = dut.mask_union_19;
  assign tap_mask_union_20 = dut.mask_union_20;
  assign tap_mask_union_21 = dut.mask_union_21;
  assign tap_mask_union_22 = dut.mask_union_22;
  assign tap_mask_union_23 = dut.mask_union_23;
  assign tap__lcam_mask_mask_T_14 = dut._lcam_mask_mask_T_14;
  assign tap_logic_io_youngest = dut.logic_io_youngest;
endmodule

module LoadReplyRam(
    input clock,
    input [1:0] readAddr, input [1:0] writeAddr,
    input push, input [64:0] data, output [64:0] payload
);
  ram_4x65 ram(
    .R0_addr(readAddr), .R0_en(1'b1), .R0_clk(clock), .R0_data(payload),
    .W0_addr(writeAddr), .W0_en(push), .W0_clk(clock), .W0_data(data)
  );
endmodule
