// Passive DCache observations at each active edge, before register update.
// Field order matches the two CIRCT slices in tests/sail_atom_counter.py.
// The simulation export calls BOOM's _GEN_6 acceptance gate _GEN_13.
// Ignore undefined tag comparisons without a valid S2 request. Lean proves
// this masking preserves the full next state and failure output.
`define DC `RVFI_TILE.dcache
integer resfd;
initial begin
  resfd = $fopen(`RVFI_RES, "w");
  if (!resfd) $fatal(1, "cannot create reservation log");
end
always @(posedge clock) if (!reset)
  $fdisplay(resfd,"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d",
`ifdef RVFI_ROCKET
    cycle,`DC.lrscCount,`DC.lrscAddr,`DC.s2_req_addr,
    `DC.cached_grant_wait,`DC.s1_probe,`DC.s2_sc,`DC.s2_valid_masked,
    `DC.s2_valid_hit_pre_data_ecc_and_waw,`DC.s2_lr,`DC.s2_valid_cached_miss,`DC.s2_hit,
`else
    cycle,`DC.lrsc_count,`DC.lrsc_addr,`DC.s2_req_0_addr,
    `DC.s2_valid_REG,`DC.s2_sc,`DC.s2_lr,`DC._GEN_13,
    `DC._mshrs_io_req_0_valid_T_10,`DC.s2_hit_0,`DC.s2_valid_REG && `DC._s2_hit_T,`DC.s2_nack_0,
`endif
    `DC.s2_sc_fail);
`undef DC
