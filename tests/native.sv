// Compare the pinned Large BOOM forwarding encoder and return address stack
// with the native frontend, including the cycle when outputs have to change.
module native_test;
  reg age_clock = 0;
  reg [23:0] mask;
  reg [4:0] tail;
  wire [5:0] age_ref, age_dut;
  OracleAge age0(age_clock, mask, tail, age_ref[5], age_ref[4:0]);
  NativeAge age1(age_clock, mask, tail, age_dut[5], age_dut[4:0]);

  reg ras_clock = 0;
  reg [4:0] rd, wr;
  reg wen;
  reg [39:0] data;
  wire [39:0] ras_ref, ras_dut;
  OracleRAS ras0(ras_clock, rd, ras_ref, wen, wr, data);
  NativeRAS ras1(ras_clock, rd, ras_dut, wen, wr, data);

  integer age_count = 0, ras_count = 0;
  reg [5:0] age_expected;
  task check_age(input [4:0] t, input [23:0] m);
    integer i;
    reg [23:0] eligible;
    begin
      tail = t;
      mask = m;
      #1;
      if (age_count && (age_ref !== age_expected || age_dut !== age_expected))
        $fatal(1, "forwarding changed before the rising edge, vector %0d", age_count);
      // Highest set bit strictly below the tail, wrapping around if needed.
      eligible = m & ((24'b1 << t) - 1'b1);
      if (!eligible) eligible = m;
      age_expected = 0;
      for (i = 0; i < 24; i = i + 1)
        if (eligible[i]) age_expected = {1'b1, i[4:0]};
      age_clock = 1;
      #1;
      if (age_ref !== age_expected || age_dut !== age_expected)
        $fatal(1, "forwarding tail=%0d mask=%h expected=%h upstream=%h native=%h",
               tail, mask, age_expected, age_ref, age_dut);
      age_clock = 0;
      age_count = age_count + 1;
    end
  endtask

  reg [39:0] stack [0:31];
  reg [39:0] ras_expected;
  task check_ras(input [4:0] r, input valid, input [4:0] w, input [39:0] value);
    begin
      rd = r;
      wr = w;
      wen = valid;
      data = value;
      #1;
      if (ras_count && (ras_ref !== ras_expected || ras_dut !== ras_expected))
        $fatal(1, "RAS changed before the rising edge, vector %0d", ras_count);
      // A simultaneous write to the addressed entry bypasses the old value.
      if (valid) stack[w] = value;
      ras_expected = stack[r];
      ras_clock = 1;
      #1;
      if (ras_ref !== ras_expected || ras_dut !== ras_expected)
        $fatal(1, "RAS read=%0d write=%b,%0d,%h expected=%h upstream=%h native=%h",
               r, valid, w, value, ras_expected, ras_ref, ras_dut);
      ras_clock = 0;
      ras_count = ras_count + 1;
    end
  endtask

  integer t, i, j;
  reg [23:0] pair_mask;
  reg [31:0] rng = 32'hda1a90ee;
  initial begin
    for (t = 0; t < 32; t = t + 1) begin
      check_age(t, 0);
      check_age(t, '1);
      for (i = 0; i < 24; i = i + 1)
        for (j = i; j < 24; j = j + 1) begin
          pair_mask = (24'b1 << i) | (24'b1 << j);
          check_age(t, pair_mask);
          check_age(t, ~pair_mask);
        end
      for (i = 0; i < 128; i = i + 1) begin
        rng = rng ^ (rng << 13);
        rng = rng ^ (rng >> 17);
        rng = rng ^ (rng << 5);
        check_age(t, rng[23:0]);
      end
    end

    // Initialize every slot through bypass. Unwritten registers are unspecified.
    for (i = 0; i < 32; i = i + 1)
      check_ras(i, 1, i, 40'h80_a5a5_0000 + i);
    for (i = 0; i < 32; i = i + 1)
      for (j = 0; j < 32; j = j + 1) begin
        check_ras(i, 0, j, '1);
        check_ras(i, 1, j, {i[4:0], j[4:0], 30'h25aa55aa});
        check_ras(j, 0, i, '0);
      end
    for (i = 0; i < 32; i = i + 1) begin
      check_ras(i, 1, i, '1);
      check_ras(i, 1, i, '0);
      check_ras(i, 0, i, '1);
    end
    $display("PASS: %0d forwarding and %0d RAS clocked vectors", age_count, ras_count);
    $finish;
  end
endmodule
