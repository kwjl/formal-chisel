// Execute the native ROM and a six-instruction payload on the real CPU.
// Stall one cycle in four. Check the payload's four sub-beat stores.
module test;
  bit clock=1, reset=0;
  wire [31:0] address;
  wire [127:0] wdata;
  wire [15:0] wmask;
  wire valid;
  integer cycles=0;
  always #1 clock=~clock;
  reg [127:0] rom[0:4095], mem[0:1023];
  wire [127:0] rdata=address[31] ? mem[address[13:4]] : rom[address[15:4]];
  wire ready=cycles[1:0]!=2;
  `CPU cpu (
    .clock(clock), .reset(reset), .msip(1'b0), .mtip(1'b0), .meip(1'b0), .seip(1'b0),
    .valid(valid), .address(address), .wdata(wdata), .wmask(wmask),
    .ready(ready), .rdata(rdata), .error(1'b0)
  );
  localparam [31:0] DTB = `DTB_ADDRESS;
  initial begin
    $readmemh("rom.hex",rom);
    // sw a0,256(t0) / sw a1,260(t0) / lw ra,0(a1) / sw ra,264(t0)
    mem[0] = 128'h1012a4230005a08310b2a22310a2a023;
    // li t2,42 / sw t2,268(t0) / j . / j .
    mem[1] = 128'h0000006f0000006f1072a62302a00393;
    mem[16] = '1;
    @(negedge clock);
    reset=1;
    repeat(6) @(negedge clock);
    reset=0;
  end
  reg stalled=0;
  reg [31:0] saved_addr;
  reg [15:0] saved_mask;
  reg [127:0] saved_data;
  always @(posedge clock) if (!reset) begin
    cycles<=cycles+1;
    if (stalled && (!valid || address!==saved_addr || wmask!==saved_mask ||
                    (|wmask && wdata!==saved_data))) $fatal(1,"Lost stalled request");
    stalled<=valid && !ready;
    saved_addr<=address;
    saved_mask<=wmask;
    saved_data<=wdata;
    if (valid && ready && |wmask) begin
      if (address[31:4]!==28'h8000010) $fatal(1,"Unexpected store at %h",address);
      for(integer i=0;i<16;i++)
        if(wmask[i]) mem[16][8*i+:8]<=wdata[8*i+:8];
    end
    if (mem[16]==={32'd42,32'hedfe0dd0,DTB,32'd0}) begin
      $display("PASS CPU boot, DTB load and stores");
      $finish;
    end
    if (cycles==5000) $fatal(1,"Timeout %h",mem[16]);
  end
endmodule
