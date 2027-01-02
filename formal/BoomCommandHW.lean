import BoomCommandTerms

/- Proposed parent net positions and ordered SRAM operand positions.
   Every name resolves once per instance. The source projection, graph
   semantics and concrete command order are independently checked. -/
namespace CIRCTSSA.Command.HW
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 2048

def p0 : Port := ⟨1,189,false,operand% he6,operand% he5,operand% he33,lit 0 0,lit 0 0⟩
-- buffer_1.nodeIn_b_q.ram_ext.Memory
def s5 : Bank := ⟨[("_GEN_0",56104),("enq_ptr_value",50),("io_enq_bits_corrupt",56125),("io_enq_bits_data",56124),
    ("io_enq_bits_mask",56123),("io_enq_bits_address",56122),("io_enq_bits_source",56121),("io_enq_bits_size",56120),
    ("io_enq_bits_param",56119),("io_enq_bits_opcode",56118)],
  [⟨p0,0,56104,50,56132⟩]⟩

def p1 : Port := ⟨1,146,false,operand% he6,operand% he5,operand% he36,lit 0 0,lit 0 0⟩
-- buffer_1.nodeIn_d_q.ram_ext.Memory
def s6 : Bank := ⟨[("_GEN_0",56233),("enq_ptr_value",54),("io_enq_bits_corrupt",56253),("io_enq_bits_data",56252),
    ("io_enq_bits_denied",56251),("io_enq_bits_sink",56250),("io_enq_bits_source",56249),("io_enq_bits_size",56248),
    ("io_enq_bits_param",56247),("io_enq_bits_opcode",56246)],
  [⟨p1,0,56233,54,56260⟩]⟩

def p2 : Port := ⟨1,190,false,operand% he6,operand% he5,operand% he38,lit 0 0,lit 0 0⟩
-- buffer_1.nodeOut_a_q.ram_ext.Memory
def s7 : Bank := ⟨[("_GEN_0",56298),("enq_ptr_value",58),("io_enq_bits_corrupt",56832),("io_enq_bits_data",56830),
    ("io_enq_bits_mask",56813),("io_enq_bits_address",56698),("io_enq_bits_source",56673),("io_enq_bits_size",56655),
    ("io_enq_bits_param",56638),("io_enq_bits_opcode",56389)],
  [⟨p2,0,56298,58,56839⟩]⟩

def p3 : Port := ⟨1,174,false,operand% he6,operand% he5,operand% he41,lit 0 0,lit 0 0⟩
-- buffer_1.nodeOut_c_q.ram_ext.Memory
def s8 : Bank := ⟨[("_GEN_0",56880),("enq_ptr_value",62),("io_enq_bits_corrupt",56943),("io_enq_bits_data",56941),
    ("io_enq_bits_address",56930),("io_enq_bits_source",56923),("io_enq_bits_size",56918),("io_enq_bits_param",56913),
    ("io_enq_bits_opcode",56903)],
  [⟨p3,0,56880,62,56949⟩]⟩

def p4 : Port := ⟨1,4,false,operand% he6,operand% he5,operand% he18,lit 0 0,lit 0 0⟩
-- buffer_1.nodeOut_e_q.ram_ext.Memory
def s9 : Bank := ⟨[("_GEN_0",57120),("enq_ptr_value",66),("io_enq_bits_sink",57159)],
  [⟨p4,0,57120,66,57159⟩]⟩

def p5 : Port := ⟨1,144,false,operand% he6,operand% he5,operand% he45,lit 0 0,lit 0 0⟩
-- buffer_2.nodeIn_d_q.ram_ext.Memory
def s10 : Bank := ⟨[("_GEN_0",57175),("enq_ptr_value",70),("io_enq_bits_corrupt",56253),("io_enq_bits_data",56252),
    ("io_enq_bits_denied",56251),("io_enq_bits_sink",56250),("io_enq_bits_source",55627),("io_enq_bits_size",56248),
    ("io_enq_bits_param",56247),("io_enq_bits_opcode",56246)],
  [⟨p5,0,57175,70,57195⟩]⟩

def p6 : Port := ⟨1,188,false,operand% he6,operand% he5,operand% he48,lit 0 0,lit 0 0⟩
-- buffer_2.nodeOut_a_q.ram_ext.Memory
def s11 : Bank := ⟨[("_GEN_0",57226),("enq_ptr_value",74),("io_enq_bits_corrupt",55627),("io_enq_bits_data",57246),
    ("io_enq_bits_mask",57245),("io_enq_bits_address",57244),("io_enq_bits_source",55627),("io_enq_bits_size",57241),
    ("io_enq_bits_param",57240),("io_enq_bits_opcode",57239)],
  [⟨p6,0,57226,74,57253⟩]⟩

def p7 : Port := ⟨1,14,false,operand% he58,operand% he57,operand% he62,lit 0 0,lit 0 0⟩
def p8 : Port := ⟨1,14,false,operand% he65,operand% he64,operand% he69,lit 0 0,lit 0 0⟩
def p9 : Port := ⟨1,14,false,operand% he72,operand% he71,operand% he76,lit 0 0,lit 0 0⟩
-- core.bregfile.regfile_ext.Memory
def s12 : Bank := ⟨[("io_write_ports_2_valid",101413),("io_write_ports_2_bits_addr",101445),("io_write_ports_2_bits_data_rxq_idx",58000),("io_write_ports_2_bits_data_stq_idx",33535),
    ("io_write_ports_2_bits_data_ldq_idx",33533),("io_write_ports_1_valid",101397),("io_write_ports_1_bits_addr",101452),("io_write_ports_1_bits_data_rxq_idx",58000),
    ("io_write_ports_1_bits_data_stq_idx",33527),("io_write_ports_1_bits_data_ldq_idx",33525),("io_write_ports_0_valid",101439),("io_write_ports_0_bits_addr",101460),
    ("io_write_ports_0_bits_data_rxq_idx",58000),("io_write_ports_0_bits_data_stq_idx",33543),("io_write_ports_0_bits_data_ldq_idx",33541)],
  [⟨p7,0,101413,101446,101449⟩,⟨p8,0,101397,101453,101456⟩,⟨p9,0,101439,101461,101464⟩]⟩

def p10 : Port := ⟨1,72,false,operand% he81,operand% he80,operand% he86,lit 0 0,lit 0 0⟩
-- core.fp_pipeline.fp_exe_unit_0.queue.ram_ext.Memory
def s13 : Bank := ⟨[("_GEN_11",121424),("enq_ptr_value",8680),("io_enq_bits_fflags_bits",121446),("io_enq_bits_fflags_valid",8487),
    ("io_enq_bits_predicated",115649),("io_enq_bits_data",115880)],
  [⟨p10,0,121424,8680,121449⟩]⟩

def p11 : Port := ⟨1,65,false,operand% he65,operand% he63,operand% he94,lit 0 0,lit 0 0⟩
def p12 : Port := ⟨1,65,false,operand% he72,operand% he70,operand% he95,lit 0 0,lit 0 0⟩
-- core.fp_pipeline.fregfile.rfs_0.rf.regfile_ext.Memory
def s14 : Bank := ⟨[("io_write_ports_1_valid",115856),("io_write_ports_1_bits_addr",8467),("io_write_ports_1_bits_data",115880),("io_write_ports_0_valid",136322),
    ("io_write_ports_0_bits_addr",124839),("io_write_ports_0_bits_data",136629)],
  [⟨p11,0,115856,8467,115880⟩,⟨p12,0,136322,124839,136629⟩]⟩

def p13 : Port := ⟨1,20,false,operand% he58,operand% he109,operand% he110,lit 0 0,lit 0 0⟩
def p14 : Port := ⟨1,20,false,operand% he65,operand% he111,operand% he112,lit 0 0,lit 0 0⟩
def p15 : Port := ⟨1,20,false,operand% he72,operand% he113,operand% he114,lit 0 0,lit 0 0⟩
-- core.immregfile.regfile_ext.Memory
def s15 : Bank := ⟨[("io_write_ports_2_valid",154819),("io_write_ports_2_bits_addr",154840),("io_write_ports_2_bits_data",33530),("io_write_ports_1_valid",154814),
    ("io_write_ports_1_bits_addr",154845),("io_write_ports_1_bits_data",33522),("io_write_ports_0_valid",154834),("io_write_ports_0_bits_addr",154851),
    ("io_write_ports_0_bits_data",33538)],
  [⟨p13,0,154819,154841,33530⟩,⟨p14,0,154814,154846,33522⟩,⟨p15,0,154834,154852,33538⟩]⟩

def p16 : Port := ⟨1,64,false,operand% he130,operand% he129,operand% he131,lit 0 0,lit 0 0⟩
def p17 : Port := ⟨1,64,false,operand% he134,operand% he133,operand% he135,lit 0 0,lit 0 0⟩
def p18 : Port := ⟨1,64,false,operand% he58,operand% he136,operand% he137,lit 0 0,lit 0 0⟩
def p19 : Port := ⟨1,64,false,operand% he65,operand% he138,operand% he139,lit 0 0,lit 0 0⟩
def p20 : Port := ⟨1,64,false,operand% he72,operand% he140,operand% he141,lit 0 0,lit 0 0⟩
-- core.iregfile.rfs_0.rf.regfile_ext.Memory
def s16 : Bank := ⟨[("io_write_ports_4_valid",155558),("io_write_ports_4_bits_addr",155588),("io_write_ports_4_bits_data",63850),("io_write_ports_3_valid",155555),
    ("io_write_ports_3_bits_addr",155594),("io_write_ports_3_bits_data",62865),("io_write_ports_2_valid",155552),("io_write_ports_2_bits_addr",155600),
    ("io_write_ports_2_bits_data",61880),("io_write_ports_1_valid",155549),("io_write_ports_1_bits_addr",155606),("io_write_ports_1_bits_data",155631),
    ("io_write_ports_0_valid",155579),("io_write_ports_0_bits_addr",155636),("io_write_ports_0_bits_data",14167)],
  [⟨p16,0,155558,155589,63850⟩,⟨p17,0,155555,155595,62865⟩,⟨p18,0,155552,155601,61880⟩,
   ⟨p19,0,155549,155607,155631⟩,⟨p20,0,155579,155637,14167⟩]⟩

-- core.iregfile.rfs_1.rf.regfile_ext.Memory
def s17 : Bank := ⟨[("io_write_ports_4_valid",156183),("io_write_ports_4_bits_addr",155588),("io_write_ports_4_bits_data",63850),("io_write_ports_3_valid",156182),
    ("io_write_ports_3_bits_addr",155594),("io_write_ports_3_bits_data",62865),("io_write_ports_2_valid",156181),("io_write_ports_2_bits_addr",155600),
    ("io_write_ports_2_bits_data",61880),("io_write_ports_1_valid",156180),("io_write_ports_1_bits_addr",155606),("io_write_ports_1_bits_data",155631),
    ("io_write_ports_0_valid",156202),("io_write_ports_0_bits_addr",155636),("io_write_ports_0_bits_data",14167)],
  [⟨p16,0,156183,156210,63850⟩,⟨p17,0,156182,156214,62865⟩,⟨p18,0,156181,156218,61880⟩,
   ⟨p19,0,156180,156222,155631⟩,⟨p20,0,156202,156227,14167⟩]⟩

def p21 : Port := ⟨1,1,false,operand% he72,operand% he113,operand% he146,lit 0 0,lit 0 0⟩
-- core.pregfile.regfile_ext.Memory
def s18 : Bank := ⟨[("io_write_ports_0_valid",173666),("io_write_ports_0_bits_addr",173675),("io_write_ports_0_bits_data",173685)],
  [⟨p21,0,173666,173676,173685⟩]⟩

def p22 : Port := ⟨3,30,false,operand% he2,operand% he150,operand% he175,operand% he176,lit 0 0⟩
-- core.rob.rob_compact_uop_mem_ext.Memory
def s19 : Bank := ⟨[("_GEN_2194",179991),("rob_tail",18559),("io_enq_uops_0_stale_pdst",74821),("io_enq_uops_0_pdst",74452),
    ("io_enq_uops_0_ldst",17888),("io_enq_uops_0_dst_rtype",17824),("io_enq_uops_0_uses_stq",17912),("io_enq_uops_0_uses_ldq",17911),
    ("io_enq_uops_0_ftq_idx",17852),("io_enq_uops_0_is_fencei",17874),("io_enq_uops_1_stale_pdst",75602),("io_enq_uops_1_pdst",75394),
    ("io_enq_uops_1_ldst",17686),("io_enq_uops_1_dst_rtype",17622),("io_enq_uops_1_uses_stq",17710),("io_enq_uops_1_uses_ldq",17709),
    ("io_enq_uops_1_ftq_idx",17650),("io_enq_uops_1_is_fencei",17672),("io_enq_uops_2_stale_pdst",76471),("io_enq_uops_2_pdst",76233),
    ("io_enq_uops_2_ldst",17787),("io_enq_uops_2_dst_rtype",17723),("io_enq_uops_2_uses_stq",17811),("io_enq_uops_2_uses_ldq",17810),
    ("io_enq_uops_2_ftq_idx",17751),("io_enq_uops_2_is_fencei",17773)],
  [⟨p22,0,184876,18559,184920⟩,⟨p22,1,184874,18559,184926⟩,⟨p22,2,184888,18559,184933⟩]⟩

def p23 : Port := ⟨1,72,false,operand% he180,operand% he179,operand% he86,lit 0 0,lit 0 0⟩
-- core.unique_exe_unit_0.io_ifpu_resp_queue.ram_ext.Memory
def s20 : Bank := ⟨[("_GEN_8",221694),("enq_ptr_value",30328),("io_enq_bits_fflags_bits",30089),("io_enq_bits_fflags_valid",30325),
    ("io_enq_bits_predicated",218344),("io_enq_bits_data",221718)],
  [⟨p23,0,221694,30328,221721⟩]⟩

def p24 : Port := ⟨2,64,false,operand% he191,operand% he187,operand% he192,operand% he193,lit 0 0⟩
-- dcache.data.array_0_0_ext.Memory
def s21 : Bank := ⟨[("io_write_bits_wmask",234291),("io_write_bits_way_en",234273),("io_write_valid",234279),("io_write_bits_addr",234331),
    ("io_write_bits_data",234368)],
  [⟨p24,0,234293,234332,234369⟩,⟨p24,1,234301,234332,234374⟩]⟩

def p25 : Port := ⟨2,64,false,operand% he197,operand% he187,operand% he192,operand% he193,lit 0 0⟩
-- dcache.data.array_1_0_ext.Memory
def s22 : Bank := ⟨[("io_write_bits_wmask",234291),("io_write_bits_way_en",234273),("io_write_valid",234279),("io_write_bits_addr",234331),
    ("io_write_bits_data",234368)],
  [⟨p25,0,235165,234332,235182⟩,⟨p25,1,235173,234332,235187⟩]⟩

def p26 : Port := ⟨2,64,false,operand% he201,operand% he187,operand% he192,operand% he193,lit 0 0⟩
-- dcache.data.array_2_0_ext.Memory
def s23 : Bank := ⟨[("io_write_bits_wmask",234291),("io_write_bits_way_en",234273),("io_write_valid",234279),("io_write_bits_addr",234331),
    ("io_write_bits_data",234368)],
  [⟨p26,0,235202,234332,235219⟩,⟨p26,1,235210,234332,235224⟩]⟩

def p27 : Port := ⟨2,64,false,operand% he205,operand% he187,operand% he192,operand% he193,lit 0 0⟩
-- dcache.data.array_3_0_ext.Memory
def s24 : Bank := ⟨[("io_write_bits_wmask",234291),("io_write_bits_way_en",234273),("io_write_valid",234279),("io_write_bits_addr",234331),
    ("io_write_bits_data",234368)],
  [⟨p27,0,235239,234332,235256⟩,⟨p27,1,235247,234332,235261⟩]⟩

def p28 : Port := ⟨2,64,false,operand% he209,operand% he187,operand% he192,operand% he193,lit 0 0⟩
-- dcache.data.array_4_0_ext.Memory
def s25 : Bank := ⟨[("io_write_bits_wmask",234291),("io_write_bits_way_en",234273),("io_write_valid",234279),("io_write_bits_addr",234331),
    ("io_write_bits_data",234368)],
  [⟨p28,0,235276,234332,235293⟩,⟨p28,1,235284,234332,235298⟩]⟩

def p29 : Port := ⟨2,64,false,operand% he213,operand% he187,operand% he192,operand% he193,lit 0 0⟩
-- dcache.data.array_5_0_ext.Memory
def s26 : Bank := ⟨[("io_write_bits_wmask",234291),("io_write_bits_way_en",234273),("io_write_valid",234279),("io_write_bits_addr",234331),
    ("io_write_bits_data",234368)],
  [⟨p29,0,235313,234332,235330⟩,⟨p29,1,235321,234332,235335⟩]⟩

def p30 : Port := ⟨2,64,false,operand% he217,operand% he187,operand% he192,operand% he193,lit 0 0⟩
-- dcache.data.array_6_0_ext.Memory
def s27 : Bank := ⟨[("io_write_bits_wmask",234291),("io_write_bits_way_en",234273),("io_write_valid",234279),("io_write_bits_addr",234331),
    ("io_write_bits_data",234368)],
  [⟨p30,0,235350,234332,235367⟩,⟨p30,1,235358,234332,235372⟩]⟩

def p31 : Port := ⟨2,64,false,operand% he221,operand% he187,operand% he192,operand% he193,lit 0 0⟩
-- dcache.data.array_7_0_ext.Memory
def s28 : Bank := ⟨[("io_write_bits_wmask",234291),("io_write_bits_way_en",234273),("io_write_valid",234279),("io_write_bits_addr",234331),
    ("io_write_bits_data",234368)],
  [⟨p31,0,235387,234332,235404⟩,⟨p31,1,235395,234332,235409⟩]⟩

def p32 : Port := ⟨8,22,true,operand% he228,operand% he226,operand% he231,operand% he236,operand% he223⟩
-- dcache.meta_0.tag_array_ext.Memory
def s29 : Bank := ⟨[("_GEN_2",235621),("_rst_cnt_6",235595),("io_write_bits_way_en",235673),("_GEN",235667),
    ("_GEN_3",235746),("io_read_bits_idx",235758),("_GEN_0",235807),("_GEN_1",235796)],
  [⟨p32,0,235695,235759,235823⟩,⟨p32,1,235692,235759,235829⟩,⟨p32,2,235689,235759,235837⟩,
   ⟨p32,3,235686,235759,235845⟩,⟨p32,4,235683,235759,235853⟩,⟨p32,5,235680,235759,235861⟩,
   ⟨p32,6,235677,235759,235869⟩,⟨p32,7,235728,235759,235876⟩]⟩

def p33 : Port := ⟨1,141,false,operand% he239,operand% he80,operand% he248,lit 0 0,lit 0 0⟩
-- dcache.mshrs.mshrs_0.rpq.main.ram_ext.Memory
def s30 : Bank := ⟨[("_GEN_16",237221),("enq_ptr_value",33871),("io_enq_bits_sdq_id",236943),("io_enq_bits_way_en",136809),
    ("io_enq_bits_old_meta_tag",236891),("io_enq_bits_old_meta_coh_state",236710),("io_enq_bits_tag_match",136649),("io_enq_bits_is_hella",42564),
    ("io_enq_bits_data",42563),("io_enq_bits_addr",42562)],
  [⟨p33,0,237221,33871,237247⟩]⟩

-- dcache.mshrs.mshrs_1.rpq.main.ram_ext.Memory
def s31 : Bank := ⟨[("_GEN_16",243920),("enq_ptr_value",35916),("io_enq_bits_sdq_id",236943),("io_enq_bits_way_en",136809),
    ("io_enq_bits_old_meta_tag",236891),("io_enq_bits_old_meta_coh_state",236710),("io_enq_bits_tag_match",136649),("io_enq_bits_is_hella",42564),
    ("io_enq_bits_data",42563),("io_enq_bits_addr",42562)],
  [⟨p33,0,243920,35916,243946⟩]⟩

-- dcache.mshrs.mshrs_2.rpq.main.ram_ext.Memory
def s32 : Bank := ⟨[("_GEN_16",250586),("enq_ptr_value",37961),("io_enq_bits_sdq_id",236943),("io_enq_bits_way_en",136809),
    ("io_enq_bits_old_meta_tag",236891),("io_enq_bits_old_meta_coh_state",236710),("io_enq_bits_tag_match",136649),("io_enq_bits_is_hella",42564),
    ("io_enq_bits_data",42563),("io_enq_bits_addr",42562)],
  [⟨p33,0,250586,37961,250612⟩]⟩

-- dcache.mshrs.mshrs_3.rpq.main.ram_ext.Memory
def s33 : Bank := ⟨[("_GEN_16",257251),("enq_ptr_value",40006),("io_enq_bits_sdq_id",236943),("io_enq_bits_way_en",136809),
    ("io_enq_bits_old_meta_tag",236891),("io_enq_bits_old_meta_coh_state",236710),("io_enq_bits_tag_match",136649),("io_enq_bits_is_hella",42564),
    ("io_enq_bits_data",42563),("io_enq_bits_addr",42562)],
  [⟨p33,0,257251,40006,257277⟩]⟩

def p34 : Port := ⟨1,65,false,operand% he253,operand% he252,operand% he254,lit 0 0,lit 0 0⟩
-- dcache.mshrs.respq.ram_ext.Memory
def s34 : Bank := ⟨[("_GEN_4",263417),("enq_ptr_value",41926),("io_enq_bits_is_hella",263610),("io_enq_bits_data",263606)],
  [⟨p34,0,263417,41926,263611⟩]⟩

def p35 : Port := ⟨1,64,false,operand% he259,operand% he258,operand% he260,lit 0 0,lit 0 0⟩
-- dcache.mshrs.sdq_ext.Memory
def s35 : Bank := ⟨[("_GEN_28",265056),("_GEN_51",236943),("io_req_0_bits_data",42563)],
  [⟨p35,0,265056,236943,42563⟩]⟩

def p36 : Port := ⟨4,2,true,operand% he267,operand% he265,operand% he272,operand% he274,operand% he262⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_0_ext.Memory
def s36 : Bank := ⟨[("_GEN_47",276421),("_GEN_93",276448),("_GEN_46",276423),("_GEN_45",276481),
    ("_io_f0_pc_14to7_6",276482),("_GEN_41",276573),("_GEN_42",276553),("_GEN_43",276533),
    ("_GEN_44",276513)],
  [⟨p36,0,276457,276483,276577⟩,⟨p36,1,276454,276483,276583⟩,⟨p36,2,276451,276483,276591⟩,
   ⟨p36,3,276473,276483,276598⟩]⟩

def p37 : Port := ⟨4,2,true,operand% he280,operand% he278,operand% he285,operand% he274,operand% he276⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_1_ext.Memory
def s37 : Bank := ⟨[("_GEN_40",276615),("_GEN_93",276448),("_GEN_39",276617),("_GEN_45",276481),
    ("_io_f0_pc_14to7_5",276482),("_GEN_35",276573),("_GEN_36",276553),("_GEN_37",276533),
    ("_GEN_38",276513)],
  [⟨p37,0,276627,276650,276654⟩,⟨p37,1,276624,276650,276660⟩,⟨p37,2,276621,276650,276668⟩,
   ⟨p37,3,276643,276650,276675⟩]⟩

def p38 : Port := ⟨4,2,true,operand% he292,operand% he290,operand% he297,operand% he274,operand% he288⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_2_ext.Memory
def s38 : Bank := ⟨[("_GEN_34",276692),("_GEN_93",276448),("_GEN_33",276694),("_GEN_45",276481),
    ("_io_f0_pc_14to7_4",276482),("_GEN_29",276573),("_GEN_30",276553),("_GEN_31",276533),
    ("_GEN_32",276513)],
  [⟨p38,0,276704,276727,276731⟩,⟨p38,1,276701,276727,276737⟩,⟨p38,2,276698,276727,276745⟩,
   ⟨p38,3,276720,276727,276752⟩]⟩

def p39 : Port := ⟨4,2,true,operand% he303,operand% he301,operand% he308,operand% he274,operand% he259⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_3_ext.Memory
def s39 : Bank := ⟨[("_GEN_28",276769),("_GEN_93",276448),("_GEN_27",276771),("_GEN_45",276481),
    ("_io_f0_pc_14to7_3",276482),("_GEN_23",276573),("_GEN_24",276553),("_GEN_25",276533),
    ("_GEN_26",276513)],
  [⟨p39,0,276781,276804,276808⟩,⟨p39,1,276778,276804,276814⟩,⟨p39,2,276775,276804,276822⟩,
   ⟨p39,3,276797,276804,276829⟩]⟩

def p40 : Port := ⟨4,2,true,operand% he315,operand% he313,operand% he320,operand% he274,operand% he311⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_4_ext.Memory
def s40 : Bank := ⟨[("_GEN_22",276846),("_GEN_93",276448),("_GEN_21",276848),("_GEN_45",276481),
    ("_io_f0_pc_14to7_2",276482),("_GEN_17",276573),("_GEN_18",276553),("_GEN_19",276533),
    ("_GEN_20",276513)],
  [⟨p40,0,276858,276881,276885⟩,⟨p40,1,276855,276881,276891⟩,⟨p40,2,276852,276881,276899⟩,
   ⟨p40,3,276874,276881,276906⟩]⟩

def p41 : Port := ⟨4,2,true,operand% he326,operand% he324,operand% he331,operand% he274,operand% he239⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_5_ext.Memory
def s41 : Bank := ⟨[("_GEN_16",276923),("_GEN_93",276448),("_GEN_15",276925),("_GEN_45",276481),
    ("_io_f0_pc_14to7_1",276482),("_GEN_11",276573),("_GEN_12",276553),("_GEN_13",276533),
    ("_GEN_14",276513)],
  [⟨p41,0,276935,276958,276962⟩,⟨p41,1,276932,276958,276968⟩,⟨p41,2,276929,276958,276976⟩,
   ⟨p41,3,276951,276958,276983⟩]⟩

def p42 : Port := ⟨4,2,true,operand% he338,operand% he336,operand% he343,operand% he274,operand% he334⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_6_ext.Memory
def s42 : Bank := ⟨[("_GEN_10",277000),("_GEN_93",276448),("_GEN_9",277002),("_GEN_45",276481),
    ("_io_f0_pc_14to7_0",276482),("_GEN_5",276573),("_GEN_6",276553),("_GEN_7",276533),
    ("_GEN_8",276513)],
  [⟨p42,0,277012,277035,277039⟩,⟨p42,1,277009,277035,277045⟩,⟨p42,2,277006,277035,277053⟩,
   ⟨p42,3,277028,277035,277060⟩]⟩

def p43 : Port := ⟨4,2,true,operand% he349,operand% he347,operand% he353,operand% he274,operand% he253⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_7_ext.Memory
def s43 : Bank := ⟨[("_GEN_4",277077),("_GEN_93",276448),("_GEN_3",277079),("_GEN_45",276481),
    ("_io_f0_pc_14to7",276482),("_GEN",276573),("_GEN_0",276553),("_GEN_1",276533),
    ("_GEN_2",276513)],
  [⟨p43,0,277089,277112,277116⟩,⟨p43,1,277086,277112,277122⟩,⟨p43,2,277083,277112,277130⟩,
   ⟨p43,3,277105,277112,277137⟩]⟩

def p44 : Port := ⟨4,14,false,operand% he361,operand% he360,operand% he366,operand% he367,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.btb.btb_data_way_0_ext.Memory
def s44 : Bank := ⟨[("_GEN_67",277473),("_GEN_64",277457),("_GEN_63",277504),("_GEN_14",277521),
    ("_GEN_13",277521),("_GEN_12",277521),("_GEN_11",277521)],
  [⟨p44,0,277479,277504,277523⟩,⟨p44,1,277477,277504,277529⟩,⟨p44,2,277475,277504,277537⟩,
   ⟨p44,3,277495,277504,277544⟩]⟩

def p45 : Port := ⟨4,14,false,operand% he370,operand% he360,operand% he375,operand% he367,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.btb.btb_data_way_1_ext.Memory
def s45 : Bank := ⟨[("_GEN_67",277473),("_GEN_71",277557),("_GEN_63",277504),("_GEN_10",277521),
    ("_GEN_9",277521),("_GEN_8",277521),("_GEN_7",277521)],
  [⟨p45,0,277563,277504,277590⟩,⟨p45,1,277561,277504,277596⟩,⟨p45,2,277559,277504,277604⟩,
   ⟨p45,3,277579,277504,277611⟩]⟩

def p46 : Port := ⟨1,40,false,operand% he383,operand% he379,operand% he384,lit 0 0,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.btb.btb_ebtb_ext.Memory
def s46 : Bank := ⟨[("_GEN_66",277472),("_GEN_69",277519),("s1_update_idx",43137),("s1_update_bits_target",43136)],
  [⟨p46,0,277624,277503,43136⟩]⟩

def p47 : Port := ⟨4,30,false,operand% he361,operand% he360,operand% he391,operand% he392,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.btb.btb_meta_way_0_ext.Memory
def s47 : Bank := ⟨[("_GEN_72",277645),("_GEN_64",277457),("_GEN_63",277504),("_GEN_3",277699),
    ("_GEN_4",277694),("_GEN_5",277689),("_GEN_6",277684)],
  [⟨p47,0,277651,277504,277703⟩,⟨p47,1,277649,277504,277709⟩,⟨p47,2,277647,277504,277717⟩,
   ⟨p47,3,277667,277504,277724⟩]⟩

def p48 : Port := ⟨4,30,false,operand% he370,operand% he360,operand% he399,operand% he392,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.btb.btb_meta_way_1_ext.Memory
def s48 : Bank := ⟨[("_GEN_72",277645),("_GEN_71",277557),("_GEN_63",277504),("_GEN",277699),
    ("_GEN_0",277694),("_GEN_1",277689),("_GEN_2",277684)],
  [⟨p48,0,277741,277504,277767⟩,⟨p48,1,277739,277504,277773⟩,⟨p48,2,277737,277504,277781⟩,
   ⟨p48,3,277757,277504,277788⟩]⟩

def p49 : Port := ⟨4,11,false,operand% he311,operand% he407,operand% he412,operand% he419,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_0_1.tage_table_2_ext.Memory
def s49 : Bank := ⟨[("doing_reset",43692),("io_update_mask_0",43719),("io_update_mask_1",43720),("io_update_mask_2",43721),
    ("io_update_mask_3",43722),("_GEN_22",281759),("reset_idx",43693),("_GEN_20",281822),
    ("_GEN_7",281940),("_GEN_8",281916),("_GEN_9",281892),("_GEN_10",281868)],
  [⟨p49,0,281796,281823,281944⟩,⟨p49,1,281794,281823,281950⟩,⟨p49,2,281792,281823,281958⟩,
   ⟨p49,3,281812,281823,281965⟩]⟩

def p50 : Port := ⟨8,1,false,operand% he434,operand% he426,operand% he438,operand% he449,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_0_1.tage_u_2_ext.Memory
def s50 : Bank := ⟨[("doing_reset",43692),("_GEN_38",281980),("clear_u_ctr",43691),("io_update_u_mask_0",43736),
    ("io_update_u_mask_1",43737),("io_update_u_mask_2",43738),("io_update_u_mask_3",43739),("_GEN_39",281981),
    ("reset_idx",43693),("_GEN_20",281822),("_GEN",282083),("_GEN_0",282081),
    ("_GEN_1",282079),("_GEN_2",282077),("_GEN_3",282075),("_GEN_4",282073),
    ("_GEN_5",282071),("_GEN_6",282069)],
  [⟨p50,0,282018,282063,282091⟩,⟨p50,1,282016,282063,282097⟩,⟨p50,2,282014,282063,282105⟩,
   ⟨p50,3,282012,282063,282113⟩,⟨p50,4,282010,282063,282121⟩,⟨p50,5,282008,282063,282129⟩,
   ⟨p50,6,282006,282063,282137⟩,⟨p50,7,282050,282063,282144⟩]⟩

-- frontend.bpd.banked_predictors_0.tage.tt_1_1.tage_table_4_ext.Memory
def s51 : Bank := ⟨[("doing_reset",43742),("io_update_mask_0",43769),("io_update_mask_1",43770),("io_update_mask_2",43771),
    ("io_update_mask_3",43772),("_GEN_22",282428),("reset_idx",43743),("_GEN_20",282489),
    ("_GEN_7",282606),("_GEN_8",282582),("_GEN_9",282558),("_GEN_10",282534)],
  [⟨p49,0,282463,282490,282610⟩,⟨p49,1,282461,282490,282616⟩,⟨p49,2,282459,282490,282624⟩,
   ⟨p49,3,282479,282490,282631⟩]⟩

-- frontend.bpd.banked_predictors_0.tage.tt_1_1.tage_u_4_ext.Memory
def s52 : Bank := ⟨[("doing_reset",43742),("_GEN_38",282646),("clear_u_ctr",43741),("io_update_u_mask_0",43786),
    ("io_update_u_mask_1",43787),("io_update_u_mask_2",43788),("io_update_u_mask_3",43789),("_GEN_39",282647),
    ("reset_idx",43743),("_GEN_20",282489),("_GEN",282749),("_GEN_0",282747),
    ("_GEN_1",282745),("_GEN_2",282743),("_GEN_3",282741),("_GEN_4",282739),
    ("_GEN_5",282737),("_GEN_6",282735)],
  [⟨p50,0,282684,282729,282757⟩,⟨p50,1,282682,282729,282763⟩,⟨p50,2,282680,282729,282771⟩,
   ⟨p50,3,282678,282729,282779⟩,⟨p50,4,282676,282729,282787⟩,⟨p50,5,282674,282729,282795⟩,
   ⟨p50,6,282672,282729,282803⟩,⟨p50,7,282716,282729,282810⟩]⟩

def p51 : Port := ⟨4,12,false,operand% he311,operand% he459,operand% he464,operand% he419,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_2_1.tage_table_8_ext.Memory
def s53 : Bank := ⟨[("doing_reset",43792),("io_update_mask_0",43819),("io_update_mask_1",43820),("io_update_mask_2",43821),
    ("io_update_mask_3",43822),("_GEN_22",282929),("reset_idx",43793),("_GEN_20",282987),
    ("_GEN_7",283105),("_GEN_8",283081),("_GEN_9",283057),("_GEN_10",283033)],
  [⟨p51,0,282962,282988,283109⟩,⟨p51,1,282960,282988,283115⟩,⟨p51,2,282958,282988,283123⟩,
   ⟨p51,3,282978,282988,283130⟩]⟩

def p52 : Port := ⟨8,1,false,operand% he476,operand% he471,operand% he438,operand% he482,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_2_1.tage_u_8_ext.Memory
def s54 : Bank := ⟨[("doing_reset",43792),("_GEN_36",283146),("clear_u_ctr",43791),("io_update_u_mask_0",43836),
    ("io_update_u_mask_1",43837),("io_update_u_mask_2",43838),("io_update_u_mask_3",43839),("_GEN_37",283147),
    ("reset_idx",43793),("_GEN_20",282987),("_GEN",283248),("_GEN_0",283246),
    ("_GEN_1",283244),("_GEN_2",283242),("_GEN_3",283240),("_GEN_4",283238),
    ("_GEN_5",283236),("_GEN_6",283234)],
  [⟨p52,0,283183,283228,283256⟩,⟨p52,1,283181,283228,283262⟩,⟨p52,2,283179,283228,283270⟩,
   ⟨p52,3,283177,283228,283278⟩,⟨p52,4,283175,283228,283286⟩,⟨p52,5,283173,283228,283294⟩,
   ⟨p52,6,283171,283228,283302⟩,⟨p52,7,283215,283228,283309⟩]⟩

-- frontend.bpd.banked_predictors_0.tage.tt_3_1.tage_table_16_ext.Memory
def s55 : Bank := ⟨[("doing_reset",43842),("io_update_mask_0",43869),("io_update_mask_1",43870),("io_update_mask_2",43871),
    ("io_update_mask_3",43872),("_GEN_22",283427),("reset_idx",43843),("_GEN_20",283489),
    ("_GEN_7",283607),("_GEN_8",283583),("_GEN_9",283559),("_GEN_10",283535)],
  [⟨p51,0,283462,283490,283611⟩,⟨p51,1,283460,283490,283617⟩,⟨p51,2,283458,283490,283625⟩,
   ⟨p51,3,283478,283490,283632⟩]⟩

def p53 : Port := ⟨8,1,false,operand% he434,operand% he489,operand% he438,operand% he491,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_3_1.tage_u_16_ext.Memory
def s56 : Bank := ⟨[("doing_reset",43842),("_GEN_38",283648),("clear_u_ctr",43841),("io_update_u_mask_0",43886),
    ("io_update_u_mask_1",43887),("io_update_u_mask_2",43888),("io_update_u_mask_3",43889),("_GEN_39",283649),
    ("reset_idx",43843),("_GEN_20",283489),("_GEN",283750),("_GEN_0",283748),
    ("_GEN_1",283746),("_GEN_2",283744),("_GEN_3",283742),("_GEN_4",283740),
    ("_GEN_5",283738),("_GEN_6",283736)],
  [⟨p53,0,283685,283730,283758⟩,⟨p53,1,283683,283730,283764⟩,⟨p53,2,283681,283730,283772⟩,
   ⟨p53,3,283679,283730,283780⟩,⟨p53,4,283677,283730,283788⟩,⟨p53,5,283675,283730,283796⟩,
   ⟨p53,6,283673,283730,283804⟩,⟨p53,7,283717,283730,283811⟩]⟩

def p54 : Port := ⟨4,13,false,operand% he311,operand% he407,operand% he499,operand% he419,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_4_1.tage_table_32_ext.Memory
def s57 : Bank := ⟨[("doing_reset",43892),("io_update_mask_0",43919),("io_update_mask_1",43920),("io_update_mask_2",43921),
    ("io_update_mask_3",43922),("_GEN_22",283928),("reset_idx",43893),("_GEN_20",284005),
    ("_GEN_7",284130),("_GEN_8",284106),("_GEN_9",284082),("_GEN_10",284058)],
  [⟨p54,0,283970,284006,284134⟩,⟨p54,1,283968,284006,284140⟩,⟨p54,2,283966,284006,284148⟩,
   ⟨p54,3,283986,284006,284155⟩]⟩

def p55 : Port := ⟨8,1,false,operand% he476,operand% he503,operand% he438,operand% he505,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_4_1.tage_u_32_ext.Memory
def s58 : Bank := ⟨[("doing_reset",43892),("_GEN_36",284181),("clear_u_ctr",43891),("io_update_u_mask_0",43936),
    ("io_update_u_mask_1",43937),("io_update_u_mask_2",43938),("io_update_u_mask_3",43939),("_GEN_37",284182),
    ("reset_idx",43893),("_GEN_20",284005),("_GEN",284284),("_GEN_0",284282),
    ("_GEN_1",284280),("_GEN_2",284278),("_GEN_3",284276),("_GEN_4",284274),
    ("_GEN_5",284272),("_GEN_6",284270)],
  [⟨p55,0,284219,284264,284292⟩,⟨p55,1,284217,284264,284298⟩,⟨p55,2,284215,284264,284306⟩,
   ⟨p55,3,284213,284264,284314⟩,⟨p55,4,284211,284264,284322⟩,⟨p55,5,284209,284264,284330⟩,
   ⟨p55,6,284207,284264,284338⟩,⟨p55,7,284251,284264,284345⟩]⟩

-- frontend.bpd.banked_predictors_0.tage.tt_5_1.tage_table_64_ext.Memory
def s59 : Bank := ⟨[("doing_reset",43942),("io_update_mask_0",43969),("io_update_mask_1",43970),("io_update_mask_2",43971),
    ("io_update_mask_3",43972),("_GEN_22",284463),("reset_idx",43943),("_GEN_20",284557),
    ("_GEN_7",284690),("_GEN_8",284666),("_GEN_9",284642),("_GEN_10",284618)],
  [⟨p54,0,284513,284558,284694⟩,⟨p54,1,284511,284558,284700⟩,⟨p54,2,284509,284558,284708⟩,
   ⟨p54,3,284529,284558,284715⟩]⟩

-- frontend.bpd.banked_predictors_0.tage.tt_5_1.tage_u_64_ext.Memory
def s60 : Bank := ⟨[("doing_reset",43942),("_GEN_36",284750),("clear_u_ctr",43941),("io_update_u_mask_0",43986),
    ("io_update_u_mask_1",43987),("io_update_u_mask_2",43988),("io_update_u_mask_3",43989),("_GEN_37",284751),
    ("reset_idx",43943),("_GEN_20",284557),("_GEN",284853),("_GEN_0",284851),
    ("_GEN_1",284849),("_GEN_2",284847),("_GEN_3",284845),("_GEN_4",284843),
    ("_GEN_5",284841),("_GEN_6",284839)],
  [⟨p55,0,284788,284833,284861⟩,⟨p55,1,284786,284833,284867⟩,⟨p55,2,284784,284833,284875⟩,
   ⟨p55,3,284782,284833,284883⟩,⟨p55,4,284780,284833,284891⟩,⟨p55,5,284778,284833,284899⟩,
   ⟨p55,6,284776,284833,284907⟩,⟨p55,7,284820,284833,284914⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_0_ext.Memory
def s61 : Bank := ⟨[("_GEN_47",286382),("_GEN_93",286409),("_GEN_46",286384),("_GEN_45",286442),
    ("_io_f0_pc_14to7_6",286443),("_GEN_41",286534),("_GEN_42",286514),("_GEN_43",286494),
    ("_GEN_44",286474)],
  [⟨p36,0,286418,286444,286538⟩,⟨p36,1,286415,286444,286544⟩,⟨p36,2,286412,286444,286552⟩,
   ⟨p36,3,286434,286444,286559⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_1_ext.Memory
def s62 : Bank := ⟨[("_GEN_40",286576),("_GEN_93",286409),("_GEN_39",286578),("_GEN_45",286442),
    ("_io_f0_pc_14to7_5",286443),("_GEN_35",286534),("_GEN_36",286514),("_GEN_37",286494),
    ("_GEN_38",286474)],
  [⟨p37,0,286588,286611,286615⟩,⟨p37,1,286585,286611,286621⟩,⟨p37,2,286582,286611,286629⟩,
   ⟨p37,3,286604,286611,286636⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_2_ext.Memory
def s63 : Bank := ⟨[("_GEN_34",286653),("_GEN_93",286409),("_GEN_33",286655),("_GEN_45",286442),
    ("_io_f0_pc_14to7_4",286443),("_GEN_29",286534),("_GEN_30",286514),("_GEN_31",286494),
    ("_GEN_32",286474)],
  [⟨p38,0,286665,286688,286692⟩,⟨p38,1,286662,286688,286698⟩,⟨p38,2,286659,286688,286706⟩,
   ⟨p38,3,286681,286688,286713⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_3_ext.Memory
def s64 : Bank := ⟨[("_GEN_28",286730),("_GEN_93",286409),("_GEN_27",286732),("_GEN_45",286442),
    ("_io_f0_pc_14to7_3",286443),("_GEN_23",286534),("_GEN_24",286514),("_GEN_25",286494),
    ("_GEN_26",286474)],
  [⟨p39,0,286742,286765,286769⟩,⟨p39,1,286739,286765,286775⟩,⟨p39,2,286736,286765,286783⟩,
   ⟨p39,3,286758,286765,286790⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_4_ext.Memory
def s65 : Bank := ⟨[("_GEN_22",286807),("_GEN_93",286409),("_GEN_21",286809),("_GEN_45",286442),
    ("_io_f0_pc_14to7_2",286443),("_GEN_17",286534),("_GEN_18",286514),("_GEN_19",286494),
    ("_GEN_20",286474)],
  [⟨p40,0,286819,286842,286846⟩,⟨p40,1,286816,286842,286852⟩,⟨p40,2,286813,286842,286860⟩,
   ⟨p40,3,286835,286842,286867⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_5_ext.Memory
def s66 : Bank := ⟨[("_GEN_16",286884),("_GEN_93",286409),("_GEN_15",286886),("_GEN_45",286442),
    ("_io_f0_pc_14to7_1",286443),("_GEN_11",286534),("_GEN_12",286514),("_GEN_13",286494),
    ("_GEN_14",286474)],
  [⟨p41,0,286896,286919,286923⟩,⟨p41,1,286893,286919,286929⟩,⟨p41,2,286890,286919,286937⟩,
   ⟨p41,3,286912,286919,286944⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_6_ext.Memory
def s67 : Bank := ⟨[("_GEN_10",286961),("_GEN_93",286409),("_GEN_9",286963),("_GEN_45",286442),
    ("_io_f0_pc_14to7_0",286443),("_GEN_5",286534),("_GEN_6",286514),("_GEN_7",286494),
    ("_GEN_8",286474)],
  [⟨p42,0,286973,286996,287000⟩,⟨p42,1,286970,286996,287006⟩,⟨p42,2,286967,286996,287014⟩,
   ⟨p42,3,286989,286996,287021⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_7_ext.Memory
def s68 : Bank := ⟨[("_GEN_4",287038),("_GEN_93",286409),("_GEN_3",287040),("_GEN_45",286442),
    ("_io_f0_pc_14to7",286443),("_GEN",286534),("_GEN_0",286514),("_GEN_1",286494),
    ("_GEN_2",286474)],
  [⟨p43,0,287050,287073,287077⟩,⟨p43,1,287047,287073,287083⟩,⟨p43,2,287044,287073,287091⟩,
   ⟨p43,3,287066,287073,287098⟩]⟩

-- frontend.bpd.banked_predictors_1.btb.btb_data_way_0_ext.Memory
def s69 : Bank := ⟨[("_GEN_67",287322),("_GEN_64",287306),("_GEN_63",287353),("_GEN_14",287370),
    ("_GEN_13",287370),("_GEN_12",287370),("_GEN_11",287370)],
  [⟨p44,0,287328,287353,287372⟩,⟨p44,1,287326,287353,287378⟩,⟨p44,2,287324,287353,287386⟩,
   ⟨p44,3,287344,287353,287393⟩]⟩

-- frontend.bpd.banked_predictors_1.btb.btb_data_way_1_ext.Memory
def s70 : Bank := ⟨[("_GEN_67",287322),("_GEN_71",287406),("_GEN_63",287353),("_GEN_10",287370),
    ("_GEN_9",287370),("_GEN_8",287370),("_GEN_7",287370)],
  [⟨p45,0,287412,287353,287439⟩,⟨p45,1,287410,287353,287445⟩,⟨p45,2,287408,287353,287453⟩,
   ⟨p45,3,287428,287353,287460⟩]⟩

-- frontend.bpd.banked_predictors_1.btb.btb_ebtb_ext.Memory
def s71 : Bank := ⟨[("_GEN_66",287321),("_GEN_69",287368),("s1_update_idx",44453),("s1_update_bits_target",44452)],
  [⟨p46,0,287473,287352,44452⟩]⟩

-- frontend.bpd.banked_predictors_1.btb.btb_meta_way_0_ext.Memory
def s72 : Bank := ⟨[("_GEN_72",287494),("_GEN_64",287306),("_GEN_63",287353),("_GEN_3",287548),
    ("_GEN_4",287543),("_GEN_5",287538),("_GEN_6",287533)],
  [⟨p47,0,287500,287353,287552⟩,⟨p47,1,287498,287353,287558⟩,⟨p47,2,287496,287353,287566⟩,
   ⟨p47,3,287516,287353,287573⟩]⟩

-- frontend.bpd.banked_predictors_1.btb.btb_meta_way_1_ext.Memory
def s73 : Bank := ⟨[("_GEN_72",287494),("_GEN_71",287406),("_GEN_63",287353),("_GEN",287548),
    ("_GEN_0",287543),("_GEN_1",287538),("_GEN_2",287533)],
  [⟨p48,0,287590,287353,287616⟩,⟨p48,1,287588,287353,287622⟩,⟨p48,2,287586,287353,287630⟩,
   ⟨p48,3,287606,287353,287637⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_0_1.tage_table_2_ext.Memory
def s74 : Bank := ⟨[("doing_reset",45008),("io_update_mask_0",45035),("io_update_mask_1",45036),("io_update_mask_2",45037),
    ("io_update_mask_3",45038),("_GEN_22",291581),("reset_idx",45009),("_GEN_20",291644),
    ("_GEN_7",291762),("_GEN_8",291738),("_GEN_9",291714),("_GEN_10",291690)],
  [⟨p49,0,291618,291645,291766⟩,⟨p49,1,291616,291645,291772⟩,⟨p49,2,291614,291645,291780⟩,
   ⟨p49,3,291634,291645,291787⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_0_1.tage_u_2_ext.Memory
def s75 : Bank := ⟨[("doing_reset",45008),("_GEN_38",291802),("clear_u_ctr",45007),("io_update_u_mask_0",45052),
    ("io_update_u_mask_1",45053),("io_update_u_mask_2",45054),("io_update_u_mask_3",45055),("_GEN_39",291803),
    ("reset_idx",45009),("_GEN_20",291644),("_GEN",291905),("_GEN_0",291903),
    ("_GEN_1",291901),("_GEN_2",291899),("_GEN_3",291897),("_GEN_4",291895),
    ("_GEN_5",291893),("_GEN_6",291891)],
  [⟨p50,0,291840,291885,291913⟩,⟨p50,1,291838,291885,291919⟩,⟨p50,2,291836,291885,291927⟩,
   ⟨p50,3,291834,291885,291935⟩,⟨p50,4,291832,291885,291943⟩,⟨p50,5,291830,291885,291951⟩,
   ⟨p50,6,291828,291885,291959⟩,⟨p50,7,291872,291885,291966⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_1_1.tage_table_4_ext.Memory
def s76 : Bank := ⟨[("doing_reset",45058),("io_update_mask_0",45085),("io_update_mask_1",45086),("io_update_mask_2",45087),
    ("io_update_mask_3",45088),("_GEN_22",292250),("reset_idx",45059),("_GEN_20",292311),
    ("_GEN_7",292428),("_GEN_8",292404),("_GEN_9",292380),("_GEN_10",292356)],
  [⟨p49,0,292285,292312,292432⟩,⟨p49,1,292283,292312,292438⟩,⟨p49,2,292281,292312,292446⟩,
   ⟨p49,3,292301,292312,292453⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_1_1.tage_u_4_ext.Memory
def s77 : Bank := ⟨[("doing_reset",45058),("_GEN_38",292468),("clear_u_ctr",45057),("io_update_u_mask_0",45102),
    ("io_update_u_mask_1",45103),("io_update_u_mask_2",45104),("io_update_u_mask_3",45105),("_GEN_39",292469),
    ("reset_idx",45059),("_GEN_20",292311),("_GEN",292571),("_GEN_0",292569),
    ("_GEN_1",292567),("_GEN_2",292565),("_GEN_3",292563),("_GEN_4",292561),
    ("_GEN_5",292559),("_GEN_6",292557)],
  [⟨p50,0,292506,292551,292579⟩,⟨p50,1,292504,292551,292585⟩,⟨p50,2,292502,292551,292593⟩,
   ⟨p50,3,292500,292551,292601⟩,⟨p50,4,292498,292551,292609⟩,⟨p50,5,292496,292551,292617⟩,
   ⟨p50,6,292494,292551,292625⟩,⟨p50,7,292538,292551,292632⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_2_1.tage_table_8_ext.Memory
def s78 : Bank := ⟨[("doing_reset",45108),("io_update_mask_0",45135),("io_update_mask_1",45136),("io_update_mask_2",45137),
    ("io_update_mask_3",45138),("_GEN_22",292751),("reset_idx",45109),("_GEN_20",292809),
    ("_GEN_7",292927),("_GEN_8",292903),("_GEN_9",292879),("_GEN_10",292855)],
  [⟨p51,0,292784,292810,292931⟩,⟨p51,1,292782,292810,292937⟩,⟨p51,2,292780,292810,292945⟩,
   ⟨p51,3,292800,292810,292952⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_2_1.tage_u_8_ext.Memory
def s79 : Bank := ⟨[("doing_reset",45108),("_GEN_36",292968),("clear_u_ctr",45107),("io_update_u_mask_0",45152),
    ("io_update_u_mask_1",45153),("io_update_u_mask_2",45154),("io_update_u_mask_3",45155),("_GEN_37",292969),
    ("reset_idx",45109),("_GEN_20",292809),("_GEN",293070),("_GEN_0",293068),
    ("_GEN_1",293066),("_GEN_2",293064),("_GEN_3",293062),("_GEN_4",293060),
    ("_GEN_5",293058),("_GEN_6",293056)],
  [⟨p52,0,293005,293050,293078⟩,⟨p52,1,293003,293050,293084⟩,⟨p52,2,293001,293050,293092⟩,
   ⟨p52,3,292999,293050,293100⟩,⟨p52,4,292997,293050,293108⟩,⟨p52,5,292995,293050,293116⟩,
   ⟨p52,6,292993,293050,293124⟩,⟨p52,7,293037,293050,293131⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_3_1.tage_table_16_ext.Memory
def s80 : Bank := ⟨[("doing_reset",45158),("io_update_mask_0",45185),("io_update_mask_1",45186),("io_update_mask_2",45187),
    ("io_update_mask_3",45188),("_GEN_22",293249),("reset_idx",45159),("_GEN_20",293311),
    ("_GEN_7",293429),("_GEN_8",293405),("_GEN_9",293381),("_GEN_10",293357)],
  [⟨p51,0,293284,293312,293433⟩,⟨p51,1,293282,293312,293439⟩,⟨p51,2,293280,293312,293447⟩,
   ⟨p51,3,293300,293312,293454⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_3_1.tage_u_16_ext.Memory
def s81 : Bank := ⟨[("doing_reset",45158),("_GEN_38",293470),("clear_u_ctr",45157),("io_update_u_mask_0",45202),
    ("io_update_u_mask_1",45203),("io_update_u_mask_2",45204),("io_update_u_mask_3",45205),("_GEN_39",293471),
    ("reset_idx",45159),("_GEN_20",293311),("_GEN",293572),("_GEN_0",293570),
    ("_GEN_1",293568),("_GEN_2",293566),("_GEN_3",293564),("_GEN_4",293562),
    ("_GEN_5",293560),("_GEN_6",293558)],
  [⟨p53,0,293507,293552,293580⟩,⟨p53,1,293505,293552,293586⟩,⟨p53,2,293503,293552,293594⟩,
   ⟨p53,3,293501,293552,293602⟩,⟨p53,4,293499,293552,293610⟩,⟨p53,5,293497,293552,293618⟩,
   ⟨p53,6,293495,293552,293626⟩,⟨p53,7,293539,293552,293633⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_4_1.tage_table_32_ext.Memory
def s82 : Bank := ⟨[("doing_reset",45208),("io_update_mask_0",45235),("io_update_mask_1",45236),("io_update_mask_2",45237),
    ("io_update_mask_3",45238),("_GEN_22",293750),("reset_idx",45209),("_GEN_20",293827),
    ("_GEN_7",293952),("_GEN_8",293928),("_GEN_9",293904),("_GEN_10",293880)],
  [⟨p54,0,293792,293828,293956⟩,⟨p54,1,293790,293828,293962⟩,⟨p54,2,293788,293828,293970⟩,
   ⟨p54,3,293808,293828,293977⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_4_1.tage_u_32_ext.Memory
def s83 : Bank := ⟨[("doing_reset",45208),("_GEN_36",294003),("clear_u_ctr",45207),("io_update_u_mask_0",45252),
    ("io_update_u_mask_1",45253),("io_update_u_mask_2",45254),("io_update_u_mask_3",45255),("_GEN_37",294004),
    ("reset_idx",45209),("_GEN_20",293827),("_GEN",294106),("_GEN_0",294104),
    ("_GEN_1",294102),("_GEN_2",294100),("_GEN_3",294098),("_GEN_4",294096),
    ("_GEN_5",294094),("_GEN_6",294092)],
  [⟨p55,0,294041,294086,294114⟩,⟨p55,1,294039,294086,294120⟩,⟨p55,2,294037,294086,294128⟩,
   ⟨p55,3,294035,294086,294136⟩,⟨p55,4,294033,294086,294144⟩,⟨p55,5,294031,294086,294152⟩,
   ⟨p55,6,294029,294086,294160⟩,⟨p55,7,294073,294086,294167⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_5_1.tage_table_64_ext.Memory
def s84 : Bank := ⟨[("doing_reset",45258),("io_update_mask_0",45285),("io_update_mask_1",45286),("io_update_mask_2",45287),
    ("io_update_mask_3",45288),("_GEN_22",294285),("reset_idx",45259),("_GEN_20",294379),
    ("_GEN_7",294512),("_GEN_8",294488),("_GEN_9",294464),("_GEN_10",294440)],
  [⟨p54,0,294335,294380,294516⟩,⟨p54,1,294333,294380,294522⟩,⟨p54,2,294331,294380,294530⟩,
   ⟨p54,3,294351,294380,294537⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_5_1.tage_u_64_ext.Memory
def s85 : Bank := ⟨[("doing_reset",45258),("_GEN_36",294572),("clear_u_ctr",45257),("io_update_u_mask_0",45302),
    ("io_update_u_mask_1",45303),("io_update_u_mask_2",45304),("io_update_u_mask_3",45305),("_GEN_37",294573),
    ("reset_idx",45259),("_GEN_20",294379),("_GEN",294675),("_GEN_0",294673),
    ("_GEN_1",294671),("_GEN_2",294669),("_GEN_3",294667),("_GEN_4",294665),
    ("_GEN_5",294663),("_GEN_6",294661)],
  [⟨p55,0,294610,294655,294683⟩,⟨p55,1,294608,294655,294689⟩,⟨p55,2,294606,294655,294697⟩,
   ⟨p55,3,294604,294655,294705⟩,⟨p55,4,294602,294655,294713⟩,⟨p55,5,294600,294655,294721⟩,
   ⟨p55,6,294598,294655,294729⟩,⟨p55,7,294642,294655,294736⟩]⟩

def p56 : Port := ⟨1,421,false,operand% he6,operand% he5,operand% he546,lit 0 0,lit 0 0⟩
-- frontend.f4_btb_corrections.ram_ext.Memory
def s86 : Bank := ⟨[("_GEN_0",304203),("enq_ptr_value",45594),("io_enq_bits_meta_0",303959),("io_enq_bits_meta_1",303957),
    ("io_enq_bits_target",276179),("io_enq_bits_lhist_0",303955),("io_enq_bits_lhist_1",303953),("io_enq_bits_ghist_ras_idx",299436),
    ("io_enq_bits_ghist_new_saw_branch_taken",274177),("io_enq_bits_ghist_new_saw_branch_not_taken",274182),("io_enq_bits_ghist_current_saw_branch_not_taken",274828),("io_enq_bits_ghist_old_history",274107),
    ("io_enq_bits_cfi_is_jalr",274097),("io_enq_bits_cfi_is_jal",274097),("io_enq_bits_cfi_is_br",274097),("io_enq_bits_cfi_mispredicted",274097),
    ("io_enq_bits_cfi_taken",274097),("io_enq_bits_cfi_idx_bits",274140),("io_enq_bits_cfi_idx_valid",274097),("io_enq_bits_br_mask",274058),
    ("io_enq_bits_pc",274099),("io_enq_bits_btb_mispredicts",304222),("io_enq_bits_is_repair_update",274097),("io_enq_bits_is_mispredict_update",274097)],
  [⟨p56,0,304203,45594,304243⟩]⟩

def p57 : Port := ⟨1,72,false,operand% he551,operand% he550,operand% he552,lit 0 0,lit 0 0⟩
-- frontend.ftq.ghist_0_ext.Memory
def s87 : Bank := ⟨[("_GEN_108",307850),("enq_ptr",45959),("_GEN_112",307939)],
  [⟨p57,0,307850,45959,307939⟩]⟩

-- frontend.ftq.ghist_1_ext.Memory
def s88 : Bank := ⟨[("_GEN_108",307850),("enq_ptr",45959),("_GEN_112",307939)],
  [⟨p57,0,307850,45959,307939⟩]⟩

def p58 : Port := ⟨1,240,false,operand% he551,operand% he550,operand% he560,lit 0 0,lit 0 0⟩
-- frontend.ftq.meta_ext.Memory
def s89 : Bank := ⟨[("_GEN_108",307850),("enq_ptr",45959),("io_enq_bits_bpd_meta_0",308347),("io_enq_bits_bpd_meta_1",308346)],
  [⟨p58,0,307850,45959,308348⟩]⟩

def p59 : Port := ⟨8,64,true,operand% he338,operand% he570,operand% he579,operand% he581,operand% he562⟩
-- frontend.icache.dataArrayB0_ext.Memory
def s90 : Bank := ⟨[("_GEN_25",309930),("_GEN_39",309943),("_GEN_9",309936),("_GEN_10",309932),
    ("_GEN_38",310022),("io_req_bits_addr",310023),("_io_req_bits_addr_3",310026),("_auto_master_out_d_bits_data_63to0_6",310034),
    ("_auto_master_out_d_bits_data_63to0_5",310034),("_auto_master_out_d_bits_data_63to0_4",310034),("_auto_master_out_d_bits_data_63to0_3",310034),("_auto_master_out_d_bits_data_63to0_2",310034),
    ("_auto_master_out_d_bits_data_63to0_1",310034),("_auto_master_out_d_bits_data_63to0_0",310034),("_auto_master_out_d_bits_data_63to0",310034)],
  [⟨p59,0,309964,310029,310036⟩,⟨p59,1,309961,310029,310042⟩,⟨p59,2,309958,310029,310050⟩,
   ⟨p59,3,309955,310029,310058⟩,⟨p59,4,309952,310029,310066⟩,⟨p59,5,309949,310029,310074⟩,
   ⟨p59,6,309946,310029,310082⟩,⟨p59,7,309996,310029,310089⟩]⟩

def p60 : Port := ⟨8,64,true,operand% he584,operand% he583,operand% he593,operand% he581,operand% he562⟩
-- frontend.icache.dataArrayB1_ext.Memory
def s91 : Bank := ⟨[("_GEN_25",309930),("_GEN_39",309943),("_GEN_8",309936),("_GEN_10",309932),
    ("_GEN_38",310022),("io_req_bits_addr",310023),("_auto_master_out_d_bits_data_127to64_6",310169),("_auto_master_out_d_bits_data_127to64_5",310169),
    ("_auto_master_out_d_bits_data_127to64_4",310169),("_auto_master_out_d_bits_data_127to64_3",310169),("_auto_master_out_d_bits_data_127to64_2",310169),("_auto_master_out_d_bits_data_127to64_1",310169),
    ("_auto_master_out_d_bits_data_127to64_0",310169),("_auto_master_out_d_bits_data_127to64",310169)],
  [⟨p60,0,310122,310165,310171⟩,⟨p60,1,310119,310165,310177⟩,⟨p60,2,310116,310165,310185⟩,
   ⟨p60,3,310113,310165,310193⟩,⟨p60,4,310110,310165,310201⟩,⟨p60,5,310107,310165,310209⟩,
   ⟨p60,6,310104,310165,310217⟩,⟨p60,7,310154,310165,310224⟩]⟩

def p61 : Port := ⟨8,20,true,operand% he601,operand% he599,operand% he603,operand% he438,operand% he562⟩
-- frontend.icache.tag_array_ext.Memory
def s92 : Bank := ⟨[("_GEN_25",309930),("_GEN",310825),("_GEN_0",310824),("_GEN_1",310822),
    ("_GEN_2",310820),("_GEN_3",310818),("_GEN_4",310816),("_GEN_5",310814),
    ("_GEN_6",310812),("_GEN_7",310807),("_GEN_14",310575),("_refill_paddr_11to6",310007),
    ("_io_req_bits_addr_11to6",310896),("_refill_paddr_31to12",310901)],
  [⟨p61,0,310853,310897,310903⟩,⟨p61,1,310850,310897,310909⟩,⟨p61,2,310847,310897,310917⟩,
   ⟨p61,3,310844,310897,310925⟩,⟨p61,4,310841,310897,310933⟩,⟨p61,5,310838,310897,310941⟩,
   ⟨p61,6,310835,310897,310949⟩,⟨p61,7,310885,310897,310956⟩]⟩

def p62 : Port := ⟨1,64,false,operand% he180,operand% he179,operand% he241,lit 0 0,lit 0 0⟩
-- lsu.retry_queue.ram_ext.Memory
def s93 : Bank := ⟨[("_GEN_8",336716),("enq_ptr_value",51158),("io_enq_bits_data",336760)],
  [⟨p62,0,336716,51158,336760⟩]⟩

def p63 : Port := ⟨1,614,false,operand% he6,operand% he252,operand% he731,lit 0 0,lit 0 0⟩
-- lsu.stq_execute_queue.ram_ext.Memory
def s94 : Bank := ⟨[("_GEN_0",341824),("enq_ptr_value",52416),("io_enq_bits_debug_wb_data",342096),("io_enq_bits_next_ldq_idx",342069),
    ("io_enq_bits_cleared",342042),("io_enq_bits_can_execute",342040),("io_enq_bits_succeeded",342013),("io_enq_bits_committed",341797),
    ("io_enq_bits_data_bits",342011),("io_enq_bits_data_valid",341786),("io_enq_bits_addr_is_virtual",341788),("io_enq_bits_addr_bits",342010),
    ("io_enq_bits_addr_valid",341784),("io_enq_bits_uop_debug_tsrc",342009),("io_enq_bits_uop_debug_fsrc",342008),("io_enq_bits_uop_bp_xcpt_if",342007),
    ("io_enq_bits_uop_bp_debug_if",342005),("io_enq_bits_uop_xcpt_ma_if",342003),("io_enq_bits_uop_xcpt_ae_if",342001),("io_enq_bits_uop_xcpt_pf_if",341999),
    ("io_enq_bits_uop_fp_typ",341997),("io_enq_bits_uop_fp_rm",341996),("io_enq_bits_uop_fp_val",341995),("io_enq_bits_uop_fcn_op",341993),
    ("io_enq_bits_uop_fcn_dw",341992),("io_enq_bits_uop_frs3_en",341990),("io_enq_bits_uop_lrs2_rtype",341988),("io_enq_bits_uop_lrs1_rtype",341987),
    ("io_enq_bits_uop_dst_rtype",341986),("io_enq_bits_uop_lrs3",341985),("io_enq_bits_uop_lrs2",341984),("io_enq_bits_uop_lrs1",341983),
    ("io_enq_bits_uop_ldst",341982),("io_enq_bits_uop_ldst_is_rs1",341981),("io_enq_bits_uop_csr_cmd",341979),("io_enq_bits_uop_flush_on_commit",341978),
    ("io_enq_bits_uop_is_unique",341976),("io_enq_bits_uop_uses_stq",341974),("io_enq_bits_uop_uses_ldq",341972),("io_enq_bits_uop_mem_signed",341970),
    ("io_enq_bits_uop_mem_size",341968),("io_enq_bits_uop_mem_cmd",341967),("io_enq_bits_uop_exc_cause",341966),("io_enq_bits_uop_exception",341791),
    ("io_enq_bits_uop_stale_pdst",341965),("io_enq_bits_uop_ppred_busy",341964),("io_enq_bits_uop_prs3_busy",341962),("io_enq_bits_uop_prs2_busy",341960),
    ("io_enq_bits_uop_prs1_busy",341958),("io_enq_bits_uop_ppred",341956),("io_enq_bits_uop_prs3",341955),("io_enq_bits_uop_prs2",341954),
    ("io_enq_bits_uop_prs1",341953),("io_enq_bits_uop_pdst",341952),("io_enq_bits_uop_rxq_idx",341951),("io_enq_bits_uop_stq_idx",52414),
    ("io_enq_bits_uop_ldq_idx",341950),("io_enq_bits_uop_rob_idx",341949),("io_enq_bits_uop_fp_ctrl_vec",341948),("io_enq_bits_uop_fp_ctrl_wflags",341946),
    ("io_enq_bits_uop_fp_ctrl_sqrt",341944),("io_enq_bits_uop_fp_ctrl_div",341942),("io_enq_bits_uop_fp_ctrl_fma",341940),("io_enq_bits_uop_fp_ctrl_fastpipe",341938),
    ("io_enq_bits_uop_fp_ctrl_toint",341936),("io_enq_bits_uop_fp_ctrl_fromint",341934),("io_enq_bits_uop_fp_ctrl_typeTagOut",341932),("io_enq_bits_uop_fp_ctrl_typeTagIn",341931),
    ("io_enq_bits_uop_fp_ctrl_swap23",341930),("io_enq_bits_uop_fp_ctrl_swap12",341928),("io_enq_bits_uop_fp_ctrl_ren3",341926),("io_enq_bits_uop_fp_ctrl_ren2",341924),
    ("io_enq_bits_uop_fp_ctrl_ren1",341922),("io_enq_bits_uop_fp_ctrl_wen",341920),("io_enq_bits_uop_fp_ctrl_ldst",341918),("io_enq_bits_uop_op2_sel",341916),
    ("io_enq_bits_uop_op1_sel",341915),("io_enq_bits_uop_imm_packed",341914),("io_enq_bits_uop_pimm",341913),("io_enq_bits_uop_imm_sel",341912),
    ("io_enq_bits_uop_imm_rename",341911),("io_enq_bits_uop_taken",341909),("io_enq_bits_uop_pc_lob",341907),("io_enq_bits_uop_edge_inst",341906),
    ("io_enq_bits_uop_ftq_idx",341904),("io_enq_bits_uop_is_mov",341903),("io_enq_bits_uop_is_rocc",341901),("io_enq_bits_uop_is_sys_pc2epc",341899),
    ("io_enq_bits_uop_is_eret",341897),("io_enq_bits_uop_is_amo",341799),("io_enq_bits_uop_is_sfence",341895),("io_enq_bits_uop_is_fencei",341893),
    ("io_enq_bits_uop_is_fence",341794),("io_enq_bits_uop_is_sfb",341891),("io_enq_bits_uop_br_type",341889),("io_enq_bits_uop_br_tag",341888),
    ("io_enq_bits_uop_br_mask",341887),("io_enq_bits_uop_dis_col_sel",341886),("io_enq_bits_uop_iw_p3_bypass_hint",341885),("io_enq_bits_uop_iw_p2_bypass_hint",341883),
    ("io_enq_bits_uop_iw_p1_bypass_hint",341881),("io_enq_bits_uop_iw_p2_speculative_child",341879),("io_enq_bits_uop_iw_p1_speculative_child",341878),("io_enq_bits_uop_iw_issued_partial_dgen",341877),
    ("io_enq_bits_uop_iw_issued_partial_agen",341875),("io_enq_bits_uop_iw_issued",341873),("io_enq_bits_uop_fu_code_0",341871),("io_enq_bits_uop_fu_code_1",341869),
    ("io_enq_bits_uop_fu_code_2",341867),("io_enq_bits_uop_fu_code_3",341865),("io_enq_bits_uop_fu_code_4",341863),("io_enq_bits_uop_fu_code_5",341861),
    ("io_enq_bits_uop_fu_code_6",341859),("io_enq_bits_uop_fu_code_7",341857),("io_enq_bits_uop_fu_code_8",341855),("io_enq_bits_uop_fu_code_9",341853),
    ("io_enq_bits_uop_iq_type_0",341851),("io_enq_bits_uop_iq_type_1",341849),("io_enq_bits_uop_iq_type_2",341847),("io_enq_bits_uop_iq_type_3",341845),
    ("io_enq_bits_uop_debug_pc",341843),("io_enq_bits_uop_is_rvc",341842),("io_enq_bits_uop_debug_inst",341840),("io_enq_bits_uop_inst",341839)],
  [⟨p63,0,341824,52416,342217⟩]⟩

def p64 : Port := ⟨1,45,true,operand% he736,operand% he735,operand% he750,lit 0 0,operand% he737⟩
-- ptw.l2_tlb_ram_ext.Memory
def s95 : Bank := ⟨[("l2_refill",55501),("_GEN_5",354397),("_GEN_1",354487),("_r_req_addr_8to0",317770),
    ("_arb_io_out_bits_bits_addr_8to0",354533),("r_pte_r",55513),("r_pte_w",55518),("r_pte_x",55519),
    ("r_pte_u",55516),("r_pte_a",55509),("r_pte_d",55510),("r_pte_ppn",55512),
    ("r_req_addr",55520)],
  [⟨p64,0,354527,354534,354551⟩]⟩

def group5 := [s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20]
def group21 := [s21,s22,s23,s24,s25,s26,s27,s28,s29,s30]
def group31 := [s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43]
def group44 := [s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55]
def group56 := [s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67]
def group68 := [s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78]
def group79 := [s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89]
def group90 := [s90,s91,s92,s93]
def group94 := [s94]
def group95 := [s95]

def banks :=
  group5 ++ group21 ++ group31 ++ group44 ++ group56 ++ group68 ++ group79 ++ group90 ++ group94 ++ group95

def ports (f : Nat → Nat) := [
  PrivateHW.ports5 f,PrivateHW.ports6 f,PrivateHW.ports7 f,PrivateHW.ports8 f,
  PrivateHW.ports9 f,PrivateHW.ports10 f,PrivateHW.ports11 f,PrivateHW.ports12 f,
  PrivateHW.ports13 f,PrivateHW.ports14 f,PrivateHW.ports15 f,PrivateHW.ports16 f,
  PrivateHW.ports17 f,PrivateHW.ports18 f,PrivateHW.ports19 f,PrivateHW.ports20 f,
  PrivateHW.ports21 f,PrivateHW.ports22 f,PrivateHW.ports23 f,PrivateHW.ports24 f,
  PrivateHW.ports25 f,PrivateHW.ports26 f,PrivateHW.ports27 f,PrivateHW.ports28 f,
  PrivateHW.ports29 f,PrivateHW.ports30 f,PrivateHW.ports31 f,PrivateHW.ports32 f,
  PrivateHW.ports33 f,PrivateHW.ports34 f,PrivateHW.ports35 f,PrivateHW.ports36 f,
  PrivateHW.ports37 f,PrivateHW.ports38 f,PrivateHW.ports39 f,PrivateHW.ports40 f,
  PrivateHW.ports41 f,PrivateHW.ports42 f,PrivateHW.ports43 f,PrivateHW.ports44 f,
  PrivateHW.ports45 f,PrivateHW.ports46 f,PrivateHW.ports47 f,PrivateHW.ports48 f,
  PrivateHW.ports49 f,PrivateHW.ports50 f,PrivateHW.ports51 f,PrivateHW.ports52 f,
  PrivateHW.ports53 f,PrivateHW.ports54 f,PrivateHW.ports55 f,PrivateHW.ports56 f,
  PrivateHW.ports57 f,PrivateHW.ports58 f,PrivateHW.ports59 f,PrivateHW.ports60 f,
  PrivateHW.ports61 f,PrivateHW.ports62 f,PrivateHW.ports63 f,PrivateHW.ports64 f,
  PrivateHW.ports65 f,PrivateHW.ports66 f,PrivateHW.ports67 f,PrivateHW.ports68 f,
  PrivateHW.ports69 f,PrivateHW.ports70 f,PrivateHW.ports71 f,PrivateHW.ports72 f,
  PrivateHW.ports73 f,PrivateHW.ports74 f,PrivateHW.ports75 f,PrivateHW.ports76 f,
  PrivateHW.ports77 f,PrivateHW.ports78 f,PrivateHW.ports79 f,PrivateHW.ports80 f,
  PrivateHW.ports81 f,PrivateHW.ports82 f,PrivateHW.ports83 f,PrivateHW.ports84 f,
  PrivateHW.ports85 f,PrivateHW.ports86 f,PrivateHW.ports87 f,PrivateHW.ports88 f,
  PrivateHW.ports89 f,PrivateHW.ports90 f,PrivateHW.ports91 f,PrivateHW.ports92 f,
  PrivateHW.ports93 f,PrivateHW.ports94 f,PrivateHW.ports95 f]

theorem count : banks.length = 91 ∧ (banks.flatMap Bank.lanes).length = 334 := by decide +kernel

theorem original : banks.map (fun s => s.lanes.map Lane.spec) = inventory true := by rfl

theorem order (f : Nat → Nat) : banks.map (Bank.graph PrivateHW.tile f) = ports f := by rfl

theorem valid5 : group5.all (Bank.check PrivateHW.tile) = true := by decide +kernel
theorem valid21 : group21.all (Bank.check PrivateHW.tile) = true := by decide +kernel
theorem valid31 : group31.all (Bank.check PrivateHW.tile) = true := by decide +kernel
theorem valid44 : group44.all (Bank.check PrivateHW.tile) = true := by decide +kernel
theorem valid56 : group56.all (Bank.check PrivateHW.tile) = true := by decide +kernel
theorem valid68 : group68.all (Bank.check PrivateHW.tile) = true := by decide +kernel
theorem valid79 : group79.all (Bank.check PrivateHW.tile) = true := by decide +kernel
theorem valid90 : group90.all (Bank.check PrivateHW.tile) = true := by decide +kernel
theorem valid94 : group94.all (Bank.check PrivateHW.tile) = true := by decide +kernel
theorem valid95 : group95.all (Bank.check PrivateHW.tile) = true := by decide +kernel
theorem checked : banks.all (Bank.check PrivateHW.tile) = true := by
  simp only [banks,List.all_append,valid5,valid21,valid31,valid44,valid56,valid68,valid79,valid90,valid94,valid95,Bool.and_self]

theorem actual (f : Nat → Nat) : banks.map (Bank.sample PrivateHW.tile f) = ports f := by
  rw [← order]
  apply List.map_congr_left
  intro s hs
  exact sampled PrivateHW.checked f s (List.all_eq_true.mp checked s hs)

end
end CIRCTSSA.Command.HW
