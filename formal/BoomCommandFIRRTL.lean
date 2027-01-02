import BoomCommandTerms

/- Proposed parent net positions and ordered SRAM operand positions.
   Every name resolves once per instance. The source projection, graph
   semantics and concrete command order are independently checked. -/
namespace CIRCTSSA.Command.FIRRTL
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 2048

def p0 : Port := ⟨1,41,false,operand% fe6,operand% fe5,operand% fe33,lit 0 0,lit 0 0⟩
-- buffer_1.nodeIn_b_q.ram_ext.Memory
def s5 : Bank := ⟨[("do_enq",35663),("enq_ptr_value",50),("io_enq_bits_address",35688),("io_enq_bits_source",35687),
    ("io_enq_bits_size",35686),("io_enq_bits_param",35685)],
  [⟨p0,0,35663,50,35691⟩]⟩

def p1 : Port := ⟨1,144,false,operand% fe6,operand% fe5,operand% fe36,lit 0 0,lit 0 0⟩
-- buffer_1.nodeIn_d_q.ram_ext.Memory
def s6 : Bank := ⟨[("do_enq",35778),("enq_ptr_value",54),("io_enq_bits_data",35804),("io_enq_bits_sink",35803),
    ("io_enq_bits_source",35802),("io_enq_bits_size",35801),("io_enq_bits_param",35800),("io_enq_bits_opcode",35799)],
  [⟨p1,0,35778,54,35809⟩]⟩

def p2 : Port := ⟨1,190,false,operand% fe6,operand% fe5,operand% fe39,lit 0 0,lit 0 0⟩
-- buffer_1.nodeOut_a_q.ram_ext.Memory
def s7 : Bank := ⟨[("do_enq",35850),("enq_ptr_value",58),("io_enq_bits_data",36415),("io_enq_bits_mask",36409),
    ("io_enq_bits_address",36252),("io_enq_bits_source",36227),("io_enq_bits_size",36209),("io_enq_bits_param",36201),
    ("io_enq_bits_opcode",35954)],
  [⟨p2,0,35850,58,36423⟩]⟩

def p3 : Port := ⟨1,174,false,operand% fe6,operand% fe5,operand% fe42,lit 0 0,lit 0 0⟩
-- buffer_1.nodeOut_c_q.ram_ext.Memory
def s8 : Bank := ⟨[("do_enq",36465),("enq_ptr_value",62),("io_enq_bits_data",36570),("io_enq_bits_address",36562),
    ("io_enq_bits_source",36555),("io_enq_bits_size",36550),("io_enq_bits_param",36545),("io_enq_bits_opcode",36497)],
  [⟨p3,0,36465,62,36577⟩]⟩

def p4 : Port := ⟨1,4,false,operand% fe6,operand% fe5,operand% fe18,lit 0 0,lit 0 0⟩
-- buffer_1.nodeOut_e_q.ram_ext.Memory
def s9 : Bank := ⟨[("do_enq",36709),("enq_ptr_value",66),("io_enq_bits_sink",36756)],
  [⟨p4,0,36709,66,36756⟩]⟩

def p5 : Port := ⟨1,135,false,operand% fe6,operand% fe5,operand% fe45,lit 0 0,lit 0 0⟩
-- buffer_2.nodeIn_d_q.ram_ext.Memory
def s10 : Bank := ⟨[("do_enq",36773),("enq_ptr_value",70),("io_enq_bits_data",35804),("io_enq_bits_size",35801),
    ("io_enq_bits_opcode",35799)],
  [⟨p5,0,36773,70,36796⟩]⟩

def p6 : Port := ⟨1,188,false,operand% fe6,operand% fe5,operand% fe50,lit 0 0,lit 0 0⟩
-- buffer_2.nodeOut_a_q.ram_ext.Memory
def s11 : Bank := ⟨[("do_enq",36830),("enq_ptr_value",74),("io_enq_bits_address",36854)],
  [⟨p6,0,36830,74,36857⟩]⟩

def p7 : Port := ⟨1,12,false,operand% fe60,operand% fe59,operand% fe63,lit 0 0,lit 0 0⟩
def p8 : Port := ⟨1,12,false,operand% fe66,operand% fe65,operand% fe69,lit 0 0,lit 0 0⟩
def p9 : Port := ⟨1,12,false,operand% fe72,operand% fe71,operand% fe75,lit 0 0,lit 0 0⟩
-- core.bregfile.regfile_ext.Memory
def s12 : Bank := ⟨[("io_write_ports_2_valid",74282),("io_write_ports_2_bits_addr",74314),("io_write_ports_2_bits_data_stq_idx",16046),("io_write_ports_2_bits_data_ldq_idx",16043),
    ("io_write_ports_1_valid",74266),("io_write_ports_1_bits_addr",74320),("io_write_ports_1_bits_data_stq_idx",16037),("io_write_ports_1_bits_data_ldq_idx",16034),
    ("io_write_ports_0_valid",74308),("io_write_ports_0_bits_addr",74327),("io_write_ports_0_bits_data_stq_idx",16055),("io_write_ports_0_bits_data_ldq_idx",16052)],
  [⟨p7,0,74282,74315,74317⟩,⟨p8,0,74266,74321,74323⟩,⟨p9,0,74308,74328,74330⟩]⟩

def p10 : Port := ⟨1,72,false,operand% fe6,operand% fe79,operand% fe83,lit 0 0,lit 0 0⟩
-- core.fp_pipeline.fp_exe_unit_0.queue.ram_ext.Memory
def s13 : Bank := ⟨[("do_enq",93937),("enq_ptr_value",6686),("io_enq_bits_fflags_bits",93966),("io_enq_bits_fflags_valid",6635),
    ("io_enq_bits_data",88735)],
  [⟨p10,0,93937,6686,93969⟩]⟩

def p11 : Port := ⟨1,65,false,operand% fe66,operand% fe64,operand% fe91,lit 0 0,lit 0 0⟩
def p12 : Port := ⟨1,65,false,operand% fe72,operand% fe70,operand% fe92,lit 0 0,lit 0 0⟩
-- core.fp_pipeline.fregfile.rfs_0.rf.regfile_ext.Memory
def s14 : Bank := ⟨[("io_write_ports_1_valid",88711),("io_write_ports_1_bits_addr",6615),("io_write_ports_1_bits_data",88735),("io_write_ports_0_valid",106789),
    ("io_write_ports_0_bits_addr",95132),("io_write_ports_0_bits_data",107102)],
  [⟨p11,0,88711,6615,88735⟩,⟨p12,0,106789,95132,107102⟩]⟩

def p13 : Port := ⟨1,20,false,operand% fe60,operand% fe104,operand% fe105,lit 0 0,lit 0 0⟩
def p14 : Port := ⟨1,20,false,operand% fe66,operand% fe106,operand% fe107,lit 0 0,lit 0 0⟩
def p15 : Port := ⟨1,20,false,operand% fe72,operand% fe108,operand% fe109,lit 0 0,lit 0 0⟩
-- core.immregfile.regfile_ext.Memory
def s15 : Bank := ⟨[("io_write_ports_2_valid",117352),("io_write_ports_2_bits_addr",117373),("io_write_ports_2_bits_data",16040),("io_write_ports_1_valid",117347),
    ("io_write_ports_1_bits_addr",117378),("io_write_ports_1_bits_data",16031),("io_write_ports_0_valid",117367),("io_write_ports_0_bits_addr",117384),
    ("io_write_ports_0_bits_data",16049)],
  [⟨p13,0,117352,117374,16040⟩,⟨p14,0,117347,117379,16031⟩,⟨p15,0,117367,117385,16049⟩]⟩

def p16 : Port := ⟨1,64,false,operand% fe125,operand% fe124,operand% fe126,lit 0 0,lit 0 0⟩
def p17 : Port := ⟨1,64,false,operand% fe129,operand% fe128,operand% fe130,lit 0 0,lit 0 0⟩
def p18 : Port := ⟨1,64,false,operand% fe60,operand% fe131,operand% fe132,lit 0 0,lit 0 0⟩
def p19 : Port := ⟨1,64,false,operand% fe66,operand% fe133,operand% fe134,lit 0 0,lit 0 0⟩
def p20 : Port := ⟨1,64,false,operand% fe72,operand% fe135,operand% fe136,lit 0 0,lit 0 0⟩
-- core.iregfile.rfs_0.rf.regfile_ext.Memory
def s16 : Bank := ⟨[("io_write_ports_4_valid",117982),("io_write_ports_4_bits_addr",118012),("io_write_ports_4_bits_data",41760),("io_write_ports_3_valid",117979),
    ("io_write_ports_3_bits_addr",118018),("io_write_ports_3_bits_data",40747),("io_write_ports_2_valid",117976),("io_write_ports_2_bits_addr",118024),
    ("io_write_ports_2_bits_data",39734),("io_write_ports_1_valid",117973),("io_write_ports_1_bits_addr",118030),("io_write_ports_1_bits_data",118053),
    ("io_write_ports_0_valid",118003),("io_write_ports_0_bits_addr",118058),("io_write_ports_0_bits_data",10324)],
  [⟨p16,0,117982,118013,41760⟩,⟨p17,0,117979,118019,40747⟩,⟨p18,0,117976,118025,39734⟩,
   ⟨p19,0,117973,118031,118053⟩,⟨p20,0,118003,118059,10324⟩]⟩

-- core.iregfile.rfs_1.rf.regfile_ext.Memory
def s17 : Bank := ⟨[("io_write_ports_4_valid",118606),("io_write_ports_4_bits_addr",118012),("io_write_ports_4_bits_data",41760),("io_write_ports_3_valid",118605),
    ("io_write_ports_3_bits_addr",118018),("io_write_ports_3_bits_data",40747),("io_write_ports_2_valid",118604),("io_write_ports_2_bits_addr",118024),
    ("io_write_ports_2_bits_data",39734),("io_write_ports_1_valid",118603),("io_write_ports_1_bits_addr",118030),("io_write_ports_1_bits_data",118053),
    ("io_write_ports_0_valid",118625),("io_write_ports_0_bits_addr",118058),("io_write_ports_0_bits_data",10324)],
  [⟨p16,0,118606,118633,41760⟩,⟨p17,0,118605,118637,40747⟩,⟨p18,0,118604,118641,39734⟩,
   ⟨p19,0,118603,118645,118053⟩,⟨p20,0,118625,118650,10324⟩]⟩

def p21 : Port := ⟨1,1,false,operand% fe72,operand% fe108,operand% fe141,lit 0 0,lit 0 0⟩
-- core.pregfile.regfile_ext.Memory
def s18 : Bank := ⟨[("io_write_ports_0_valid",125578),("io_write_ports_0_bits_addr",125587),("io_write_ports_0_bits_data",125597)],
  [⟨p21,0,125578,125588,125597⟩]⟩

def p22 : Port := ⟨3,30,false,operand% fe2,operand% fe148,operand% fe173,operand% fe174,lit 0 0⟩
-- core.rob.rob_compact_uop_mem_ext.Memory
def s19 : Bank := ⟨[("_GEN_31",137775),("rob_tail",12356),("io_enq_uops_0_stale_pdst",48437),("io_enq_uops_0_pdst",48117),
    ("io_enq_uops_0_ldst",11802),("io_enq_uops_0_dst_rtype",11739),("io_enq_uops_0_uses_stq",11820),("io_enq_uops_0_uses_ldq",11819),
    ("io_enq_uops_0_ftq_idx",11767),("io_enq_uops_0_is_fencei",11788),("io_enq_uops_1_stale_pdst",49209),("io_enq_uops_1_pdst",49020),
    ("io_enq_uops_1_ldst",11614),("io_enq_uops_1_dst_rtype",11551),("io_enq_uops_1_uses_stq",11632),("io_enq_uops_1_uses_ldq",11631),
    ("io_enq_uops_1_ftq_idx",11579),("io_enq_uops_1_is_fencei",11600),("io_enq_uops_2_stale_pdst",50070),("io_enq_uops_2_pdst",49851),
    ("io_enq_uops_2_ldst",11708),("io_enq_uops_2_dst_rtype",11645),("io_enq_uops_2_uses_stq",11726),("io_enq_uops_2_uses_ldq",11725),
    ("io_enq_uops_2_ftq_idx",11673),("io_enq_uops_2_is_fencei",11694)],
  [⟨p22,0,142172,12356,142216⟩,⟨p22,1,142170,12356,142222⟩,⟨p22,2,142184,12356,142229⟩]⟩

def p23 : Port := ⟨1,72,false,operand% fe6,operand% fe177,operand% fe83,lit 0 0,lit 0 0⟩
-- core.unique_exe_unit_0.io_ifpu_resp_queue.ram_ext.Memory
def s20 : Bank := ⟨[("do_enq",160528),("enq_ptr_value",14110),("io_enq_bits_fflags_bits",13880),("io_enq_bits_fflags_valid",14107),
    ("io_enq_bits_data",160559)],
  [⟨p23,0,160528,14110,160563⟩]⟩

def p24 : Port := ⟨2,64,false,operand% fe188,operand% fe184,operand% fe189,operand% fe190,lit 0 0⟩
-- dcache.data.array_0_0_ext.Memory
def s21 : Bank := ⟨[("io_write_bits_wmask",171468),("io_write_bits_way_en",171452),("io_write_valid",171462),("io_write_bits_addr",171500),
    ("io_write_bits_data",171553)],
  [⟨p24,0,171470,171501,171554⟩,⟨p24,1,171478,171501,171559⟩]⟩

def p25 : Port := ⟨2,64,false,operand% fe194,operand% fe184,operand% fe189,operand% fe190,lit 0 0⟩
-- dcache.data.array_1_0_ext.Memory
def s22 : Bank := ⟨[("io_write_bits_wmask",171468),("io_write_bits_way_en",171452),("io_write_valid",171462),("io_write_bits_addr",171500),
    ("io_write_bits_data",171553)],
  [⟨p25,0,171888,171501,171905⟩,⟨p25,1,171896,171501,171910⟩]⟩

def p26 : Port := ⟨2,64,false,operand% fe198,operand% fe184,operand% fe189,operand% fe190,lit 0 0⟩
-- dcache.data.array_2_0_ext.Memory
def s23 : Bank := ⟨[("io_write_bits_wmask",171468),("io_write_bits_way_en",171452),("io_write_valid",171462),("io_write_bits_addr",171500),
    ("io_write_bits_data",171553)],
  [⟨p26,0,171925,171501,171942⟩,⟨p26,1,171933,171501,171947⟩]⟩

def p27 : Port := ⟨2,64,false,operand% fe202,operand% fe184,operand% fe189,operand% fe190,lit 0 0⟩
-- dcache.data.array_3_0_ext.Memory
def s24 : Bank := ⟨[("io_write_bits_wmask",171468),("io_write_bits_way_en",171452),("io_write_valid",171462),("io_write_bits_addr",171500),
    ("io_write_bits_data",171553)],
  [⟨p27,0,171962,171501,171979⟩,⟨p27,1,171970,171501,171984⟩]⟩

def p28 : Port := ⟨2,64,false,operand% fe206,operand% fe184,operand% fe189,operand% fe190,lit 0 0⟩
-- dcache.data.array_4_0_ext.Memory
def s25 : Bank := ⟨[("io_write_bits_wmask",171468),("io_write_bits_way_en",171452),("io_write_valid",171462),("io_write_bits_addr",171500),
    ("io_write_bits_data",171553)],
  [⟨p28,0,171999,171501,172016⟩,⟨p28,1,172007,171501,172021⟩]⟩

def p29 : Port := ⟨2,64,false,operand% fe210,operand% fe184,operand% fe189,operand% fe190,lit 0 0⟩
-- dcache.data.array_5_0_ext.Memory
def s26 : Bank := ⟨[("io_write_bits_wmask",171468),("io_write_bits_way_en",171452),("io_write_valid",171462),("io_write_bits_addr",171500),
    ("io_write_bits_data",171553)],
  [⟨p29,0,172036,171501,172053⟩,⟨p29,1,172044,171501,172058⟩]⟩

def p30 : Port := ⟨2,64,false,operand% fe214,operand% fe184,operand% fe189,operand% fe190,lit 0 0⟩
-- dcache.data.array_6_0_ext.Memory
def s27 : Bank := ⟨[("io_write_bits_wmask",171468),("io_write_bits_way_en",171452),("io_write_valid",171462),("io_write_bits_addr",171500),
    ("io_write_bits_data",171553)],
  [⟨p30,0,172073,171501,172090⟩,⟨p30,1,172081,171501,172095⟩]⟩

def p31 : Port := ⟨2,64,false,operand% fe218,operand% fe184,operand% fe189,operand% fe190,lit 0 0⟩
-- dcache.data.array_7_0_ext.Memory
def s28 : Bank := ⟨[("io_write_bits_wmask",171468),("io_write_bits_way_en",171452),("io_write_valid",171462),("io_write_bits_addr",171500),
    ("io_write_bits_data",171553)],
  [⟨p31,0,172110,171501,172127⟩,⟨p31,1,172118,171501,172132⟩]⟩

def p32 : Port := ⟨8,22,true,operand% fe230,operand% fe228,operand% fe233,operand% fe236,operand% fe220⟩
-- dcache.meta_0.tag_array_ext.Memory
def s29 : Bank := ⟨[("wen",170967),("rst_cnt",16114),("io_write_bits_way_en",172392),("tag_array_MPORT_1_en",172387),
    ("io_write_bits_idx",172464),("io_read_bits_idx",172477),("_wdata_T_tag",172530),("_wdata_T_coh_state",172519)],
  [⟨p32,0,172415,172478,172546⟩,⟨p32,1,172412,172478,172552⟩,⟨p32,2,172409,172478,172560⟩,
   ⟨p32,3,172406,172478,172568⟩,⟨p32,4,172403,172478,172576⟩,⟨p32,5,172400,172478,172584⟩,
   ⟨p32,6,172397,172478,172592⟩,⟨p32,7,172448,172478,172599⟩]⟩

def p33 : Port := ⟨1,118,false,operand% fe6,operand% fe79,operand% fe244,lit 0 0,lit 0 0⟩
-- dcache.mshrs.mshrs_0.rpq.main.ram_ext.Memory
def s30 : Bank := ⟨[("do_enq",174020),("enq_ptr_value",16271),("io_enq_bits_sdq_id",174097),("io_enq_bits_way_en",107279),
    ("io_enq_bits_is_hella",23730),("io_enq_bits_data",23729),("io_enq_bits_addr",23728)],
  [⟨p33,0,174020,16271,174101⟩]⟩

-- dcache.mshrs.mshrs_1.rpq.main.ram_ext.Memory
def s31 : Bank := ⟨[("do_enq",181681),("enq_ptr_value",18088),("io_enq_bits_sdq_id",174097),("io_enq_bits_way_en",107279),
    ("io_enq_bits_is_hella",23730),("io_enq_bits_data",23729),("io_enq_bits_addr",23728)],
  [⟨p33,0,181681,18088,181710⟩]⟩

-- dcache.mshrs.mshrs_2.rpq.main.ram_ext.Memory
def s32 : Bank := ⟨[("do_enq",189260),("enq_ptr_value",19905),("io_enq_bits_sdq_id",174097),("io_enq_bits_way_en",107279),
    ("io_enq_bits_is_hella",23730),("io_enq_bits_data",23729),("io_enq_bits_addr",23728)],
  [⟨p33,0,189260,19905,189289⟩]⟩

-- dcache.mshrs.mshrs_3.rpq.main.ram_ext.Memory
def s33 : Bank := ⟨[("do_enq",196838),("enq_ptr_value",21722),("io_enq_bits_sdq_id",174097),("io_enq_bits_way_en",107279),
    ("io_enq_bits_is_hella",23730),("io_enq_bits_data",23729),("io_enq_bits_addr",23728)],
  [⟨p33,0,196838,21722,196867⟩]⟩

def p34 : Port := ⟨1,65,false,operand% fe6,operand% fe248,operand% fe249,lit 0 0,lit 0 0⟩
-- dcache.mshrs.respq.ram_ext.Memory
def s34 : Bank := ⟨[("do_enq",203966),("enq_ptr_value",23524),("io_enq_bits_is_hella",204170),("io_enq_bits_data",204166)],
  [⟨p34,0,203966,23524,204171⟩]⟩

def p35 : Port := ⟨1,64,false,operand% fe254,operand% fe253,operand% fe255,lit 0 0,lit 0 0⟩
-- dcache.mshrs.sdq_ext.Memory
def s35 : Bank := ⟨[("sdq_enq",204372),("sdq_alloc_id",174097),("io_req_0_bits_data",23729)],
  [⟨p35,0,204372,174097,23729⟩]⟩

def p36 : Port := ⟨4,2,true,operand% fe261,operand% fe259,operand% fe266,operand% fe275,operand% fe220⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_0_ext.Memory
def s36 : Bank := ⟨[("wen",218280),("doing_reset",23953),("s1_update_wmask_0",218303),("s1_update_wmask_1",218299),
    ("s1_update_wmask_2",218294),("s1_update_wmask_3",218289),("bim_col_0_r_en",218282),("widx",218340),
    ("bim_col_0_r_addr",218341),("wdata_0",218423),("wdata_1",218405),("wdata_2",218387),
    ("wdata_3",218369)],
  [⟨p36,0,218316,218342,218427⟩,⟨p36,1,218313,218342,218433⟩,⟨p36,2,218310,218342,218441⟩,
   ⟨p36,3,218332,218342,218448⟩]⟩

def p37 : Port := ⟨4,2,true,operand% fe282,operand% fe280,operand% fe287,operand% fe275,operand% fe277⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_1_ext.Memory
def s37 : Bank := ⟨[("wen_1",218466),("doing_reset",23953),("s1_update_wmask_0",218303),("s1_update_wmask_1",218299),
    ("s1_update_wmask_2",218294),("s1_update_wmask_3",218289),("bim_col_1_r_1_en",218468),("widx_1",218340),
    ("bim_col_1_r_1_addr",218341),("wdata_1_0",218423),("wdata_1_1",218405),("wdata_1_2",218387),
    ("wdata_1_3",218369)],
  [⟨p37,0,218478,218501,218505⟩,⟨p37,1,218475,218501,218511⟩,⟨p37,2,218472,218501,218519⟩,
   ⟨p37,3,218494,218501,218526⟩]⟩

def p38 : Port := ⟨4,2,true,operand% fe295,operand% fe293,operand% fe300,operand% fe275,operand% fe290⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_2_ext.Memory
def s38 : Bank := ⟨[("wen_2",218544),("doing_reset",23953),("s1_update_wmask_0",218303),("s1_update_wmask_1",218299),
    ("s1_update_wmask_2",218294),("s1_update_wmask_3",218289),("bim_col_2_r_2_en",218546),("widx_2",218340),
    ("bim_col_2_r_2_addr",218341),("wdata_2_0",218423),("wdata_2_1",218405),("wdata_2_2",218387),
    ("wdata_2_3",218369)],
  [⟨p38,0,218556,218579,218583⟩,⟨p38,1,218553,218579,218589⟩,⟨p38,2,218550,218579,218597⟩,
   ⟨p38,3,218572,218579,218604⟩]⟩

def p39 : Port := ⟨4,2,true,operand% fe308,operand% fe306,operand% fe313,operand% fe275,operand% fe303⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_3_ext.Memory
def s39 : Bank := ⟨[("wen_3",218622),("doing_reset",23953),("s1_update_wmask_0",218303),("s1_update_wmask_1",218299),
    ("s1_update_wmask_2",218294),("s1_update_wmask_3",218289),("bim_col_3_r_3_en",218624),("widx_3",218340),
    ("bim_col_3_r_3_addr",218341),("wdata_3_0",218423),("wdata_3_1",218405),("wdata_3_2",218387),
    ("wdata_3_3",218369)],
  [⟨p39,0,218634,218657,218661⟩,⟨p39,1,218631,218657,218667⟩,⟨p39,2,218628,218657,218675⟩,
   ⟨p39,3,218650,218657,218682⟩]⟩

def p40 : Port := ⟨4,2,true,operand% fe321,operand% fe319,operand% fe326,operand% fe275,operand% fe316⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_4_ext.Memory
def s40 : Bank := ⟨[("wen_4",218700),("doing_reset",23953),("s1_update_wmask_0",218303),("s1_update_wmask_1",218299),
    ("s1_update_wmask_2",218294),("s1_update_wmask_3",218289),("bim_col_4_r_4_en",218702),("widx_4",218340),
    ("bim_col_4_r_4_addr",218341),("wdata_4_0",218423),("wdata_4_1",218405),("wdata_4_2",218387),
    ("wdata_4_3",218369)],
  [⟨p40,0,218712,218735,218739⟩,⟨p40,1,218709,218735,218745⟩,⟨p40,2,218706,218735,218753⟩,
   ⟨p40,3,218728,218735,218760⟩]⟩

def p41 : Port := ⟨4,2,true,operand% fe334,operand% fe332,operand% fe339,operand% fe275,operand% fe329⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_5_ext.Memory
def s41 : Bank := ⟨[("wen_5",218778),("doing_reset",23953),("s1_update_wmask_0",218303),("s1_update_wmask_1",218299),
    ("s1_update_wmask_2",218294),("s1_update_wmask_3",218289),("bim_col_5_r_5_en",218780),("widx_5",218340),
    ("bim_col_5_r_5_addr",218341),("wdata_5_0",218423),("wdata_5_1",218405),("wdata_5_2",218387),
    ("wdata_5_3",218369)],
  [⟨p41,0,218790,218813,218817⟩,⟨p41,1,218787,218813,218823⟩,⟨p41,2,218784,218813,218831⟩,
   ⟨p41,3,218806,218813,218838⟩]⟩

def p42 : Port := ⟨4,2,true,operand% fe347,operand% fe345,operand% fe352,operand% fe275,operand% fe342⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_6_ext.Memory
def s42 : Bank := ⟨[("wen_6",218856),("doing_reset",23953),("s1_update_wmask_0",218303),("s1_update_wmask_1",218299),
    ("s1_update_wmask_2",218294),("s1_update_wmask_3",218289),("bim_col_6_r_6_en",218858),("widx_6",218340),
    ("bim_col_6_r_6_addr",218341),("wdata_6_0",218423),("wdata_6_1",218405),("wdata_6_2",218387),
    ("wdata_6_3",218369)],
  [⟨p42,0,218868,218891,218895⟩,⟨p42,1,218865,218891,218901⟩,⟨p42,2,218862,218891,218909⟩,
   ⟨p42,3,218884,218891,218916⟩]⟩

def p43 : Port := ⟨4,2,true,operand% fe360,operand% fe358,operand% fe365,operand% fe275,operand% fe355⟩
-- frontend.bpd.banked_predictors_0.bim.bim_col_7_ext.Memory
def s43 : Bank := ⟨[("wen_7",218934),("doing_reset",23953),("s1_update_wmask_0",218303),("s1_update_wmask_1",218299),
    ("s1_update_wmask_2",218294),("s1_update_wmask_3",218289),("bim_col_7_r_7_en",218936),("widx_7",218340),
    ("bim_col_7_r_7_addr",218341),("wdata_7_0",218423),("wdata_7_1",218405),("wdata_7_2",218387),
    ("wdata_7_3",218369)],
  [⟨p43,0,218946,218969,218973⟩,⟨p43,1,218943,218969,218979⟩,⟨p43,2,218940,218969,218987⟩,
   ⟨p43,3,218962,218969,218994⟩]⟩

def p44 : Port := ⟨4,14,false,operand% fe373,operand% fe372,operand% fe374,operand% fe375,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.btb.btb_data_way_0_ext.Memory
def s44 : Bank := ⟨[("_GEN_10",219342),("btb_data_way_0_MPORT_2_en",219327),("btb_data_way_1_MPORT_6_addr",219373),("_GEN_9",219392)],
  [⟨p44,0,219348,219373,219393⟩,⟨p44,1,219346,219373,219399⟩,⟨p44,2,219344,219373,219407⟩,
   ⟨p44,3,219364,219373,219414⟩]⟩

def p45 : Port := ⟨4,14,false,operand% fe378,operand% fe372,operand% fe374,operand% fe375,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.btb.btb_data_way_1_ext.Memory
def s45 : Bank := ⟨[("_GEN_10",219342),("btb_data_way_1_MPORT_6_en",219427),("btb_data_way_1_MPORT_6_addr",219373),("_GEN_9",219392)],
  [⟨p45,0,219433,219373,219460⟩,⟨p45,1,219431,219373,219466⟩,⟨p45,2,219429,219373,219474⟩,
   ⟨p45,3,219449,219373,219481⟩]⟩

def p46 : Port := ⟨1,40,false,operand% fe386,operand% fe382,operand% fe387,lit 0 0,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.btb.btb_ebtb_ext.Memory
def s46 : Bank := ⟨[("s1_update_wbtb_mask",219341),("offset_is_extended",219389),("s1_update_idx",24074),("s1_update_bits_target",24073)],
  [⟨p46,0,219494,219372,24073⟩]⟩

def p47 : Port := ⟨4,30,false,operand% fe373,operand% fe372,operand% fe390,operand% fe391,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.btb.btb_meta_way_0_ext.Memory
def s47 : Bank := ⟨[("_GEN_11",219514),("btb_data_way_0_MPORT_2_en",219327),("btb_data_way_1_MPORT_6_addr",219373),("_GEN_8",219571)],
  [⟨p47,0,219520,219373,219572⟩,⟨p47,1,219518,219373,219578⟩,⟨p47,2,219516,219373,219586⟩,
   ⟨p47,3,219536,219373,219593⟩]⟩

def p48 : Port := ⟨4,30,false,operand% fe378,operand% fe372,operand% fe390,operand% fe391,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.btb.btb_meta_way_1_ext.Memory
def s48 : Bank := ⟨[("_GEN_11",219514),("btb_data_way_1_MPORT_6_en",219427),("btb_data_way_1_MPORT_6_addr",219373),("_GEN_8",219571)],
  [⟨p48,0,219610,219373,219636⟩,⟨p48,1,219608,219373,219642⟩,⟨p48,2,219606,219373,219650⟩,
   ⟨p48,3,219626,219373,219657⟩]⟩

def p49 : Port := ⟨4,11,false,operand% fe406,operand% fe400,operand% fe411,operand% fe415,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_0_1.tage_table_2_ext.Memory
def s49 : Bank := ⟨[("doing_reset",24609),("io_update_mask_0",24636),("io_update_mask_1",24637),("io_update_mask_2",24638),
    ("io_update_mask_3",24639),("_wen_T",227604),("reset_idx",24610),("update_idx",227645),
    ("wdata_0",227756),("wdata_1",227734),("wdata_2",227712),("wdata_3",227690)],
  [⟨p49,0,227618,227646,227760⟩,⟨p49,1,227616,227646,227766⟩,⟨p49,2,227614,227646,227774⟩,
   ⟨p49,3,227634,227646,227781⟩]⟩

def p50 : Port := ⟨8,1,false,operand% fe435,operand% fe426,operand% fe444,operand% fe455,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_0_1.tage_u_2_ext.Memory
def s50 : Bank := ⟨[("doing_reset",24609),("doing_clear_u",227798),("clear_u_ctr",24608),("io_update_u_mask_0",24653),
    ("io_update_u_mask_1",24654),("io_update_u_mask_2",24655),("io_update_u_mask_3",24656),("_wdata_T_4",227799),
    ("reset_idx",24610),("_GEN",227644),("io_update_pc",24644),("wdata_1_0",227901),
    ("wdata_1_1",227899),("wdata_1_2",227897),("wdata_1_3",227895),("wdata_1_4",227893),
    ("wdata_1_5",227891),("wdata_1_6",227889),("wdata_1_7",227887)],
  [⟨p50,0,227836,227881,227909⟩,⟨p50,1,227834,227881,227915⟩,⟨p50,2,227832,227881,227923⟩,
   ⟨p50,3,227830,227881,227931⟩,⟨p50,4,227828,227881,227939⟩,⟨p50,5,227826,227881,227947⟩,
   ⟨p50,6,227824,227881,227955⟩,⟨p50,7,227868,227881,227962⟩]⟩

-- frontend.bpd.banked_predictors_0.tage.tt_1_1.tage_table_4_ext.Memory
def s51 : Bank := ⟨[("doing_reset",24658),("io_update_mask_0",24685),("io_update_mask_1",24686),("io_update_mask_2",24687),
    ("io_update_mask_3",24688),("_wen_T",228326),("reset_idx",24659),("update_idx",228367),
    ("wdata_0",228478),("wdata_1",228456),("wdata_2",228434),("wdata_3",228412)],
  [⟨p49,0,228340,228368,228482⟩,⟨p49,1,228338,228368,228488⟩,⟨p49,2,228336,228368,228496⟩,
   ⟨p49,3,228356,228368,228503⟩]⟩

def p51 : Port := ⟨8,1,false,operand% fe435,operand% fe464,operand% fe444,operand% fe455,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_1_1.tage_u_4_ext.Memory
def s52 : Bank := ⟨[("doing_reset",24658),("doing_clear_u",228520),("clear_u_ctr",24657),("io_update_u_mask_0",24702),
    ("io_update_u_mask_1",24703),("io_update_u_mask_2",24704),("io_update_u_mask_3",24705),("_wdata_T_4",228521),
    ("reset_idx",24659),("_GEN",228366),("io_update_pc",24693),("wdata_1_0",228623),
    ("wdata_1_1",228621),("wdata_1_2",228619),("wdata_1_3",228617),("wdata_1_4",228615),
    ("wdata_1_5",228613),("wdata_1_6",228611),("wdata_1_7",228609)],
  [⟨p51,0,228558,228603,228631⟩,⟨p51,1,228556,228603,228637⟩,⟨p51,2,228554,228603,228645⟩,
   ⟨p51,3,228552,228603,228653⟩,⟨p51,4,228550,228603,228661⟩,⟨p51,5,228548,228603,228669⟩,
   ⟨p51,6,228546,228603,228677⟩,⟨p51,7,228590,228603,228684⟩]⟩

def p52 : Port := ⟨4,12,false,operand% fe406,operand% fe470,operand% fe475,operand% fe415,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_2_1.tage_table_8_ext.Memory
def s53 : Bank := ⟨[("doing_reset",24707),("io_update_mask_0",24734),("io_update_mask_1",24735),("io_update_mask_2",24736),
    ("io_update_mask_3",24737),("_wen_T",228880),("reset_idx",24708),("update_idx",228919),
    ("wdata_0",229024),("wdata_1",229003),("wdata_2",228982),("wdata_3",228961)],
  [⟨p52,0,228894,228920,229028⟩,⟨p52,1,228892,228920,229034⟩,⟨p52,2,228890,228920,229042⟩,
   ⟨p52,3,228910,228920,229049⟩]⟩

def p53 : Port := ⟨8,1,false,operand% fe435,operand% fe481,operand% fe444,operand% fe487,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_2_1.tage_u_8_ext.Memory
def s54 : Bank := ⟨[("doing_reset",24707),("doing_clear_u",229065),("clear_u_ctr",24706),("io_update_u_mask_0",24751),
    ("io_update_u_mask_1",24752),("io_update_u_mask_2",24753),("io_update_u_mask_3",24754),("_wdata_T_4",229066),
    ("reset_idx",24708),("update_idx",228919),("wdata_1_0",229167),("wdata_1_1",229165),
    ("wdata_1_2",229163),("wdata_1_3",229161),("wdata_1_4",229159),("wdata_1_5",229157),
    ("wdata_1_6",229155),("wdata_1_7",229153)],
  [⟨p53,0,229102,229147,229175⟩,⟨p53,1,229100,229147,229181⟩,⟨p53,2,229098,229147,229189⟩,
   ⟨p53,3,229096,229147,229197⟩,⟨p53,4,229094,229147,229205⟩,⟨p53,5,229092,229147,229213⟩,
   ⟨p53,6,229090,229147,229221⟩,⟨p53,7,229134,229147,229228⟩]⟩

-- frontend.bpd.banked_predictors_0.tage.tt_3_1.tage_table_16_ext.Memory
def s55 : Bank := ⟨[("doing_reset",24756),("io_update_mask_0",24783),("io_update_mask_1",24784),("io_update_mask_2",24785),
    ("io_update_mask_3",24786),("_wen_T",229425),("reset_idx",24757),("update_idx",229466),
    ("wdata_0",229572),("wdata_1",229551),("wdata_2",229530),("wdata_3",229509)],
  [⟨p52,0,229439,229467,229576⟩,⟨p52,1,229437,229467,229582⟩,⟨p52,2,229435,229467,229590⟩,
   ⟨p52,3,229455,229467,229597⟩]⟩

-- frontend.bpd.banked_predictors_0.tage.tt_3_1.tage_u_16_ext.Memory
def s56 : Bank := ⟨[("doing_reset",24756),("doing_clear_u",229614),("clear_u_ctr",24755),("io_update_u_mask_0",24800),
    ("io_update_u_mask_1",24801),("io_update_u_mask_2",24802),("io_update_u_mask_3",24803),("_wdata_T_4",229615),
    ("reset_idx",24757),("update_idx",229466),("wdata_1_0",229716),("wdata_1_1",229714),
    ("wdata_1_2",229712),("wdata_1_3",229710),("wdata_1_4",229708),("wdata_1_5",229706),
    ("wdata_1_6",229704),("wdata_1_7",229702)],
  [⟨p53,0,229651,229696,229724⟩,⟨p53,1,229649,229696,229730⟩,⟨p53,2,229647,229696,229738⟩,
   ⟨p53,3,229645,229696,229746⟩,⟨p53,4,229643,229696,229754⟩,⟨p53,5,229641,229696,229762⟩,
   ⟨p53,6,229639,229696,229770⟩,⟨p53,7,229683,229696,229777⟩]⟩

def p54 : Port := ⟨4,13,false,operand% fe406,operand% fe400,operand% fe498,operand% fe415,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_4_1.tage_table_32_ext.Memory
def s57 : Bank := ⟨[("doing_reset",24805),("io_update_mask_0",24832),("io_update_mask_1",24833),("io_update_mask_2",24834),
    ("io_update_mask_3",24835),("_wen_T",229981),("reset_idx",24806),("update_idx",230031),
    ("wdata_0",230146),("wdata_1",230125),("wdata_2",230104),("wdata_3",230083)],
  [⟨p54,0,229995,230032,230150⟩,⟨p54,1,229993,230032,230156⟩,⟨p54,2,229991,230032,230164⟩,
   ⟨p54,3,230011,230032,230171⟩]⟩

def p55 : Port := ⟨8,1,false,operand% fe435,operand% fe502,operand% fe444,operand% fe455,lit 0 0⟩
-- frontend.bpd.banked_predictors_0.tage.tt_4_1.tage_u_32_ext.Memory
def s58 : Bank := ⟨[("doing_reset",24805),("doing_clear_u",230199),("clear_u_ctr",24804),("io_update_u_mask_0",24849),
    ("io_update_u_mask_1",24850),("io_update_u_mask_2",24851),("io_update_u_mask_3",24852),("_wdata_T_4",230200),
    ("reset_idx",24806),("update_idx",230031),("wdata_1_0",230302),("wdata_1_1",230300),
    ("wdata_1_2",230298),("wdata_1_3",230296),("wdata_1_4",230294),("wdata_1_5",230292),
    ("wdata_1_6",230290),("wdata_1_7",230288)],
  [⟨p55,0,230237,230282,230310⟩,⟨p55,1,230235,230282,230316⟩,⟨p55,2,230233,230282,230324⟩,
   ⟨p55,3,230231,230282,230332⟩,⟨p55,4,230229,230282,230340⟩,⟨p55,5,230227,230282,230348⟩,
   ⟨p55,6,230225,230282,230356⟩,⟨p55,7,230269,230282,230363⟩]⟩

-- frontend.bpd.banked_predictors_0.tage.tt_5_1.tage_table_64_ext.Memory
def s59 : Bank := ⟨[("doing_reset",24854),("io_update_mask_0",24881),("io_update_mask_1",24882),("io_update_mask_2",24883),
    ("io_update_mask_3",24884),("_wen_T",230576),("reset_idx",24855),("update_idx",230636),
    ("wdata_0",230758),("wdata_1",230737),("wdata_2",230716),("wdata_3",230695)],
  [⟨p54,0,230590,230637,230762⟩,⟨p54,1,230588,230637,230768⟩,⟨p54,2,230586,230637,230776⟩,
   ⟨p54,3,230606,230637,230783⟩]⟩

-- frontend.bpd.banked_predictors_0.tage.tt_5_1.tage_u_64_ext.Memory
def s60 : Bank := ⟨[("doing_reset",24854),("doing_clear_u",230820),("clear_u_ctr",24853),("io_update_u_mask_0",24898),
    ("io_update_u_mask_1",24899),("io_update_u_mask_2",24900),("io_update_u_mask_3",24901),("_wdata_T_4",230821),
    ("reset_idx",24855),("update_idx",230636),("wdata_1_0",230923),("wdata_1_1",230921),
    ("wdata_1_2",230919),("wdata_1_3",230917),("wdata_1_4",230915),("wdata_1_5",230913),
    ("wdata_1_6",230911),("wdata_1_7",230909)],
  [⟨p55,0,230858,230903,230931⟩,⟨p55,1,230856,230903,230937⟩,⟨p55,2,230854,230903,230945⟩,
   ⟨p55,3,230852,230903,230953⟩,⟨p55,4,230850,230903,230961⟩,⟨p55,5,230848,230903,230969⟩,
   ⟨p55,6,230846,230903,230977⟩,⟨p55,7,230890,230903,230984⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_0_ext.Memory
def s61 : Bank := ⟨[("wen",233110),("doing_reset",25225),("s1_update_wmask_0",233133),("s1_update_wmask_1",233129),
    ("s1_update_wmask_2",233124),("s1_update_wmask_3",233119),("bim_col_0_r_en",233112),("widx",233170),
    ("bim_col_0_r_addr",233171),("wdata_0",233253),("wdata_1",233235),("wdata_2",233217),
    ("wdata_3",233199)],
  [⟨p36,0,233146,233172,233257⟩,⟨p36,1,233143,233172,233263⟩,⟨p36,2,233140,233172,233271⟩,
   ⟨p36,3,233162,233172,233278⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_1_ext.Memory
def s62 : Bank := ⟨[("wen_1",233296),("doing_reset",25225),("s1_update_wmask_0",233133),("s1_update_wmask_1",233129),
    ("s1_update_wmask_2",233124),("s1_update_wmask_3",233119),("bim_col_1_r_1_en",233298),("widx_1",233170),
    ("bim_col_1_r_1_addr",233171),("wdata_1_0",233253),("wdata_1_1",233235),("wdata_1_2",233217),
    ("wdata_1_3",233199)],
  [⟨p37,0,233308,233331,233335⟩,⟨p37,1,233305,233331,233341⟩,⟨p37,2,233302,233331,233349⟩,
   ⟨p37,3,233324,233331,233356⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_2_ext.Memory
def s63 : Bank := ⟨[("wen_2",233374),("doing_reset",25225),("s1_update_wmask_0",233133),("s1_update_wmask_1",233129),
    ("s1_update_wmask_2",233124),("s1_update_wmask_3",233119),("bim_col_2_r_2_en",233376),("widx_2",233170),
    ("bim_col_2_r_2_addr",233171),("wdata_2_0",233253),("wdata_2_1",233235),("wdata_2_2",233217),
    ("wdata_2_3",233199)],
  [⟨p38,0,233386,233409,233413⟩,⟨p38,1,233383,233409,233419⟩,⟨p38,2,233380,233409,233427⟩,
   ⟨p38,3,233402,233409,233434⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_3_ext.Memory
def s64 : Bank := ⟨[("wen_3",233452),("doing_reset",25225),("s1_update_wmask_0",233133),("s1_update_wmask_1",233129),
    ("s1_update_wmask_2",233124),("s1_update_wmask_3",233119),("bim_col_3_r_3_en",233454),("widx_3",233170),
    ("bim_col_3_r_3_addr",233171),("wdata_3_0",233253),("wdata_3_1",233235),("wdata_3_2",233217),
    ("wdata_3_3",233199)],
  [⟨p39,0,233464,233487,233491⟩,⟨p39,1,233461,233487,233497⟩,⟨p39,2,233458,233487,233505⟩,
   ⟨p39,3,233480,233487,233512⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_4_ext.Memory
def s65 : Bank := ⟨[("wen_4",233530),("doing_reset",25225),("s1_update_wmask_0",233133),("s1_update_wmask_1",233129),
    ("s1_update_wmask_2",233124),("s1_update_wmask_3",233119),("bim_col_4_r_4_en",233532),("widx_4",233170),
    ("bim_col_4_r_4_addr",233171),("wdata_4_0",233253),("wdata_4_1",233235),("wdata_4_2",233217),
    ("wdata_4_3",233199)],
  [⟨p40,0,233542,233565,233569⟩,⟨p40,1,233539,233565,233575⟩,⟨p40,2,233536,233565,233583⟩,
   ⟨p40,3,233558,233565,233590⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_5_ext.Memory
def s66 : Bank := ⟨[("wen_5",233608),("doing_reset",25225),("s1_update_wmask_0",233133),("s1_update_wmask_1",233129),
    ("s1_update_wmask_2",233124),("s1_update_wmask_3",233119),("bim_col_5_r_5_en",233610),("widx_5",233170),
    ("bim_col_5_r_5_addr",233171),("wdata_5_0",233253),("wdata_5_1",233235),("wdata_5_2",233217),
    ("wdata_5_3",233199)],
  [⟨p41,0,233620,233643,233647⟩,⟨p41,1,233617,233643,233653⟩,⟨p41,2,233614,233643,233661⟩,
   ⟨p41,3,233636,233643,233668⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_6_ext.Memory
def s67 : Bank := ⟨[("wen_6",233686),("doing_reset",25225),("s1_update_wmask_0",233133),("s1_update_wmask_1",233129),
    ("s1_update_wmask_2",233124),("s1_update_wmask_3",233119),("bim_col_6_r_6_en",233688),("widx_6",233170),
    ("bim_col_6_r_6_addr",233171),("wdata_6_0",233253),("wdata_6_1",233235),("wdata_6_2",233217),
    ("wdata_6_3",233199)],
  [⟨p42,0,233698,233721,233725⟩,⟨p42,1,233695,233721,233731⟩,⟨p42,2,233692,233721,233739⟩,
   ⟨p42,3,233714,233721,233746⟩]⟩

-- frontend.bpd.banked_predictors_1.bim.bim_col_7_ext.Memory
def s68 : Bank := ⟨[("wen_7",233764),("doing_reset",25225),("s1_update_wmask_0",233133),("s1_update_wmask_1",233129),
    ("s1_update_wmask_2",233124),("s1_update_wmask_3",233119),("bim_col_7_r_7_en",233766),("widx_7",233170),
    ("bim_col_7_r_7_addr",233171),("wdata_7_0",233253),("wdata_7_1",233235),("wdata_7_2",233217),
    ("wdata_7_3",233199)],
  [⟨p43,0,233776,233799,233803⟩,⟨p43,1,233773,233799,233809⟩,⟨p43,2,233770,233799,233817⟩,
   ⟨p43,3,233792,233799,233824⟩]⟩

-- frontend.bpd.banked_predictors_1.btb.btb_data_way_0_ext.Memory
def s69 : Bank := ⟨[("_GEN_10",234057),("btb_data_way_0_MPORT_2_en",234042),("btb_data_way_1_MPORT_6_addr",234088),("_GEN_9",234107)],
  [⟨p44,0,234063,234088,234108⟩,⟨p44,1,234061,234088,234114⟩,⟨p44,2,234059,234088,234122⟩,
   ⟨p44,3,234079,234088,234129⟩]⟩

-- frontend.bpd.banked_predictors_1.btb.btb_data_way_1_ext.Memory
def s70 : Bank := ⟨[("_GEN_10",234057),("btb_data_way_1_MPORT_6_en",234142),("btb_data_way_1_MPORT_6_addr",234088),("_GEN_9",234107)],
  [⟨p45,0,234148,234088,234175⟩,⟨p45,1,234146,234088,234181⟩,⟨p45,2,234144,234088,234189⟩,
   ⟨p45,3,234164,234088,234196⟩]⟩

-- frontend.bpd.banked_predictors_1.btb.btb_ebtb_ext.Memory
def s71 : Bank := ⟨[("s1_update_wbtb_mask",234056),("offset_is_extended",234104),("s1_update_idx",25346),("s1_update_bits_target",25345)],
  [⟨p46,0,234209,234087,25345⟩]⟩

-- frontend.bpd.banked_predictors_1.btb.btb_meta_way_0_ext.Memory
def s72 : Bank := ⟨[("_GEN_11",234229),("btb_data_way_0_MPORT_2_en",234042),("btb_data_way_1_MPORT_6_addr",234088),("_GEN_8",234286)],
  [⟨p47,0,234235,234088,234287⟩,⟨p47,1,234233,234088,234293⟩,⟨p47,2,234231,234088,234301⟩,
   ⟨p47,3,234251,234088,234308⟩]⟩

-- frontend.bpd.banked_predictors_1.btb.btb_meta_way_1_ext.Memory
def s73 : Bank := ⟨[("_GEN_11",234229),("btb_data_way_1_MPORT_6_en",234142),("btb_data_way_1_MPORT_6_addr",234088),("_GEN_8",234286)],
  [⟨p48,0,234325,234088,234351⟩,⟨p48,1,234323,234088,234357⟩,⟨p48,2,234321,234088,234365⟩,
   ⟨p48,3,234341,234088,234372⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_0_1.tage_table_2_ext.Memory
def s74 : Bank := ⟨[("doing_reset",25881),("io_update_mask_0",25908),("io_update_mask_1",25909),("io_update_mask_2",25910),
    ("io_update_mask_3",25911),("_wen_T",242285),("reset_idx",25882),("update_idx",242326),
    ("wdata_0",242437),("wdata_1",242415),("wdata_2",242393),("wdata_3",242371)],
  [⟨p49,0,242299,242327,242441⟩,⟨p49,1,242297,242327,242447⟩,⟨p49,2,242295,242327,242455⟩,
   ⟨p49,3,242315,242327,242462⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_0_1.tage_u_2_ext.Memory
def s75 : Bank := ⟨[("doing_reset",25881),("doing_clear_u",242479),("clear_u_ctr",25880),("io_update_u_mask_0",25925),
    ("io_update_u_mask_1",25926),("io_update_u_mask_2",25927),("io_update_u_mask_3",25928),("_wdata_T_4",242480),
    ("reset_idx",25882),("_GEN",242325),("io_update_pc",25916),("wdata_1_0",242582),
    ("wdata_1_1",242580),("wdata_1_2",242578),("wdata_1_3",242576),("wdata_1_4",242574),
    ("wdata_1_5",242572),("wdata_1_6",242570),("wdata_1_7",242568)],
  [⟨p50,0,242517,242562,242590⟩,⟨p50,1,242515,242562,242596⟩,⟨p50,2,242513,242562,242604⟩,
   ⟨p50,3,242511,242562,242612⟩,⟨p50,4,242509,242562,242620⟩,⟨p50,5,242507,242562,242628⟩,
   ⟨p50,6,242505,242562,242636⟩,⟨p50,7,242549,242562,242643⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_1_1.tage_table_4_ext.Memory
def s76 : Bank := ⟨[("doing_reset",25930),("io_update_mask_0",25957),("io_update_mask_1",25958),("io_update_mask_2",25959),
    ("io_update_mask_3",25960),("_wen_T",243007),("reset_idx",25931),("update_idx",243048),
    ("wdata_0",243159),("wdata_1",243137),("wdata_2",243115),("wdata_3",243093)],
  [⟨p49,0,243021,243049,243163⟩,⟨p49,1,243019,243049,243169⟩,⟨p49,2,243017,243049,243177⟩,
   ⟨p49,3,243037,243049,243184⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_1_1.tage_u_4_ext.Memory
def s77 : Bank := ⟨[("doing_reset",25930),("doing_clear_u",243201),("clear_u_ctr",25929),("io_update_u_mask_0",25974),
    ("io_update_u_mask_1",25975),("io_update_u_mask_2",25976),("io_update_u_mask_3",25977),("_wdata_T_4",243202),
    ("reset_idx",25931),("_GEN",243047),("io_update_pc",25965),("wdata_1_0",243304),
    ("wdata_1_1",243302),("wdata_1_2",243300),("wdata_1_3",243298),("wdata_1_4",243296),
    ("wdata_1_5",243294),("wdata_1_6",243292),("wdata_1_7",243290)],
  [⟨p51,0,243239,243284,243312⟩,⟨p51,1,243237,243284,243318⟩,⟨p51,2,243235,243284,243326⟩,
   ⟨p51,3,243233,243284,243334⟩,⟨p51,4,243231,243284,243342⟩,⟨p51,5,243229,243284,243350⟩,
   ⟨p51,6,243227,243284,243358⟩,⟨p51,7,243271,243284,243365⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_2_1.tage_table_8_ext.Memory
def s78 : Bank := ⟨[("doing_reset",25979),("io_update_mask_0",26006),("io_update_mask_1",26007),("io_update_mask_2",26008),
    ("io_update_mask_3",26009),("_wen_T",243561),("reset_idx",25980),("update_idx",243600),
    ("wdata_0",243705),("wdata_1",243684),("wdata_2",243663),("wdata_3",243642)],
  [⟨p52,0,243575,243601,243709⟩,⟨p52,1,243573,243601,243715⟩,⟨p52,2,243571,243601,243723⟩,
   ⟨p52,3,243591,243601,243730⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_2_1.tage_u_8_ext.Memory
def s79 : Bank := ⟨[("doing_reset",25979),("doing_clear_u",243746),("clear_u_ctr",25978),("io_update_u_mask_0",26023),
    ("io_update_u_mask_1",26024),("io_update_u_mask_2",26025),("io_update_u_mask_3",26026),("_wdata_T_4",243747),
    ("reset_idx",25980),("update_idx",243600),("wdata_1_0",243848),("wdata_1_1",243846),
    ("wdata_1_2",243844),("wdata_1_3",243842),("wdata_1_4",243840),("wdata_1_5",243838),
    ("wdata_1_6",243836),("wdata_1_7",243834)],
  [⟨p53,0,243783,243828,243856⟩,⟨p53,1,243781,243828,243862⟩,⟨p53,2,243779,243828,243870⟩,
   ⟨p53,3,243777,243828,243878⟩,⟨p53,4,243775,243828,243886⟩,⟨p53,5,243773,243828,243894⟩,
   ⟨p53,6,243771,243828,243902⟩,⟨p53,7,243815,243828,243909⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_3_1.tage_table_16_ext.Memory
def s80 : Bank := ⟨[("doing_reset",26028),("io_update_mask_0",26055),("io_update_mask_1",26056),("io_update_mask_2",26057),
    ("io_update_mask_3",26058),("_wen_T",244106),("reset_idx",26029),("update_idx",244147),
    ("wdata_0",244253),("wdata_1",244232),("wdata_2",244211),("wdata_3",244190)],
  [⟨p52,0,244120,244148,244257⟩,⟨p52,1,244118,244148,244263⟩,⟨p52,2,244116,244148,244271⟩,
   ⟨p52,3,244136,244148,244278⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_3_1.tage_u_16_ext.Memory
def s81 : Bank := ⟨[("doing_reset",26028),("doing_clear_u",244295),("clear_u_ctr",26027),("io_update_u_mask_0",26072),
    ("io_update_u_mask_1",26073),("io_update_u_mask_2",26074),("io_update_u_mask_3",26075),("_wdata_T_4",244296),
    ("reset_idx",26029),("update_idx",244147),("wdata_1_0",244397),("wdata_1_1",244395),
    ("wdata_1_2",244393),("wdata_1_3",244391),("wdata_1_4",244389),("wdata_1_5",244387),
    ("wdata_1_6",244385),("wdata_1_7",244383)],
  [⟨p53,0,244332,244377,244405⟩,⟨p53,1,244330,244377,244411⟩,⟨p53,2,244328,244377,244419⟩,
   ⟨p53,3,244326,244377,244427⟩,⟨p53,4,244324,244377,244435⟩,⟨p53,5,244322,244377,244443⟩,
   ⟨p53,6,244320,244377,244451⟩,⟨p53,7,244364,244377,244458⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_4_1.tage_table_32_ext.Memory
def s82 : Bank := ⟨[("doing_reset",26077),("io_update_mask_0",26104),("io_update_mask_1",26105),("io_update_mask_2",26106),
    ("io_update_mask_3",26107),("_wen_T",244662),("reset_idx",26078),("update_idx",244712),
    ("wdata_0",244827),("wdata_1",244806),("wdata_2",244785),("wdata_3",244764)],
  [⟨p54,0,244676,244713,244831⟩,⟨p54,1,244674,244713,244837⟩,⟨p54,2,244672,244713,244845⟩,
   ⟨p54,3,244692,244713,244852⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_4_1.tage_u_32_ext.Memory
def s83 : Bank := ⟨[("doing_reset",26077),("doing_clear_u",244880),("clear_u_ctr",26076),("io_update_u_mask_0",26121),
    ("io_update_u_mask_1",26122),("io_update_u_mask_2",26123),("io_update_u_mask_3",26124),("_wdata_T_4",244881),
    ("reset_idx",26078),("update_idx",244712),("wdata_1_0",244983),("wdata_1_1",244981),
    ("wdata_1_2",244979),("wdata_1_3",244977),("wdata_1_4",244975),("wdata_1_5",244973),
    ("wdata_1_6",244971),("wdata_1_7",244969)],
  [⟨p55,0,244918,244963,244991⟩,⟨p55,1,244916,244963,244997⟩,⟨p55,2,244914,244963,245005⟩,
   ⟨p55,3,244912,244963,245013⟩,⟨p55,4,244910,244963,245021⟩,⟨p55,5,244908,244963,245029⟩,
   ⟨p55,6,244906,244963,245037⟩,⟨p55,7,244950,244963,245044⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_5_1.tage_table_64_ext.Memory
def s84 : Bank := ⟨[("doing_reset",26126),("io_update_mask_0",26153),("io_update_mask_1",26154),("io_update_mask_2",26155),
    ("io_update_mask_3",26156),("_wen_T",245257),("reset_idx",26127),("update_idx",245317),
    ("wdata_0",245439),("wdata_1",245418),("wdata_2",245397),("wdata_3",245376)],
  [⟨p54,0,245271,245318,245443⟩,⟨p54,1,245269,245318,245449⟩,⟨p54,2,245267,245318,245457⟩,
   ⟨p54,3,245287,245318,245464⟩]⟩

-- frontend.bpd.banked_predictors_1.tage.tt_5_1.tage_u_64_ext.Memory
def s85 : Bank := ⟨[("doing_reset",26126),("doing_clear_u",245501),("clear_u_ctr",26125),("io_update_u_mask_0",26170),
    ("io_update_u_mask_1",26171),("io_update_u_mask_2",26172),("io_update_u_mask_3",26173),("_wdata_T_4",245502),
    ("reset_idx",26127),("update_idx",245317),("wdata_1_0",245604),("wdata_1_1",245602),
    ("wdata_1_2",245600),("wdata_1_3",245598),("wdata_1_4",245596),("wdata_1_5",245594),
    ("wdata_1_6",245592),("wdata_1_7",245590)],
  [⟨p55,0,245539,245584,245612⟩,⟨p55,1,245537,245584,245618⟩,⟨p55,2,245535,245584,245626⟩,
   ⟨p55,3,245533,245584,245634⟩,⟨p55,4,245531,245584,245642⟩,⟨p55,5,245529,245584,245650⟩,
   ⟨p55,6,245527,245584,245658⟩,⟨p55,7,245571,245584,245665⟩]⟩

def p56 : Port := ⟨1,413,false,operand% fe6,operand% fe5,operand% fe519,lit 0 0,lit 0 0⟩
-- frontend.f4_btb_corrections.ram_ext.Memory
def s86 : Bank := ⟨[("do_enq",256081),("enq_ptr_value",26447),("io_enq_bits_meta_0",255929),("io_enq_bits_meta_1",255927),
    ("io_enq_bits_ghist_new_saw_branch_taken",216010),("io_enq_bits_ghist_new_saw_branch_not_taken",216015),("io_enq_bits_ghist_old_history",215926),("io_enq_bits_pc",215918),
    ("io_enq_bits_btb_mispredicts",256109)],
  [⟨p56,0,256081,26447,256120⟩]⟩

def p57 : Port := ⟨1,72,false,operand% fe6,operand% fe523,operand% fe524,lit 0 0,lit 0 0⟩
-- frontend.ftq.ghist_0_ext.Memory
def s87 : Bank := ⟨[("do_enq",260700),("enq_ptr",26812),("_GEN",260818)],
  [⟨p57,0,260700,26812,260818⟩]⟩

-- frontend.ftq.ghist_1_ext.Memory
def s88 : Bank := ⟨[("do_enq",260700),("enq_ptr",26812),("_GEN",260818)],
  [⟨p57,0,260700,26812,260818⟩]⟩

def p58 : Port := ⟨1,240,false,operand% fe6,operand% fe523,operand% fe532,lit 0 0,lit 0 0⟩
-- frontend.ftq.meta_ext.Memory
def s89 : Bank := ⟨[("do_enq",260700),("enq_ptr",26812),("io_enq_bits_bpd_meta_0",261125),("io_enq_bits_bpd_meta_1",261124)],
  [⟨p58,0,260700,26812,261126⟩]⟩

def p59 : Port := ⟨8,64,true,operand% fe543,operand% fe542,operand% fe545,operand% fe547,operand% fe534⟩
-- frontend.icache.dataArrayB0_ext.Memory
def s90 : Bank := ⟨[("refill_one_beat",263205),("_wmask_T_1",263218),("_GEN_0",263212),("_GEN_1",263297),
    ("io_req_bits_addr",263298),("wdata_0_0",263309)],
  [⟨p59,0,263239,263304,263311⟩,⟨p59,1,263236,263304,263317⟩,⟨p59,2,263233,263304,263325⟩,
   ⟨p59,3,263230,263304,263333⟩,⟨p59,4,263227,263304,263341⟩,⟨p59,5,263224,263304,263349⟩,
   ⟨p59,6,263221,263304,263357⟩,⟨p59,7,263271,263304,263364⟩]⟩

def p60 : Port := ⟨8,64,true,operand% fe543,operand% fe549,operand% fe551,operand% fe547,operand% fe534⟩
-- frontend.icache.dataArrayB1_ext.Memory
def s91 : Bank := ⟨[("refill_one_beat",263205),("_wmask_T_1",263218),("_GEN_0",263212),("_GEN_1",263297),
    ("io_req_bits_addr",263298),("wdata_1_0",263444)],
  [⟨p60,0,263397,263440,263446⟩,⟨p60,1,263394,263440,263452⟩,⟨p60,2,263391,263440,263460⟩,
   ⟨p60,3,263388,263440,263468⟩,⟨p60,4,263385,263440,263476⟩,⟨p60,5,263382,263440,263484⟩,
   ⟨p60,6,263379,263440,263492⟩,⟨p60,7,263429,263440,263499⟩]⟩

def p61 : Port := ⟨8,20,true,operand% fe560,operand% fe558,operand% fe562,operand% fe572,operand% fe534⟩
-- frontend.icache.tag_array_ext.Memory
def s92 : Bank := ⟨[("refill_one_beat",263205),("tag_array_MPORT_mask_0",264114),("tag_array_MPORT_mask_1",264112),("tag_array_MPORT_mask_2",264110),
    ("tag_array_MPORT_mask_3",264108),("tag_array_MPORT_mask_4",264106),("tag_array_MPORT_mask_5",264104),("tag_array_MPORT_mask_6",264102),
    ("tag_array_MPORT_mask_7",264100),("tag_array_tag_rdata_en",264095),("refill_done",263853),("refill_paddr",27287),
    ("tag_array_tag_rdata_addr",264185)],
  [⟨p61,0,264142,264186,264192⟩,⟨p61,1,264139,264186,264198⟩,⟨p61,2,264136,264186,264206⟩,
   ⟨p61,3,264133,264186,264214⟩,⟨p61,4,264130,264186,264222⟩,⟨p61,5,264127,264186,264230⟩,
   ⟨p61,6,264124,264186,264238⟩,⟨p61,7,264174,264186,264245⟩]⟩

def p62 : Port := ⟨1,64,false,operand% fe6,operand% fe177,operand% fe240,lit 0 0,lit 0 0⟩
-- lsu.retry_queue.ram_ext.Memory
def s93 : Bank := ⟨[("do_enq",292394),("enq_ptr_value",31114),("io_enq_bits_data",292445)],
  [⟨p62,0,292394,31114,292445⟩]⟩

def p63 : Port := ⟨1,537,false,operand% fe6,operand% fe248,operand% fe690,lit 0 0,lit 0 0⟩
-- lsu.stq_execute_queue.ram_ext.Memory
def s94 : Bank := ⟨[("do_enq",298867),("enq_ptr_value",32264),("io_enq_bits_data_bits",299061),("io_enq_bits_addr_bits",299060),
    ("io_enq_bits_uop_debug_tsrc",299059),("io_enq_bits_uop_debug_fsrc",299058),("io_enq_bits_uop_bp_xcpt_if",299057),("io_enq_bits_uop_bp_debug_if",299055),
    ("io_enq_bits_uop_xcpt_ma_if",299053),("io_enq_bits_uop_xcpt_ae_if",299051),("io_enq_bits_uop_xcpt_pf_if",299049),("io_enq_bits_uop_fp_typ",299047),
    ("io_enq_bits_uop_fp_rm",299046),("io_enq_bits_uop_fp_val",299045),("io_enq_bits_uop_fcn_op",299043),("io_enq_bits_uop_fcn_dw",299042),
    ("io_enq_bits_uop_frs3_en",299040),("io_enq_bits_uop_lrs2_rtype",299038),("io_enq_bits_uop_lrs1_rtype",299037),("io_enq_bits_uop_dst_rtype",299036),
    ("io_enq_bits_uop_lrs3",299035),("io_enq_bits_uop_lrs2",299034),("io_enq_bits_uop_lrs1",299033),("io_enq_bits_uop_ldst",299032),
    ("io_enq_bits_uop_ldst_is_rs1",299031),("io_enq_bits_uop_csr_cmd",299029),("io_enq_bits_uop_flush_on_commit",299028),("io_enq_bits_uop_is_unique",299026),
    ("io_enq_bits_uop_uses_stq",299024),("io_enq_bits_uop_uses_ldq",299022),("io_enq_bits_uop_mem_signed",299020),("io_enq_bits_uop_mem_size",299018),
    ("io_enq_bits_uop_mem_cmd",299017),("io_enq_bits_uop_exc_cause",299016),("io_enq_bits_uop_exception",298808),("io_enq_bits_uop_stale_pdst",299015),
    ("io_enq_bits_uop_ppred_busy",299014),("io_enq_bits_uop_prs3_busy",299012),("io_enq_bits_uop_prs2_busy",299010),("io_enq_bits_uop_prs1_busy",299008),
    ("io_enq_bits_uop_ppred",299006),("io_enq_bits_uop_prs3",299005),("io_enq_bits_uop_prs2",299004),("io_enq_bits_uop_prs1",299003),
    ("io_enq_bits_uop_pdst",299002),("io_enq_bits_uop_rxq_idx",299001),("io_enq_bits_uop_stq_idx",32262),("io_enq_bits_uop_ldq_idx",299000),
    ("io_enq_bits_uop_rob_idx",298999),("io_enq_bits_uop_fp_ctrl_vec",298998),("io_enq_bits_uop_fp_ctrl_wflags",298996),("io_enq_bits_uop_fp_ctrl_sqrt",298994),
    ("io_enq_bits_uop_fp_ctrl_div",298992),("io_enq_bits_uop_fp_ctrl_fma",298990),("io_enq_bits_uop_fp_ctrl_fastpipe",298988),("io_enq_bits_uop_fp_ctrl_toint",298986),
    ("io_enq_bits_uop_fp_ctrl_fromint",298984),("io_enq_bits_uop_fp_ctrl_typeTagOut",298982),("io_enq_bits_uop_fp_ctrl_typeTagIn",298981),("io_enq_bits_uop_fp_ctrl_swap23",298980),
    ("io_enq_bits_uop_fp_ctrl_swap12",298978),("io_enq_bits_uop_fp_ctrl_ren3",298976),("io_enq_bits_uop_fp_ctrl_ren2",298974),("io_enq_bits_uop_fp_ctrl_ren1",298972),
    ("io_enq_bits_uop_fp_ctrl_wen",298970),("io_enq_bits_uop_fp_ctrl_ldst",298968),("io_enq_bits_uop_op2_sel",298966),("io_enq_bits_uop_op1_sel",298965),
    ("io_enq_bits_uop_imm_packed",298964),("io_enq_bits_uop_pimm",298963),("io_enq_bits_uop_imm_sel",298962),("io_enq_bits_uop_imm_rename",298961),
    ("io_enq_bits_uop_taken",298959),("io_enq_bits_uop_pc_lob",298957),("io_enq_bits_uop_edge_inst",298956),("io_enq_bits_uop_ftq_idx",298954),
    ("io_enq_bits_uop_is_mov",298953),("io_enq_bits_uop_is_rocc",298951),("io_enq_bits_uop_is_sys_pc2epc",298949),("io_enq_bits_uop_is_eret",298947),
    ("io_enq_bits_uop_is_amo",298816),("io_enq_bits_uop_is_sfence",298945),("io_enq_bits_uop_is_fencei",298943),("io_enq_bits_uop_is_fence",298811),
    ("io_enq_bits_uop_is_sfb",298941),("io_enq_bits_uop_br_type",298939),("io_enq_bits_uop_br_tag",298938),("io_enq_bits_uop_br_mask",298937),
    ("io_enq_bits_uop_dis_col_sel",298936),("io_enq_bits_uop_iw_p3_bypass_hint",298935),("io_enq_bits_uop_iw_p2_bypass_hint",298933),("io_enq_bits_uop_iw_p1_bypass_hint",298931),
    ("io_enq_bits_uop_iw_p2_speculative_child",298929),("io_enq_bits_uop_iw_p1_speculative_child",298928),("io_enq_bits_uop_iw_issued_partial_dgen",298927),("io_enq_bits_uop_iw_issued_partial_agen",298925),
    ("io_enq_bits_uop_iw_issued",298923),("io_enq_bits_uop_fu_code_0",298921),("io_enq_bits_uop_fu_code_1",298919),("io_enq_bits_uop_fu_code_2",298917),
    ("io_enq_bits_uop_fu_code_3",298915),("io_enq_bits_uop_fu_code_4",298913),("io_enq_bits_uop_fu_code_5",298911),("io_enq_bits_uop_fu_code_6",298909),
    ("io_enq_bits_uop_fu_code_7",298907),("io_enq_bits_uop_fu_code_8",298905),("io_enq_bits_uop_fu_code_9",298903),("io_enq_bits_uop_iq_type_0",298901),
    ("io_enq_bits_uop_iq_type_1",298899),("io_enq_bits_uop_iq_type_2",298897),("io_enq_bits_uop_iq_type_3",298895),("io_enq_bits_uop_debug_pc",298893),
    ("io_enq_bits_uop_is_rvc",298892),("io_enq_bits_uop_debug_inst",298890),("io_enq_bits_uop_inst",298889)],
  [⟨p63,0,298867,32264,299173⟩]⟩

def p64 : Port := ⟨1,45,true,operand% fe697,operand% fe695,operand% fe711,lit 0 0,operand% fe698⟩
-- ptw.l2_tlb_ram_ext.Memory
def s95 : Bank := ⟨[("l2_refill",35032),("s0_valid",313848),("l2_tlb_ram_MPORT_en",313880),("r_idx",270142),
    ("l2_tlb_ram_s1_rdata_addr",313932),("r_pte_r",35044),("r_pte_w",35047),("r_pte_x",35048),
    ("r_pte_u",35045),("r_pte_a",35040),("r_pte_d",35041),("r_pte_ppn",35043),
    ("r_req_addr",35049)],
  [⟨p64,0,313923,313933,313950⟩]⟩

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
  PrivateFIRRTL.ports5 f,PrivateFIRRTL.ports6 f,PrivateFIRRTL.ports7 f,PrivateFIRRTL.ports8 f,
  PrivateFIRRTL.ports9 f,PrivateFIRRTL.ports10 f,PrivateFIRRTL.ports11 f,PrivateFIRRTL.ports12 f,
  PrivateFIRRTL.ports13 f,PrivateFIRRTL.ports14 f,PrivateFIRRTL.ports15 f,PrivateFIRRTL.ports16 f,
  PrivateFIRRTL.ports17 f,PrivateFIRRTL.ports18 f,PrivateFIRRTL.ports19 f,PrivateFIRRTL.ports20 f,
  PrivateFIRRTL.ports21 f,PrivateFIRRTL.ports22 f,PrivateFIRRTL.ports23 f,PrivateFIRRTL.ports24 f,
  PrivateFIRRTL.ports25 f,PrivateFIRRTL.ports26 f,PrivateFIRRTL.ports27 f,PrivateFIRRTL.ports28 f,
  PrivateFIRRTL.ports29 f,PrivateFIRRTL.ports30 f,PrivateFIRRTL.ports31 f,PrivateFIRRTL.ports32 f,
  PrivateFIRRTL.ports33 f,PrivateFIRRTL.ports34 f,PrivateFIRRTL.ports35 f,PrivateFIRRTL.ports36 f,
  PrivateFIRRTL.ports37 f,PrivateFIRRTL.ports38 f,PrivateFIRRTL.ports39 f,PrivateFIRRTL.ports40 f,
  PrivateFIRRTL.ports41 f,PrivateFIRRTL.ports42 f,PrivateFIRRTL.ports43 f,PrivateFIRRTL.ports44 f,
  PrivateFIRRTL.ports45 f,PrivateFIRRTL.ports46 f,PrivateFIRRTL.ports47 f,PrivateFIRRTL.ports48 f,
  PrivateFIRRTL.ports49 f,PrivateFIRRTL.ports50 f,PrivateFIRRTL.ports51 f,PrivateFIRRTL.ports52 f,
  PrivateFIRRTL.ports53 f,PrivateFIRRTL.ports54 f,PrivateFIRRTL.ports55 f,PrivateFIRRTL.ports56 f,
  PrivateFIRRTL.ports57 f,PrivateFIRRTL.ports58 f,PrivateFIRRTL.ports59 f,PrivateFIRRTL.ports60 f,
  PrivateFIRRTL.ports61 f,PrivateFIRRTL.ports62 f,PrivateFIRRTL.ports63 f,PrivateFIRRTL.ports64 f,
  PrivateFIRRTL.ports65 f,PrivateFIRRTL.ports66 f,PrivateFIRRTL.ports67 f,PrivateFIRRTL.ports68 f,
  PrivateFIRRTL.ports69 f,PrivateFIRRTL.ports70 f,PrivateFIRRTL.ports71 f,PrivateFIRRTL.ports72 f,
  PrivateFIRRTL.ports73 f,PrivateFIRRTL.ports74 f,PrivateFIRRTL.ports75 f,PrivateFIRRTL.ports76 f,
  PrivateFIRRTL.ports77 f,PrivateFIRRTL.ports78 f,PrivateFIRRTL.ports79 f,PrivateFIRRTL.ports80 f,
  PrivateFIRRTL.ports81 f,PrivateFIRRTL.ports82 f,PrivateFIRRTL.ports83 f,PrivateFIRRTL.ports84 f,
  PrivateFIRRTL.ports85 f,PrivateFIRRTL.ports86 f,PrivateFIRRTL.ports87 f,PrivateFIRRTL.ports88 f,
  PrivateFIRRTL.ports89 f,PrivateFIRRTL.ports90 f,PrivateFIRRTL.ports91 f,PrivateFIRRTL.ports92 f,
  PrivateFIRRTL.ports93 f,PrivateFIRRTL.ports94 f,PrivateFIRRTL.ports95 f]

theorem count : banks.length = 91 ∧ (banks.flatMap Bank.lanes).length = 334 := by decide +kernel

theorem original : banks.map (fun s => s.lanes.map Lane.spec) = inventory false := by rfl

theorem order (f : Nat → Nat) : banks.map (Bank.graph PrivateFIRRTL.tile f) = ports f := by rfl

theorem valid5 : group5.all (Bank.check PrivateFIRRTL.tile) = true := by decide +kernel
theorem valid21 : group21.all (Bank.check PrivateFIRRTL.tile) = true := by decide +kernel
theorem valid31 : group31.all (Bank.check PrivateFIRRTL.tile) = true := by decide +kernel
theorem valid44 : group44.all (Bank.check PrivateFIRRTL.tile) = true := by decide +kernel
theorem valid56 : group56.all (Bank.check PrivateFIRRTL.tile) = true := by decide +kernel
theorem valid68 : group68.all (Bank.check PrivateFIRRTL.tile) = true := by decide +kernel
theorem valid79 : group79.all (Bank.check PrivateFIRRTL.tile) = true := by decide +kernel
theorem valid90 : group90.all (Bank.check PrivateFIRRTL.tile) = true := by decide +kernel
theorem valid94 : group94.all (Bank.check PrivateFIRRTL.tile) = true := by decide +kernel
theorem valid95 : group95.all (Bank.check PrivateFIRRTL.tile) = true := by decide +kernel
theorem checked : banks.all (Bank.check PrivateFIRRTL.tile) = true := by
  simp only [banks,List.all_append,valid5,valid21,valid31,valid44,valid56,valid68,valid79,valid90,valid94,valid95,Bool.and_self]

theorem actual (f : Nat → Nat) : banks.map (Bank.sample PrivateFIRRTL.tile f) = ports f := by
  rw [← order]
  apply List.map_congr_left
  intro s hs
  exact sampled PrivateFIRRTL.checked f s (List.all_eq_true.mp checked s hs)

end
end CIRCTSSA.Command.FIRRTL
