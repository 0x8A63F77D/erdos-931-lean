module
public import Erdos931.Integer.Ordinary.IntegerOrdinaryCover
public import Erdos931.Integer.Ordinary.IntegerOrdinaryProducts
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks

@[expose] public section

/-! Frozen ordinary 13+5, integer slope 3: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK13L5D3
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def cols : Fin 28→Col 3 :=
  ![⟨0,0,0,by decide⟩,
    ⟨2,0,0,by decide⟩,
    ⟨4,0,0,by decide⟩,
    ⟨6,0,0,by decide⟩,
    ⟨8,0,0,by decide⟩,
    ⟨0,2,0,by decide⟩,
    ⟨2,2,0,by decide⟩,
    ⟨0,0,1,by decide⟩,
    ⟨2,0,1,by decide⟩,
    ⟨4,0,1,by decide⟩,
    ⟨6,0,1,by decide⟩,
    ⟨8,0,1,by decide⟩,
    ⟨0,2,1,by decide⟩,
    ⟨2,2,1,by decide⟩,
    ⟨0,0,2,by decide⟩,
    ⟨2,0,2,by decide⟩,
    ⟨4,0,2,by decide⟩,
    ⟨6,0,2,by decide⟩,
    ⟨8,0,2,by decide⟩,
    ⟨0,2,2,by decide⟩,
    ⟨2,2,2,by decide⟩,
    ⟨0,0,3,by decide⟩,
    ⟨2,0,3,by decide⟩,
    ⟨4,0,3,by decide⟩,
    ⟨6,0,3,by decide⟩,
    ⟨8,0,3,by decide⟩,
    ⟨0,2,3,by decide⟩,
    ⟨2,2,3,by decide⟩]
def coverRows0 : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0, 0, 33177600, 0, 0, 0, 0, 0, 0, 1100753141760000, 0, 0, 0, 0, 0, 0, 36520347436056576000000, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 4, 0, -22118400, 0, 0, 0, 0, -88473600, 0, 489223618560000, 0, 0, 0, 0, 1956894474240000, 0, -10820843684757504000000, 0, 0, 0, 0, -43283374739030016000000, 0],
   [1, 0, 0, 0, 0, 16, 0, 5529600, 0, 0, 0, 0, 88473600, 0, 30576476160000, 0, 0, 0, 0, 489223618560000, 0, 169075682574336000000, 0, 0, 0, 0, 2705210921189376000000, 0],
   [1, 4, 16, 64, 256, 0, 0, -38707200, -154828800, -619315200, -2477260800, -9909043200, 0, 0, 1498247331840000, 5992989327360000, 23971957309440000, 95887829237760000, 383551316951040000, 0, 0, -57992959122997248000000, -231971836491988992000000, -927887345967955968000000, -3711549383871823872000000, -14846197535487295488000000, 0, 0]]
def coverRows4 : List (List ℤ) :=
  [[1, 4, 16, 64, 256, 4, 16, 25804800, 103219200, 412876800, 1651507200, 6606028800, 103219200, 412876800, 665887703040000, 2663550812160000, 10654203248640000, 42616812994560000, 170467251978240000, 2663550812160000, 10654203248640000, 17183098999406592000000, 68732395997626368000000, 274929583990505472000000, 1099718335962021888000000, 4398873343848087552000000, 68732395997626368000000, 274929583990505472000000],
   [1, 4, 16, 64, 256, 16, 64, -6451200, -25804800, -103219200, -412876800, -1651507200, -103219200, -412876800, 41617981440000, 166471925760000, 665887703040000, 2663550812160000, 10654203248640000, 665887703040000, 2663550812160000, -268485921865728000000, -1073943687462912000000, -4295774749851648000000, -17183098999406592000000, -68732395997626368000000, -4295774749851648000000, -17183098999406592000000],
   [1, 16, 256, 4096, 65536, 0, 0, 61931520, 990904320, 15854469120, 253671505920, 4058744094720, 0, 0, 3835513169510400, 61368210712166400, 981891371394662400, 15710261942314598400, 251364191077033574400, 0, 0, 237539160567796727808000, 3800626569084747644928000, 60810025105355962318848000, 972960401685695397101568000, 15567366426971126353625088000, 0, 0],
   [1, 16, 256, 4096, 65536, 4, 64, -41287680, -660602880, -10569646080, -169114337280, -2705829396480, -165150720, -2642411520, 1704672519782400, 27274760316518400, 436396165064294400, 6982338641028710400, 111717418256459366400, 6818690079129600, 109099041266073600, -70381973501569400832000, -1126111576025110413312000, -18017785216401766612992000, -288284563462428265807872000, -4612553015398852252925952000, -281527894006277603328000, -4504446304100441653248000]]
def coverRows8 : List (List ℤ) :=
  [[1, 16, 256, 4096, 65536, 16, 256, 10321920, 165150720, 2642411520, 42278584320, 676457349120, 165150720, 2642411520, 106542032486400, 1704672519782400, 27274760316518400, 436396165064294400, 6982338641028710400, 1704672519782400, 27274760316518400, 1099718335962021888000, 17595493375392350208000, 281527894006277603328000, 4504446304100441653248000, 72071140865607066451968000, 17595493375392350208000, 281527894006277603328000],
   [1, 36, 1296, 46656, 1679616, 0, 0, -139345920, -5016453120, -180592312320, -6501323243520, -234047636766720, 0, 0, 19417285420646400, 699022275143270400, 25164801905157734400, 905932868585678438400, 32613583269084423782400, 0, 0, -2705719500842559602688000, -97405902030332145696768000, -3506612473091957245083648000, -126238049031310460823011328000, -4544569765127176589628407808000, 0, 0],
   [1, 36, 1296, 46656, 1679616, 4, 144, 92897280, 3344302080, 120394874880, 4334215495680, 156031757844480, 371589120, 13377208320, 8629904631398400, 310676566730342400, 11184356402292326400, 402636830482523750400, 14494925897370855014400, 34519618525593600, 1242706266921369600, 801694666916313956352000, 28861008008987302428672000, 1038996288323542887432192000, 37403866379647543947558912000, 1346539189667311582112120832000, 3206778667665255825408000, 115444032035949209714688000],
   [1, 36, 1296, 46656, 1679616, 16, 576, -23224320, -836075520, -30098718720, -1083553873920, -39007939461120, -371589120, -13377208320, 539369039462400, 19417285420646400, 699022275143270400, 25164801905157734400, 905932868585678438400, 8629904631398400, 310676566730342400, -12526479170567405568000, -450953250140426600448000, -16234317005055357616128000, -584435412181992874180608000, -21039674838551743470501888000, -200423666729078489088000, -7215252002246825607168000]]
def coverRows12 : List (List ℤ) :=
  [[1, 64, 4096, 262144, 16777216, 0, 0, 464486400, 29727129600, 1902536294400, 121762322841600, 7792788661862400, 0, 0, 215747615784960000, 13807847410237440000, 883702234255196160000, 56556942992332554240000, 3619644351509283471360000, 0, 0, 100211833364539244544000000, 6413557335330511650816000000, 410467669461152745652224000000, 26269930845513775721742336000000, 1681275574112881646191509504000000, 0, 0],
   [1, 64, 4096, 262144, 16777216, 4, 256, -309657600, -19818086400, -1268357529600, -81174881894400, -5195192441241600, -1238630400, -79272345600, 95887829237760000, 6136821071216640000, 392756548557864960000, 25136419107703357440000, 1608730822893014876160000, 383551316951040000, 24547284284866560000, -29692395070974590976000000, -1900313284542373822464000000, -121620050210711924637696000000, -7783683213485563176812544000000, -498155725663076043316002816000000, -118769580283898363904000000, -7601253138169495289856000000],
   [1, 64, 4096, 262144, 16777216, 16, 1024, 77414400, 4954521600, 317089382400, 20293720473600, 1298798110310400, 1238630400, 79272345600, 5992989327360000, 383551316951040000, 24547284284866560000, 1571026194231459840000, 100545676430813429760000, 95887829237760000, 6136821071216640000, 463943672983977984000000, 29692395070974590976000000, 1900313284542373822464000000, 121620050210711924637696000000, 7783683213485563176812544000000, 7423098767743647744000000, 475078321135593455616000000],
   [1, 100, 10000, 1000000, 100000000, 0, 0, -2554675200, -255467520000, -25546752000000, -2554675200000000, -255467520000000000, 0, 0, 6526365377495040000, 652636537749504000000, 65263653774950400000000, 6526365377495040000000000, 652636537749504000000000000, 0, 0, -16672743776025216811008000000, -1667274377602521681100800000000, -166727437760252168110080000000000, -16672743776025216811008000000000000, -1667274377602521681100800000000000000, 0, 0]]
def coverRows16 : List (List ℤ) :=
  [[1, 100, 10000, 1000000, 100000000, 4, 400, 1703116800, 170311680000, 17031168000000, 1703116800000000, 170311680000000000, 6812467200, 681246720000, 2900606834442240000, 290060683444224000000, 29006068344422400000000, 2900606834442240000000000, 290060683444224000000000000, 11602427337768960000, 1160242733776896000000, 4940072229933397573632000000, 494007222993339757363200000000, 49400722299333975736320000000000, 4940072229933397573632000000000000, 494007222993339757363200000000000000, 19760288919733590294528000000, 1976028891973359029452800000000],
   [1, 100, 10000, 1000000, 100000000, 16, 1600, -425779200, -42577920000, -4257792000000, -425779200000000, -42577920000000000, -6812467200, -681246720000, 181287927152640000, 18128792715264000000, 1812879271526400000000, 181287927152640000000000, 18128792715264000000000000, 2900606834442240000, 290060683444224000000, -77188628592709337088000000, -7718862859270933708800000000, -771886285927093370880000000000, -77188628592709337088000000000000, -7718862859270933708800000000000000, -1235018057483349393408000000, -123501805748334939340800000000],
   [1, 144, 20736, 2985984, 429981696, 0, 0, 30656102400, 4414478745600, 635684939366400, 91538631268761600, 13181562902701670400, 0, 0, 939796614359285760000, 135330712467737149440000, 19487622595354149519360000, 2806217653730997530787840000, 404095342137263644433448960000, 0, 0, 28810501244971574649421824000000, 4148712179275906749516742656000000, 597414553815730571930410942464000000, 86027695749465202357979175714816000000, 12387988187922989139549001302933504000000, 0, 0],
   [1, 144, 20736, 2985984, 429981696, 4, 576, -20437401600, -2942985830400, -423789959577600, -61025754179174400, -8787708601801113600, -81749606400, -11771943321600, 417687384159682560000, 60146983318994288640000, 8661165597935177564160000, 1247207846102665569239040000, 179597929838783841970421760000, 1670749536638730240000, 240587933275977154560000, -8536444813324911007236096000000, -1229248053118787185041997824000000, -177011719649105354646047686656000000, -25489687629471171069030866878464000000, -3670515018643848633940444830498816000000, -34145779253299644028944384000000, -4916992212475148740167991296000000]]
def coverRows20 : List (List ℤ) :=
  [[1, 144, 20736, 2985984, 429981696, 16, 2304, 5109350400, 735746457600, 105947489894400, 15256438544793600, 2196927150450278400, 81749606400, 11771943321600, 26105461509980160000, 3759186457437143040000, 541322849870948597760000, 77950490381416598077440000, 11224870614923990123151360000, 417687384159682560000, 60146983318994288640000, 133381950208201734488064000000, 19207000829981049766281216000000, 2765808119517271166344495104000000, 398276369210487047953607294976000000, 57351797166310134905319450476544000000, 2134111203331227751809024000000, 307312013279696796260499456000000]]
def coverRows : List (List ℤ) :=
  [coverRows0, coverRows4, coverRows8, coverRows12, coverRows16, coverRows20].flatten
def rowMatrix : Matrix (Fin 21) (Fin 28) ℤ :=
  IntegerOrdinaryCover.matrix coverRows (by decide +kernel)
def coverTable : Fin 65→List (Fin 21×ℚ) :=
  IntegerOrdinaryCover.table [[(20,(1:ℚ))],
    [(19,(1:ℚ))],
    [(18,(1:ℚ))],
    [(19,(1:ℚ))],
    [(20,(1:ℚ))],
    [(17,(1:ℚ))],
    [(16,(1:ℚ))],
    [(15,(1:ℚ))],
    [(16,(1:ℚ))],
    [(17,(1:ℚ))],
    [(14,(1:ℚ))],
    [(13,(1:ℚ))],
    [(12,(1:ℚ))],
    [(13,(1:ℚ))],
    [(14,(1:ℚ))],
    [(11,(1:ℚ))],
    [(10,(1:ℚ))],
    [(9,(1:ℚ))],
    [(10,(1:ℚ))],
    [(11,(1:ℚ))],
    [(8,(1:ℚ))],
    [(7,(1:ℚ))],
    [(6,(1:ℚ))],
    [(7,(1:ℚ))],
    [(8,(1:ℚ))],
    [(5,(1:ℚ))],
    [(4,(1:ℚ))],
    [(3,(1:ℚ))],
    [(4,(1:ℚ))],
    [(5,(1:ℚ))],
    [(2,(1:ℚ))],
    [(1,(1:ℚ))],
    [(0,(1:ℚ))],
    [(1,(1:ℚ))],
    [(2,(1:ℚ))],
    [(5,(1:ℚ))],
    [(4,(1:ℚ))],
    [(3,(1:ℚ))],
    [(4,(1:ℚ))],
    [(5,(1:ℚ))],
    [(8,(1:ℚ))],
    [(7,(1:ℚ))],
    [(6,(1:ℚ))],
    [(7,(1:ℚ))],
    [(8,(1:ℚ))],
    [(11,(1:ℚ))],
    [(10,(1:ℚ))],
    [(9,(1:ℚ))],
    [(10,(1:ℚ))],
    [(11,(1:ℚ))],
    [(14,(1:ℚ))],
    [(13,(1:ℚ))],
    [(12,(1:ℚ))],
    [(13,(1:ℚ))],
    [(14,(1:ℚ))],
    [(17,(1:ℚ))],
    [(16,(1:ℚ))],
    [(15,(1:ℚ))],
    [(16,(1:ℚ))],
    [(17,(1:ℚ))],
    [(20,(1:ℚ))],
    [(19,(1:ℚ))],
    [(18,(1:ℚ))],
    [(19,(1:ℚ))],
    [(20,(1:ℚ))]] (by decide +kernel)
def comb (a : Need) : List (Fin 21×ℚ) :=
  coverTable ⟨(a.i*5+a.j)%65,Nat.mod_lt _ (by decide)⟩
theorem exactCover_ok : homogeneousCoverCheck 13 5 1 1 cols rowMatrix comb=true := by
  exact IntegerOrdinaryCover.of_rep _ _ cols coverRows comb (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pivot : Fin 21 ⊕ Fin 7 ≃ Fin 28 := finSumFinEquiv
def inverse : Matrix (Fin 21) (Fin 21) (ZMod 1009) :=
  !![394, 330, 735, 960, 907, 415, 1001, 455, 693, 996, 219, 675, 292, 861, 704, 723, 754, 934, 341, 962, 776;
    850, 966, 956, 416, 500, 192, 970, 121, 819, 440, 938, 757, 888, 139, 801, 867, 584, 106, 197, 335, 266;
    956, 783, 964, 591, 497, 520, 72, 979, 13, 373, 804, 998, 688, 644, 963, 830, 191, 937, 897, 316, 101;
    942, 294, 989, 470, 411, 898, 978, 763, 296, 677, 279, 812, 788, 384, 850, 905, 728, 377, 1004, 891, 390;
    253, 954, 902, 852, 870, 266, 168, 208, 846, 928, 588, 971, 182, 438, 373, 61, 864, 800, 408, 11, 156;
    398, 79, 914, 970, 906, 828, 977, 271, 710, 731, 178, 3, 29, 986, 519, 181, 666, 957, 341, 234, 221;
    818, 686, 670, 727, 482, 917, 666, 779, 234, 672, 488, 425, 339, 570, 919, 513, 394, 725, 468, 78, 538;
    182, 862, 88, 76, 489, 756, 985, 321, 906, 472, 428, 781, 190, 188, 528, 927, 345, 76, 672, 767, 51;
    325, 734, 139, 22, 147, 514, 686, 74, 961, 101, 390, 423, 378, 156, 841, 425, 1001, 250, 893, 115, 506;
    837, 37, 148, 492, 427, 74, 852, 943, 5, 454, 720, 325, 466, 291, 774, 22, 993, 411, 935, 932, 961;
    708, 544, 556, 532, 53, 456, 966, 226, 412, 608, 125, 565, 743, 275, 62, 668, 87, 655, 602, 326, 921;
    1000, 317, 203, 769, 251, 873, 855, 987, 864, 108, 266, 83, 659, 440, 327, 265, 192, 441, 560, 334, 296;
    894, 705, 115, 231, 377, 34, 319, 331, 596, 147, 914, 491, 956, 94, 331, 2, 279, 192, 232, 655, 177;
    629, 62, 559, 247, 557, 245, 9, 503, 271, 745, 935, 251, 350, 167, 691, 980, 249, 107, 922, 423, 179;
    896, 802, 999, 709, 653, 506, 271, 836, 617, 974, 743, 831, 695, 45, 23, 417, 97, 678, 119, 800, 397;
    104, 519, 554, 731, 581, 317, 490, 444, 3, 228, 783, 170, 901, 155, 448, 317, 201, 800, 184, 440, 711;
    987, 246, 180, 777, 858, 60, 923, 71, 605, 124, 292, 772, 44, 549, 29, 360, 499, 238, 490, 617, 360;
    939, 248, 251, 550, 593, 871, 462, 185, 939, 657, 999, 689, 398, 711, 956, 801, 701, 961, 400, 371, 435;
    439, 705, 314, 799, 446, 957, 280, 252, 808, 674, 955, 61, 104, 229, 958, 1003, 786, 714, 133, 123, 359;
    178, 417, 501, 787, 107, 86, 677, 373, 905, 944, 16, 380, 132, 869, 629, 81, 650, 437, 892, 46, 983;
    458, 211, 848, 763, 14, 666, 225, 228, 721, 907, 418, 446, 892, 274, 434, 769, 315, 61, 904, 391, 145]
theorem inverse_ok : inverse*reduceMat 1009 (pivotBlock rowMatrix pivot)=1 :=
  IntegerOrdinaryProducts.inverse _ _ (by decide +kernel)

def kernel0 : Fin 28→ZMod 1009 := ![344,229,186,508,364,919,491,636,187,275,352,192,863,750,959,500,814,826,214,728,136,1,0,0,0,0,0,0]
def kernel1 : Fin 28→ZMod 1009 := ![441,910,579,553,908,905,310,172,971,418,870,912,117,995,792,225,835,413,851,725,8,0,1,0,0,0,0,0]
def kernel2 : Fin 28→ZMod 1009 := ![472,904,871,190,281,694,671,68,213,580,720,803,19,102,557,454,915,448,447,109,777,0,0,1,0,0,0,0]
def kernel3 : Fin 28→ZMod 1009 := ![857,308,790,957,780,312,406,306,844,280,393,887,630,827,763,282,902,3,777,21,202,0,0,0,1,0,0,0]
def kernel4 : Fin 28→ZMod 1009 := ![712,730,221,774,262,644,287,696,293,193,77,77,346,930,242,355,855,183,223,299,1004,0,0,0,0,1,0,0]
def kernel5 : Fin 28→ZMod 1009 := ![758,976,293,352,575,410,512,996,24,806,235,21,488,185,244,339,506,819,342,571,330,0,0,0,0,0,1,0]
def kernel6 : Fin 28→ZMod 1009 := ![677,773,882,800,993,375,398,509,921,359,372,530,218,699,546,452,427,476,497,633,426,0,0,0,0,0,0,1]
private def productVectors : List (Fin 28 → ZMod 1009) := [kernel0, kernel1, kernel2, kernel3, kernel4, kernel5, kernel6]

private theorem productVectors_ok :
    ∀ z ∈ productVectors, reduceMat 1009 rowMatrix *ᵥ z = 0 :=
  IntegerOrdinaryProducts.kernels _ _ (by decide +kernel)

theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 :=
  IntegerOrdinaryProducts.kernelAt productVectors_ok 0 (by decide)

theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1=0 :=
  IntegerOrdinaryProducts.kernelAt productVectors_ok 1 (by decide)

theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2=0 :=
  IntegerOrdinaryProducts.kernelAt productVectors_ok 2 (by decide)

theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3=0 :=
  IntegerOrdinaryProducts.kernelAt productVectors_ok 3 (by decide)

theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4=0 :=
  IntegerOrdinaryProducts.kernelAt productVectors_ok 4 (by decide)

theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5=0 :=
  IntegerOrdinaryProducts.kernelAt productVectors_ok 5 (by decide)

theorem kernel6_ok : reduceMat 1009 rowMatrix *ᵥ kernel6=0 :=
  IntegerOrdinaryProducts.kernelAt productVectors_ok 6 (by decide)

def system : MonomialSystem 13 5 3 1009 where
  n := 3
  N := 28
  R := 21
  free := 7
  A := 1
  B := 1
  hn := by decide
  hA := by decide
  hB := by decide
  cols := cols
  U := rowMatrix
  comb := comb
  cover := exactCover_ok
  pivot := pivot
  pivot_nonzero := det_nonzero_of_mod_inverse 1009 (pivotBlock rowMatrix pivot) inverse inverse_ok
  W := 8
  hw := by decide
  budget := by decide
  lo := -12
  hi := 2
  exponent_bounds := by decide

def topColumns : Finset (Fin 28) :=
  topIndices Finset.univ 13 5 3 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 8
theorem top_ok : topColumns=({4,6,11,13,18,20,25,27}:Finset (Fin 28)) := by decide +kernel

def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  917*a^4*b^10+215*a^6*b^8+576*a^8*b^6+232*a^10*b^4+364*a^12*b^2+491*a^14*b^0
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-12) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (4:Fin 28)∉({6,11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (6:Fin 28)∉({11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (11:Fin 28)∉({13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (18:Fin 28)∉({20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (25:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (364:ZMod 1009)*3^0*a^12*b^2+(
    (491:ZMod 1009)*3^0*a^14*b^0+(
    (192:ZMod 1009)*3^1*a^8*b^6+(
    (750:ZMod 1009)*3^1*a^10*b^4+(
    (214:ZMod 1009)*3^2*a^4*b^10+(
    (136:ZMod 1009)*3^2*a^6*b^8+(
    (0:ZMod 1009)*3^3*a^0*b^14+(
    (0:ZMod 1009)*3^3*a^2*b^12)))))))=poly0 a b
  rw [show (364:ZMod 1009)*3^0=364 by decide,
    show (491:ZMod 1009)*3^0=491 by decide,
    show (192:ZMod 1009)*3^1=576 by decide,
    show (750:ZMod 1009)*3^1=232 by decide,
    show (214:ZMod 1009)*3^2=917 by decide,
    show (136:ZMod 1009)*3^2=215 by decide,
    show (0:ZMod 1009)*3^3=0 by decide]
  unfold poly0
  ring

def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  596*a^4*b^10+72*a^6*b^8+718*a^8*b^6+967*a^10*b^4+908*a^12*b^2+310*a^14*b^0
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-12) 2 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (4:Fin 28)∉({6,11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (6:Fin 28)∉({11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (11:Fin 28)∉({13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (18:Fin 28)∉({20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (25:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (908:ZMod 1009)*3^0*a^12*b^2+(
    (310:ZMod 1009)*3^0*a^14*b^0+(
    (912:ZMod 1009)*3^1*a^8*b^6+(
    (995:ZMod 1009)*3^1*a^10*b^4+(
    (851:ZMod 1009)*3^2*a^4*b^10+(
    (8:ZMod 1009)*3^2*a^6*b^8+(
    (0:ZMod 1009)*3^3*a^0*b^14+(
    (0:ZMod 1009)*3^3*a^2*b^12)))))))=poly1 a b
  rw [show (908:ZMod 1009)*3^0=908 by decide,
    show (310:ZMod 1009)*3^0=310 by decide,
    show (912:ZMod 1009)*3^1=718 by decide,
    show (995:ZMod 1009)*3^1=967 by decide,
    show (851:ZMod 1009)*3^2=596 by decide,
    show (8:ZMod 1009)*3^2=72 by decide,
    show (0:ZMod 1009)*3^3=0 by decide]
  unfold poly1
  ring

def poly2 (a b : ZMod 1009) : ZMod 1009 :=
  996*a^4*b^10+939*a^6*b^8+391*a^8*b^6+306*a^10*b^4+281*a^12*b^2+671*a^14*b^0
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b=poly2 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel2 (-12) 2 a b=poly2 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (4:Fin 28)∉({6,11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (6:Fin 28)∉({11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (11:Fin 28)∉({13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (18:Fin 28)∉({20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (25:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (281:ZMod 1009)*3^0*a^12*b^2+(
    (671:ZMod 1009)*3^0*a^14*b^0+(
    (803:ZMod 1009)*3^1*a^8*b^6+(
    (102:ZMod 1009)*3^1*a^10*b^4+(
    (447:ZMod 1009)*3^2*a^4*b^10+(
    (777:ZMod 1009)*3^2*a^6*b^8+(
    (0:ZMod 1009)*3^3*a^0*b^14+(
    (0:ZMod 1009)*3^3*a^2*b^12)))))))=poly2 a b
  rw [show (281:ZMod 1009)*3^0=281 by decide,
    show (671:ZMod 1009)*3^0=671 by decide,
    show (803:ZMod 1009)*3^1=391 by decide,
    show (102:ZMod 1009)*3^1=306 by decide,
    show (447:ZMod 1009)*3^2=996 by decide,
    show (777:ZMod 1009)*3^2=939 by decide,
    show (0:ZMod 1009)*3^3=0 by decide]
  unfold poly2
  ring

def poly3 (a b : ZMod 1009) : ZMod 1009 :=
  939*a^4*b^10+809*a^6*b^8+643*a^8*b^6+463*a^10*b^4+780*a^12*b^2+406*a^14*b^0
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b=poly3 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel3 (-12) 2 a b=poly3 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (4:Fin 28)∉({6,11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (6:Fin 28)∉({11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (11:Fin 28)∉({13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (18:Fin 28)∉({20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (25:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (780:ZMod 1009)*3^0*a^12*b^2+(
    (406:ZMod 1009)*3^0*a^14*b^0+(
    (887:ZMod 1009)*3^1*a^8*b^6+(
    (827:ZMod 1009)*3^1*a^10*b^4+(
    (777:ZMod 1009)*3^2*a^4*b^10+(
    (202:ZMod 1009)*3^2*a^6*b^8+(
    (0:ZMod 1009)*3^3*a^0*b^14+(
    (0:ZMod 1009)*3^3*a^2*b^12)))))))=poly3 a b
  rw [show (780:ZMod 1009)*3^0=780 by decide,
    show (406:ZMod 1009)*3^0=406 by decide,
    show (887:ZMod 1009)*3^1=643 by decide,
    show (827:ZMod 1009)*3^1=463 by decide,
    show (777:ZMod 1009)*3^2=939 by decide,
    show (202:ZMod 1009)*3^2=809 by decide,
    show (0:ZMod 1009)*3^3=0 by decide]
  unfold poly3
  ring

def poly4 (a b : ZMod 1009) : ZMod 1009 :=
  27*a^0*b^14+998*a^4*b^10+964*a^6*b^8+231*a^8*b^6+772*a^10*b^4+262*a^12*b^2+287*a^14*b^0
theorem value4_formula (a b : ZMod 1009) : system.value kernel4 a b=poly4 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel4 (-12) 2 a b=poly4 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (4:Fin 28)∉({6,11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (6:Fin 28)∉({11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (11:Fin 28)∉({13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (18:Fin 28)∉({20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (25:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (262:ZMod 1009)*3^0*a^12*b^2+(
    (287:ZMod 1009)*3^0*a^14*b^0+(
    (77:ZMod 1009)*3^1*a^8*b^6+(
    (930:ZMod 1009)*3^1*a^10*b^4+(
    (223:ZMod 1009)*3^2*a^4*b^10+(
    (1004:ZMod 1009)*3^2*a^6*b^8+(
    (1:ZMod 1009)*3^3*a^0*b^14+(
    (0:ZMod 1009)*3^3*a^2*b^12)))))))=poly4 a b
  rw [show (262:ZMod 1009)*3^0=262 by decide,
    show (287:ZMod 1009)*3^0=287 by decide,
    show (77:ZMod 1009)*3^1=231 by decide,
    show (930:ZMod 1009)*3^1=772 by decide,
    show (223:ZMod 1009)*3^2=998 by decide,
    show (1004:ZMod 1009)*3^2=964 by decide,
    show (1:ZMod 1009)*3^3=27 by decide,
    show (0:ZMod 1009)*3^3=0 by decide]
  unfold poly4
  ring

def poly5 (a b : ZMod 1009) : ZMod 1009 :=
  51*a^4*b^10+952*a^6*b^8+63*a^8*b^6+555*a^10*b^4+575*a^12*b^2+512*a^14*b^0
theorem value5_formula (a b : ZMod 1009) : system.value kernel5 a b=poly5 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel5 (-12) 2 a b=poly5 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (4:Fin 28)∉({6,11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (6:Fin 28)∉({11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (11:Fin 28)∉({13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (18:Fin 28)∉({20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (25:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (575:ZMod 1009)*3^0*a^12*b^2+(
    (512:ZMod 1009)*3^0*a^14*b^0+(
    (21:ZMod 1009)*3^1*a^8*b^6+(
    (185:ZMod 1009)*3^1*a^10*b^4+(
    (342:ZMod 1009)*3^2*a^4*b^10+(
    (330:ZMod 1009)*3^2*a^6*b^8+(
    (0:ZMod 1009)*3^3*a^0*b^14+(
    (0:ZMod 1009)*3^3*a^2*b^12)))))))=poly5 a b
  rw [show (575:ZMod 1009)*3^0=575 by decide,
    show (512:ZMod 1009)*3^0=512 by decide,
    show (21:ZMod 1009)*3^1=63 by decide,
    show (185:ZMod 1009)*3^1=555 by decide,
    show (342:ZMod 1009)*3^2=51 by decide,
    show (330:ZMod 1009)*3^2=952 by decide,
    show (0:ZMod 1009)*3^3=0 by decide]
  unfold poly5
  ring

def poly6 (a b : ZMod 1009) : ZMod 1009 :=
  27*a^2*b^12+437*a^4*b^10+807*a^6*b^8+581*a^8*b^6+79*a^10*b^4+993*a^12*b^2+398*a^14*b^0
theorem value6_formula (a b : ZMod 1009) : system.value kernel6 a b=poly6 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel6 (-12) 2 a b=poly6 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (4:Fin 28)∉({6,11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (6:Fin 28)∉({11,13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (11:Fin 28)∉({13,18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({18,20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (18:Fin 28)∉({20,25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({25,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (25:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (993:ZMod 1009)*3^0*a^12*b^2+(
    (398:ZMod 1009)*3^0*a^14*b^0+(
    (530:ZMod 1009)*3^1*a^8*b^6+(
    (699:ZMod 1009)*3^1*a^10*b^4+(
    (497:ZMod 1009)*3^2*a^4*b^10+(
    (426:ZMod 1009)*3^2*a^6*b^8+(
    (0:ZMod 1009)*3^3*a^0*b^14+(
    (1:ZMod 1009)*3^3*a^2*b^12)))))))=poly6 a b
  rw [show (993:ZMod 1009)*3^0=993 by decide,
    show (398:ZMod 1009)*3^0=398 by decide,
    show (530:ZMod 1009)*3^1=581 by decide,
    show (699:ZMod 1009)*3^1=79 by decide,
    show (497:ZMod 1009)*3^2=437 by decide,
    show (426:ZMod 1009)*3^2=807 by decide,
    show (0:ZMod 1009)*3^3=0 by decide,
    show (1:ZMod 1009)*3^3=27 by decide]
  unfold poly6
  ring

def pointCheck (t : ZMod 1009) : Bool := decide (poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0 ∨ poly3 t 1≠0 ∨ poly4 t 1≠0 ∨ poly5 t 1≠0 ∨ poly6 t 1≠0)
private theorem group0 : groupCheck pointCheck 0=true := by decide +kernel
private theorem group1 : groupCheck pointCheck 1=true := by decide +kernel
private theorem group2 : groupCheck pointCheck 2=true := by decide +kernel
private theorem group3 : groupCheck pointCheck 3=true := by decide +kernel
theorem affine_nonzero (t : ZMod 1009) : poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0 ∨ poly3 t 1≠0 ∨ poly4 t 1≠0 ∨ poly5 t 1≠0 ∨ poly6 t 1≠0 :=
  of_decide_eq_true (affine_of_groups pointCheck group0 group1 group2 group3 t)
theorem infinity_nonzero : system.value kernel0 1 0≠0 := by rw [value0_formula]; decide

theorem projective_covered : ∀ a b : ZMod 1009,a≠0 ∨ b≠0 →
    ∃ (sys : MonomialSystem 13 5 3 1009) (z : Fin sys.N→ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  apply coverage_from_representatives
  · intro t
    rcases affine_nonzero t with h0|h1|h2|h3|h4|h5|h6
    · refine ⟨system,kernel0,kernel0_ok,?_⟩
      rw [value0_formula]
      exact h0
    · refine ⟨system,kernel1,kernel1_ok,?_⟩
      rw [value1_formula]
      exact h1
    · refine ⟨system,kernel2,kernel2_ok,?_⟩
      rw [value2_formula]
      exact h2
    · refine ⟨system,kernel3,kernel3_ok,?_⟩
      rw [value3_formula]
      exact h3
    · refine ⟨system,kernel4,kernel4_ok,?_⟩
      rw [value4_formula]
      exact h4
    · refine ⟨system,kernel5,kernel5_ok,?_⟩
      rw [value5_formula]
      exact h5
    · refine ⟨system,kernel6,kernel6_ok,?_⟩
      rw [value6_formula]
      exact h6
  · exact ⟨system,kernel0,kernel0_ok,infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels 13) (centeredLabels 5) F G).card≤1)
    (hD : G.M=3*F.M) : False :=
  no_centered_of_projective_exclusion 13 5 3 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK13L5D3

#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.value1_formula
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.value2_formula
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.kernel3_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.value3_formula
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.kernel4_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.value4_formula
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.kernel5_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.value5_formula
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.kernel6_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.value6_formula
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK13L5D3.no_centered



