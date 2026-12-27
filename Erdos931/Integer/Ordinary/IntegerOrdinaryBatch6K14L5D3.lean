module
public import Erdos931.Integer.Ordinary.IntegerOrdinaryCover
public import Erdos931.Integer.Ordinary.IntegerOrdinaryProducts
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks

@[expose] public section

/-! Frozen ordinary 14+5, integer slope 3: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK14L5D3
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
    ⟨10,0,0,by decide⟩,
    ⟨0,2,0,by decide⟩,
    ⟨2,2,0,by decide⟩,
    ⟨4,2,0,by decide⟩,
    ⟨1,0,1,by decide⟩,
    ⟨3,0,1,by decide⟩,
    ⟨5,0,1,by decide⟩,
    ⟨7,0,1,by decide⟩,
    ⟨9,0,1,by decide⟩,
    ⟨1,2,1,by decide⟩,
    ⟨3,2,1,by decide⟩,
    ⟨0,0,2,by decide⟩,
    ⟨2,0,2,by decide⟩,
    ⟨4,0,2,by decide⟩,
    ⟨6,0,2,by decide⟩,
    ⟨8,0,2,by decide⟩,
    ⟨0,2,2,by decide⟩,
    ⟨2,2,2,by decide⟩,
    ⟨1,0,3,by decide⟩,
    ⟨3,0,3,by decide⟩,
    ⟨5,0,3,by decide⟩,
    ⟨7,0,3,by decide⟩,
    ⟨1,2,3,by decide⟩]
def coverRows0 : List (List ℤ) :=
  [[1, 1, 1, 1, 1, 1, 0, 0, 0, 464486400, 464486400, 464486400, 464486400, 464486400, 0, 0, 215747615784960000, 215747615784960000, 215747615784960000, 215747615784960000, 215747615784960000, 0, 0, 100211833364539244544000000, 100211833364539244544000000, 100211833364539244544000000, 100211833364539244544000000, 0],
   [1, 1, 1, 1, 1, 1, 4, 4, 4, -309657600, -309657600, -309657600, -309657600, -309657600, -1238630400, -1238630400, 95887829237760000, 95887829237760000, 95887829237760000, 95887829237760000, 95887829237760000, 383551316951040000, 383551316951040000, -29692395070974590976000000, -29692395070974590976000000, -29692395070974590976000000, -29692395070974590976000000, -118769580283898363904000000],
   [1, 1, 1, 1, 1, 1, 16, 16, 16, 77414400, 77414400, 77414400, 77414400, 77414400, 1238630400, 1238630400, 5992989327360000, 5992989327360000, 5992989327360000, 5992989327360000, 5992989327360000, 95887829237760000, 95887829237760000, 463943672983977984000000, 463943672983977984000000, 463943672983977984000000, 463943672983977984000000, 7423098767743647744000000],
   [1, 9, 81, 729, 6561, 59049, 0, 0, 0, -1857945600, -16721510400, -150493593600, -1354442342400, -12189981081600, 0, 0, 383551316951040000, 3451961852559360000, 31067656673034240000, 279608910057308160000, 2516480190515773440000, 0, 0, -712617481703390183424000000, -6413557335330511650816000000, -57722016017974604857344000000, -519498144161771443716096000000, 0]]
def coverRows4 : List (List ℤ) :=
  [[1, 9, 81, 729, 6561, 59049, 4, 36, 324, 1238630400, 11147673600, 100329062400, 902961561600, 8126654054400, 4954521600, 44590694400, 170467251978240000, 1534205267804160000, 13807847410237440000, 124270626692136960000, 1118435640229232640000, 681869007912960000, 6136821071216640000, 211145920504708202496000000, 1900313284542373822464000000, 17102819560881364402176000000, 153925376047932279619584000000, 844583682018832809984000000],
   [1, 9, 81, 729, 6561, 59049, 16, 144, 1296, -309657600, -2786918400, -25082265600, -225740390400, -2031663513600, -4954521600, -44590694400, 10654203248640000, 95887829237760000, 862990463139840000, 7766914168258560000, 69902227514327040000, 170467251978240000, 1534205267804160000, -3299155007886065664000000, -29692395070974590976000000, -267231555638771318784000000, -2405084000748941869056000000, -52786480126177050624000000],
   [1, 25, 625, 15625, 390625, 9765625, 0, 0, 0, 5573836800, 139345920000, 3483648000000, 87091200000000, 2177280000000000, 0, 0, 1242706266921369600, 31067656673034240000, 776691416825856000000, 19417285420646400000000, 485432135516160000000000, 0, 0, 6926641922156952582881280000, 173166048053923814572032000000, 4329151201348095364300800000000, 108228780033702384107520000000000, 0],
   [1, 25, 625, 15625, 390625, 9765625, 4, 100, 2500, -3715891200, -92897280000, -2322432000000, -58060800000000, -1451520000000000, -14863564800, -371589120000, 552313896409497600, 13807847410237440000, 345196185255936000000, 8629904631398400000000, 215747615784960000000000, 2209255585637990400, 55231389640949760000, -2052338347305763728261120000, -51308458682644093206528000000, -1282711467066102330163200000000, -32067786676652558254080000000000, -8209353389223054913044480000]]
def coverRows8 : List (List ℤ) :=
  [[1, 25, 625, 15625, 390625, 9765625, 16, 400, 10000, 928972800, 23224320000, 580608000000, 14515200000000, 362880000000000, 14863564800, 371589120000, 34519618525593600, 862990463139840000, 21574761578496000000, 539369039462400000000, 13484225986560000000000, 552313896409497600, 13807847410237440000, 32067786676652558254080000, 801694666916313956352000000, 20042366672907848908800000000, 501059166822696222720000000000, 513084586826440932065280000],
   [1, 49, 2401, 117649, 5764801, 282475249, 0, 0, 0, -19508428800, -955913011200, -46839737548800, -2295147139891200, -112462209854668800, 0, 0, 7766914168258560000, 380578794244669440000, 18648360917988802560000, 913769684981451325440000, 44774714564091114946560000, 0, 0, -151520292047183337750528000000, -7424494310311983549775872000000, -363800221205287193939017728000000, -17826210839059072503011868672000000, 0],
   [1, 49, 2401, 117649, 5764801, 282475249, 4, 196, 9604, 13005619200, 637275340800, 31226491699200, 1530098093260800, 74974806569779200, 52022476800, 2549101363200, 3451961852559360000, 169146130775408640000, 8288160407995023360000, 406119859991756144640000, 19899873139596051087360000, 13807847410237440000, 676584523101634560000, 44894901347313581555712000000, 2199850166018365496229888000000, 107792658134899909315264512000000, 5281840248610095556447961088000000, 179579605389254326222848000000],
   [1, 49, 2401, 117649, 5764801, 282475249, 16, 784, 38416, -3251404800, -159318835200, -7806622924800, -382524523315200, -18743701642444800, -52022476800, -2549101363200, 215747615784960000, 10571633173463040000, 518010025499688960000, 25382491249484759040000, 1243742071224753192960000, 3451961852559360000, 169146130775408640000, -701482833551774711808000000, -34372658844036960878592000000, -1684260283357811083051008000000, -82528753884532743069499392000000, -11223725336828395388928000000]]
def coverRows12 : List (List ℤ) :=
  [[1, 81, 6561, 531441, 43046721, 3486784401, 0, 0, 0, 91968307200, 7449432883200, 603404063539200, 48875729146675200, 3958934060880691200, 0, 0, 104421846039920640000, 8458169529233571840000, 685111731867919319040000, 55494050281301464842240000, 4495018072785418652221440000, 0, 0, 9603500414990524883140608000000, 777883533614232515534389248000000, 63008566222752833758285529088000000, 5103693864042979534421127856128000000, 0],
   [1, 81, 6561, 531441, 43046721, 3486784401, 4, 324, 26244, -61312204800, -4966288588800, -402269375692800, -32583819431116800, -2639289373920460800, -245248819200, -19865154355200, 46409709351075840000, 3759186457437143040000, 304494103052408586240000, 24664022347245095485440000, 1997785810126852734320640000, 185638837404303360000, 15036745829748572160000, -2845481604441637002412032000000, -230484009959772597195374592000000, -18669204806741580372825341952000000, -1512205589346068010198852698112000000, -11381926417766548009648128000000],
   [1, 81, 6561, 531441, 43046721, 3486784401, 16, 1296, 104976, 15328051200, 1241572147200, 100567343923200, 8145954857779200, 659822343480115200, 245248819200, 19865154355200, 2900606834442240000, 234949153589821440000, 19030881440775536640000, 1541501396702818467840000, 124861613132928295895040000, 46409709351075840000, 3759186457437143040000, 44460650069400578162688000000, 3601312655621446831177728000000, 291706325105337193325395968000000, 23628212333532312659357073408000000, 711370401110409250603008000000],
   [1, 121, 14641, 1771561, 214358881, 25937424601, 0, 0, 0, -674434252800, -81606544588800, -9874391895244800, -1194801419324620800, -144570971738279116800, 0, 0, 3759186457437143040000, 454861561349894307840000, 55038248923337211248640000, 6659628119723802561085440000, 805815002486580109891338240000, 0, 0, -2535324109557498569149120512000000, -306774217256457326867043581952000000, -37119680288031336550912273416192000000, -4491481314851791722660385083359232000000, 0]]
def coverRows16 : List (List ℤ) :=
  [[1, 121, 14641, 1771561, 214358881, 25937424601, 4, 484, 58564, 449622835200, 54404363059200, 6582927930163200, 796534279549747200, 96380647825519411200, 1798491340800, 217617452236800, 1670749536638730240000, 202160693933286359040000, 24461443965927649443840000, 2959834719877245582704640000, 358140001105146715507261440000, 6682998146554920960000, 808642775733145436160000, 751207143572592168636776448000000, 90896064372283652405049950208000000, 10998423789046321941011043975168000000, 1330809278474604954862336320995328000000, 3004828574290368674547105792000000],
   [1, 121, 14641, 1771561, 214358881, 25937424601, 16, 1936, 234256, -112405708800, -13601090764800, -1645731982540800, -199133569887436800, -24095161956379852800, -1798491340800, -217617452236800, 104421846039920640000, 12635043370830397440000, 1528840247870478090240000, 184989669992327848919040000, 22383750069071669719203840000, 1670749536638730240000, 202160693933286359040000, -11737611618321752634949632000000, -1420251005816932068828905472000000, -171850371703848780328297562112000000, -20793894976165702419724005015552000000, -187801785893148042159194112000000],
   [1, 169, 28561, 4826809, 815730721, 137858491849, 0, 0, 0, 10361762611200, 1751137881292800, 295942301938483200, 50014249027603660800, 8452408085665018675200, 0, 0, 635302511306877173760000, 107366124410862242365440000, 18144875025435718959759360000, 3066483879298636504199331840000, 518235775601469569209687080960000, 0, 0, 6582853808461065148497093722112000000, 1112502293629920010096008839036928000000, 188012887623456481706225493797240832000000, 31774178008364145408352108451733700608000000, 0],
   [1, 169, 28561, 4826809, 815730721, 137858491849, 4, 676, 114244, -6907841740800, -1167425254195200, -197294867958988800, -33342832685069107200, -5634938723776679116800, -27631366963200, -4669701016780800, 282356671691945410560000, 47718277515938774384640000, 8064388900193652871004160000, 1362881724132727335199703040000, 230327011378430919648749813760000, 1129426686767781642240000, 190873110063755097538560000, -1950475202506982266221361102848000000, -329630309223680002991410026381312000000, -55707522258801920505548294458441728000000, -9414571261737524565437661763476652032000000, -7801900810027929064885444411392000000]]
def coverRows20 : List (List ℤ) :=
  [[1, 169, 28561, 4826809, 815730721, 137858491849, 16, 2704, 456976, 1726960435200, 291856313548800, 49323716989747200, 8335708171267276800, 1408734680944169779200, 27631366963200, 4669701016780800, 17647291980746588160000, 2982392344746173399040000, 504024306262103304437760000, 85180107758295458449981440000, 14395438211151932478046863360000, 282356671691945410560000, 47718277515938774384640000, 30476175039171597909708767232000000, 5150473581620000046740781662208000000, 870430035293780007899192100913152000000, 147102675964648821334963465054322688000000, 487618800626745566555340275712000000]]
def coverRows : List (List ℤ) :=
  [coverRows0, coverRows4, coverRows8, coverRows12, coverRows16, coverRows20].flatten
def rowMatrix : Matrix (Fin 21) (Fin 28) ℤ :=
  IntegerOrdinaryCover.matrix coverRows (by decide +kernel)
def coverTable : Fin 70→List (Fin 21×ℚ) :=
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
  coverTable ⟨(a.i*5+a.j)%70,Nat.mod_lt _ (by decide)⟩
theorem exactCover_ok : homogeneousCoverCheck 14 5 1 1 cols rowMatrix comb=true := by
  exact IntegerOrdinaryCover.of_rep _ _ cols coverRows comb (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pivot : Fin 21 ⊕ Fin 7 ≃ Fin 28 := finSumFinEquiv
def inverse : Matrix (Fin 21) (Fin 21) (ZMod 1009) :=
  !![977, 877, 941, 860, 811, 51, 630, 938, 112, 909, 563, 109, 43, 962, 3, 755, 82, 530, 657, 426, 873;
    536, 138, 713, 979, 929, 379, 108, 127, 191, 424, 903, 1005, 548, 1000, 473, 548, 884, 523, 638, 395, 667;
    611, 17, 876, 817, 690, 495, 821, 298, 994, 617, 636, 67, 99, 136, 218, 152, 409, 71, 614, 575, 877;
    75, 657, 658, 33, 552, 548, 387, 125, 977, 762, 145, 233, 61, 892, 81, 116, 483, 45, 8, 941, 293;
    331, 966, 895, 165, 878, 298, 586, 335, 754, 208, 590, 356, 15, 584, 604, 828, 166, 460, 171, 472, 428;
    880, 517, 758, 572, 515, 548, 56, 327, 54, 79, 580, 350, 698, 324, 500, 235, 381, 284, 790, 342, 291;
    120, 445, 789, 499, 458, 537, 742, 585, 653, 847, 634, 639, 338, 847, 11, 798, 610, 329, 958, 859, 410;
    21, 322, 766, 108, 150, 526, 959, 325, 606, 348, 900, 317, 202, 188, 293, 863, 560, 923, 218, 320, 166;
    1004, 88, 176, 276, 377, 530, 718, 630, 621, 115, 345, 415, 227, 243, 966, 844, 758, 983, 135, 533, 106;
    823, 907, 13, 475, 190, 206, 699, 345, 317, 79, 447, 972, 197, 499, 705, 563, 539, 14, 284, 985, 831;
    202, 798, 750, 305, 429, 878, 520, 308, 968, 251, 472, 935, 619, 635, 104, 619, 595, 490, 444, 552, 225;
    727, 603, 801, 724, 978, 314, 850, 186, 797, 521, 544, 653, 914, 812, 751, 620, 799, 1, 906, 161, 455;
    315, 300, 469, 109, 888, 600, 986, 294, 642, 435, 269, 722, 48, 887, 334, 751, 262, 242, 152, 435, 950;
    540, 258, 321, 273, 7, 986, 482, 618, 979, 555, 790, 881, 50, 205, 799, 102, 945, 121, 888, 723, 576;
    26, 599, 332, 205, 263, 658, 597, 942, 707, 146, 803, 457, 163, 1002, 740, 349, 272, 56, 733, 896, 144;
    308, 380, 687, 523, 329, 847, 338, 6, 923, 60, 351, 171, 673, 838, 565, 180, 443, 860, 2, 592, 5;
    526, 165, 124, 525, 913, 512, 964, 129, 689, 262, 798, 848, 716, 904, 869, 365, 149, 343, 516, 185, 597;
    741, 381, 783, 542, 53, 416, 607, 976, 620, 832, 67, 410, 956, 85, 518, 868, 800, 948, 203, 387, 915;
    810, 185, 744, 278, 903, 708, 565, 595, 529, 360, 981, 498, 754, 325, 779, 864, 723, 202, 530, 830, 954;
    49, 435, 605, 986, 277, 575, 643, 887, 991, 453, 987, 821, 604, 17, 329, 181, 314, 171, 635, 84, 46;
    858, 955, 56, 397, 814, 890, 345, 647, 127, 804, 880, 676, 370, 579, 687, 484, 122, 1004, 803, 342, 268]
theorem inverse_ok : inverse*reduceMat 1009 (pivotBlock rowMatrix pivot)=1 :=
  IntegerOrdinaryProducts.inverse _ _ (by decide +kernel)

def kernel0 : Fin 28→ZMod 1009 := ![27,600,402,967,307,736,778,79,486,433,651,701,850,598,825,230,552,492,951,214,924,1,0,0,0,0,0,0]
def kernel1 : Fin 28→ZMod 1009 := ![497,584,374,715,183,690,948,409,953,524,624,385,49,374,587,652,592,556,132,386,575,0,1,0,0,0,0,0]
def kernel2 : Fin 28→ZMod 1009 := ![154,698,199,553,230,848,705,144,48,600,563,896,756,483,529,51,33,136,220,559,865,0,0,1,0,0,0,0]
def kernel3 : Fin 28→ZMod 1009 := ![863,5,619,988,231,886,910,338,405,697,278,433,202,153,277,827,150,38,262,215,331,0,0,0,1,0,0,0]
def kernel4 : Fin 28→ZMod 1009 := ![416,329,755,482,408,150,438,730,897,514,926,42,670,167,509,709,448,74,714,278,539,0,0,0,0,1,0,0]
def kernel5 : Fin 28→ZMod 1009 := ![326,376,876,37,286,194,702,214,990,293,86,793,708,430,603,487,846,35,104,336,787,0,0,0,0,0,1,0]
def kernel6 : Fin 28→ZMod 1009 := ![345,161,11,241,276,104,676,587,159,378,754,271,243,151,424,289,694,878,77,660,218,0,0,0,0,0,0,1]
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

def system : MonomialSystem 14 5 3 1009 where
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
  W := 10
  hw := by decide
  budget := by decide
  lo := -12
  hi := 2
  exponent_bounds := by decide

def topColumns : Finset (Fin 28) :=
  topIndices Finset.univ 14 5 3 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 10
theorem top_ok : topColumns=({5,8,13,15,20,22,26,27}:Finset (Fin 28)) := by decide +kernel

def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  244*a^4*b^10+785*a^8*b^6+690*a^10*b^4+736*a^12*b^2+486*a^14*b^0
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-12) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (5:Fin 28)∉({8,13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (8:Fin 28)∉({13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (15:Fin 28)∉({20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (22:Fin 28)∉({26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (26:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (736:ZMod 1009)*3^0*a^12*b^2+(
    (486:ZMod 1009)*3^0*a^14*b^0+(
    (598:ZMod 1009)*3^1*a^8*b^6+(
    (230:ZMod 1009)*3^1*a^10*b^4+(
    (924:ZMod 1009)*3^2*a^4*b^10+(
    (0:ZMod 1009)*3^2*a^6*b^8+(
    (0:ZMod 1009)*3^3*a^0*b^14+(
    (0:ZMod 1009)*3^3*a^2*b^12)))))))=poly0 a b
  rw [show (736:ZMod 1009)*3^0=736 by decide,
    show (486:ZMod 1009)*3^0=486 by decide,
    show (598:ZMod 1009)*3^1=785 by decide,
    show (230:ZMod 1009)*3^1=690 by decide,
    show (924:ZMod 1009)*3^2=244 by decide,
    show (0:ZMod 1009)*3^2=0 by decide,
    show (0:ZMod 1009)*3^3=0 by decide]
  unfold poly0
  ring

def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  130*a^4*b^10+9*a^6*b^8+113*a^8*b^6+947*a^10*b^4+690*a^12*b^2+953*a^14*b^0
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-12) 2 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (5:Fin 28)∉({8,13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (8:Fin 28)∉({13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (15:Fin 28)∉({20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (22:Fin 28)∉({26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (26:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (690:ZMod 1009)*3^0*a^12*b^2+(
    (953:ZMod 1009)*3^0*a^14*b^0+(
    (374:ZMod 1009)*3^1*a^8*b^6+(
    (652:ZMod 1009)*3^1*a^10*b^4+(
    (575:ZMod 1009)*3^2*a^4*b^10+(
    (1:ZMod 1009)*3^2*a^6*b^8+(
    (0:ZMod 1009)*3^3*a^0*b^14+(
    (0:ZMod 1009)*3^3*a^2*b^12)))))))=poly1 a b
  rw [show (690:ZMod 1009)*3^0=690 by decide,
    show (953:ZMod 1009)*3^0=953 by decide,
    show (374:ZMod 1009)*3^1=113 by decide,
    show (652:ZMod 1009)*3^1=947 by decide,
    show (575:ZMod 1009)*3^2=130 by decide,
    show (1:ZMod 1009)*3^2=9 by decide,
    show (0:ZMod 1009)*3^3=0 by decide]
  unfold poly1
  ring

def poly2 (a b : ZMod 1009) : ZMod 1009 :=
  722*a^4*b^10+440*a^8*b^6+153*a^10*b^4+848*a^12*b^2+48*a^14*b^0
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b=poly2 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel2 (-12) 2 a b=poly2 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (5:Fin 28)∉({8,13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (8:Fin 28)∉({13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (15:Fin 28)∉({20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (22:Fin 28)∉({26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (26:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (848:ZMod 1009)*3^0*a^12*b^2+(
    (48:ZMod 1009)*3^0*a^14*b^0+(
    (483:ZMod 1009)*3^1*a^8*b^6+(
    (51:ZMod 1009)*3^1*a^10*b^4+(
    (865:ZMod 1009)*3^2*a^4*b^10+(
    (0:ZMod 1009)*3^2*a^6*b^8+(
    (0:ZMod 1009)*3^3*a^0*b^14+(
    (0:ZMod 1009)*3^3*a^2*b^12)))))))=poly2 a b
  rw [show (848:ZMod 1009)*3^0=848 by decide,
    show (48:ZMod 1009)*3^0=48 by decide,
    show (483:ZMod 1009)*3^1=440 by decide,
    show (51:ZMod 1009)*3^1=153 by decide,
    show (865:ZMod 1009)*3^2=722 by decide,
    show (0:ZMod 1009)*3^2=0 by decide,
    show (0:ZMod 1009)*3^3=0 by decide]
  unfold poly2
  ring

def poly3 (a b : ZMod 1009) : ZMod 1009 :=
  961*a^4*b^10+459*a^8*b^6+463*a^10*b^4+886*a^12*b^2+405*a^14*b^0
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b=poly3 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel3 (-12) 2 a b=poly3 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (5:Fin 28)∉({8,13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (8:Fin 28)∉({13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (15:Fin 28)∉({20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (22:Fin 28)∉({26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (26:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (886:ZMod 1009)*3^0*a^12*b^2+(
    (405:ZMod 1009)*3^0*a^14*b^0+(
    (153:ZMod 1009)*3^1*a^8*b^6+(
    (827:ZMod 1009)*3^1*a^10*b^4+(
    (331:ZMod 1009)*3^2*a^4*b^10+(
    (0:ZMod 1009)*3^2*a^6*b^8+(
    (0:ZMod 1009)*3^3*a^0*b^14+(
    (0:ZMod 1009)*3^3*a^2*b^12)))))))=poly3 a b
  rw [show (886:ZMod 1009)*3^0=886 by decide,
    show (405:ZMod 1009)*3^0=405 by decide,
    show (153:ZMod 1009)*3^1=459 by decide,
    show (827:ZMod 1009)*3^1=463 by decide,
    show (331:ZMod 1009)*3^2=961 by decide,
    show (0:ZMod 1009)*3^2=0 by decide,
    show (0:ZMod 1009)*3^3=0 by decide]
  unfold poly3
  ring

def poly4 (a b : ZMod 1009) : ZMod 1009 :=
  815*a^4*b^10+501*a^8*b^6+109*a^10*b^4+150*a^12*b^2+897*a^14*b^0
theorem value4_formula (a b : ZMod 1009) : system.value kernel4 a b=poly4 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel4 (-12) 2 a b=poly4 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (5:Fin 28)∉({8,13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (8:Fin 28)∉({13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (15:Fin 28)∉({20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (22:Fin 28)∉({26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (26:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (150:ZMod 1009)*3^0*a^12*b^2+(
    (897:ZMod 1009)*3^0*a^14*b^0+(
    (167:ZMod 1009)*3^1*a^8*b^6+(
    (709:ZMod 1009)*3^1*a^10*b^4+(
    (539:ZMod 1009)*3^2*a^4*b^10+(
    (0:ZMod 1009)*3^2*a^6*b^8+(
    (0:ZMod 1009)*3^3*a^0*b^14+(
    (0:ZMod 1009)*3^3*a^2*b^12)))))))=poly4 a b
  rw [show (150:ZMod 1009)*3^0=150 by decide,
    show (897:ZMod 1009)*3^0=897 by decide,
    show (167:ZMod 1009)*3^1=501 by decide,
    show (709:ZMod 1009)*3^1=109 by decide,
    show (539:ZMod 1009)*3^2=815 by decide,
    show (0:ZMod 1009)*3^2=0 by decide,
    show (0:ZMod 1009)*3^3=0 by decide]
  unfold poly4
  ring

def poly5 (a b : ZMod 1009) : ZMod 1009 :=
  27*a^0*b^14+20*a^4*b^10+281*a^8*b^6+452*a^10*b^4+194*a^12*b^2+990*a^14*b^0
theorem value5_formula (a b : ZMod 1009) : system.value kernel5 a b=poly5 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel5 (-12) 2 a b=poly5 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (5:Fin 28)∉({8,13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (8:Fin 28)∉({13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (15:Fin 28)∉({20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (22:Fin 28)∉({26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (26:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (194:ZMod 1009)*3^0*a^12*b^2+(
    (990:ZMod 1009)*3^0*a^14*b^0+(
    (430:ZMod 1009)*3^1*a^8*b^6+(
    (487:ZMod 1009)*3^1*a^10*b^4+(
    (787:ZMod 1009)*3^2*a^4*b^10+(
    (0:ZMod 1009)*3^2*a^6*b^8+(
    (1:ZMod 1009)*3^3*a^0*b^14+(
    (0:ZMod 1009)*3^3*a^2*b^12)))))))=poly5 a b
  rw [show (194:ZMod 1009)*3^0=194 by decide,
    show (990:ZMod 1009)*3^0=990 by decide,
    show (430:ZMod 1009)*3^1=281 by decide,
    show (487:ZMod 1009)*3^1=452 by decide,
    show (787:ZMod 1009)*3^2=20 by decide,
    show (0:ZMod 1009)*3^2=0 by decide,
    show (1:ZMod 1009)*3^3=27 by decide,
    show (0:ZMod 1009)*3^3=0 by decide]
  unfold poly5
  ring

def poly6 (a b : ZMod 1009) : ZMod 1009 :=
  27*a^2*b^12+953*a^4*b^10+453*a^8*b^6+867*a^10*b^4+104*a^12*b^2+159*a^14*b^0
theorem value6_formula (a b : ZMod 1009) : system.value kernel6 a b=poly6 a b := by
  change homogeneousTopLinear topColumns 5 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel6 (-12) 2 a b=poly6 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (5:Fin 28)∉({8,13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (8:Fin 28)∉({13,15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (13:Fin 28)∉({15,20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (15:Fin 28)∉({20,22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (20:Fin 28)∉({22,26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (22:Fin 28)∉({26,27}:Finset (Fin 28))),
    Finset.sum_insert (by decide : (26:Fin 28)∉({27}:Finset (Fin 28))),
    Finset.sum_singleton]
  change (104:ZMod 1009)*3^0*a^12*b^2+(
    (159:ZMod 1009)*3^0*a^14*b^0+(
    (151:ZMod 1009)*3^1*a^8*b^6+(
    (289:ZMod 1009)*3^1*a^10*b^4+(
    (218:ZMod 1009)*3^2*a^4*b^10+(
    (0:ZMod 1009)*3^2*a^6*b^8+(
    (0:ZMod 1009)*3^3*a^0*b^14+(
    (1:ZMod 1009)*3^3*a^2*b^12)))))))=poly6 a b
  rw [show (104:ZMod 1009)*3^0=104 by decide,
    show (159:ZMod 1009)*3^0=159 by decide,
    show (151:ZMod 1009)*3^1=453 by decide,
    show (289:ZMod 1009)*3^1=867 by decide,
    show (218:ZMod 1009)*3^2=953 by decide,
    show (0:ZMod 1009)*3^2=0 by decide,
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
    ∃ (sys : MonomialSystem 14 5 3 1009) (z : Fin sys.N→ZMod 1009),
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
    (hj : (exceptional (centeredLabels 14) (centeredLabels 5) F G).card≤1)
    (hD : G.M=3*F.M) : False :=
  no_centered_of_projective_exclusion 14 5 3 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK14L5D3

#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.value1_formula
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.value2_formula
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.kernel3_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.value3_formula
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.kernel4_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.value4_formula
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.kernel5_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.value5_formula
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.kernel6_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.value6_formula
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK14L5D3.no_centered
