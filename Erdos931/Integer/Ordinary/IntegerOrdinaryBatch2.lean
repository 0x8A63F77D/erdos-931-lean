module
public import Erdos931.Integer.Ordinary.IntegerOrdinaryCover
public import Erdos931.Integer.Ordinary.IntegerOrdinaryProducts
public import Erdos931.Integer.Ordinary.IntegerOrdinaryPortSample

@[expose] public section

/-! Frozen ordinary 9+5, integer slope 2: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK9L5D2
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def cols : Fin 16→Col 3 :=
  ![⟨0,0,0,by decide⟩,
    ⟨2,0,0,by decide⟩,
    ⟨4,0,0,by decide⟩,
    ⟨0,2,0,by decide⟩,
    ⟨0,0,1,by decide⟩,
    ⟨2,0,1,by decide⟩,
    ⟨4,0,1,by decide⟩,
    ⟨0,2,1,by decide⟩,
    ⟨0,0,2,by decide⟩,
    ⟨2,0,2,by decide⟩,
    ⟨4,0,2,by decide⟩,
    ⟨0,2,2,by decide⟩,
    ⟨0,0,3,by decide⟩,
    ⟨2,0,3,by decide⟩,
    ⟨4,0,3,by decide⟩,
    ⟨0,2,3,by decide⟩]
def coverRows0 : List (List ℤ) :=
  [[1, 0, 0, 0, 2304, 0, 0, 0, 5308416, 0, 0, 0, 12230590464, 0, 0, 0],
   [1, 0, 0, 4, -1536, 0, 0, -6144, 2359296, 0, 0, 9437184, -3623878656, 0, 0, -14495514624],
   [1, 0, 0, 16, 384, 0, 0, 6144, 147456, 0, 0, 2359296, 56623104, 0, 0, 905969664],
   [1, 4, 16, 0, -2880, -11520, -46080, 0, 8294400, 33177600, 132710400, 0, -23887872000, -95551488000, -382205952000, 0]]
def coverRows4 : List (List ℤ) :=
  [[1, 4, 16, 4, 1920, 7680, 30720, 7680, 3686400, 14745600, 58982400, 14745600, 7077888000, 28311552000, 113246208000, 28311552000],
   [1, 4, 16, 16, -480, -1920, -7680, -7680, 230400, 921600, 3686400, 3686400, -110592000, -442368000, -1769472000, -1769472000],
   [1, 16, 256, 0, 5760, 92160, 1474560, 0, 33177600, 530841600, 8493465600, 0, 191102976000, 3057647616000, 48922361856000, 0],
   [1, 16, 256, 4, -3840, -61440, -983040, -15360, 14745600, 235929600, 3774873600, 58982400, -56623104000, -905969664000, -14495514624000, -226492416000]]
def coverRows8 : List (List ℤ) :=
  [[1, 16, 256, 16, 960, 15360, 245760, 15360, 921600, 14745600, 235929600, 14745600, 884736000, 14155776000, 226492416000, 14155776000],
   [1, 36, 1296, 0, -20160, -725760, -26127360, 0, 406425600, 14631321600, 526727577600, 0, -8193540096000, -294967443456000, -10618827964416000, 0],
   [1, 36, 1296, 4, 13440, 483840, 17418240, 53760, 180633600, 6502809600, 234101145600, 722534400, 2427715584000, 87397761024000, 3146319396864000, 9710862336000],
   [1, 36, 1296, 16, -3360, -120960, -4354560, -53760, 11289600, 406425600, 14631321600, 180633600, -37933056000, -1365590016000, -49161240576000, -606928896000]]
def coverRows12 : List (List ℤ) :=
  [[1, 64, 4096, 0, 161280, 10321920, 660602880, 0, 26011238400, 1664719257600, 106542032486400, 0, 4195092529152000, 268485921865728000, 17183098999406592000, 0],
   [1, 64, 4096, 4, -107520, -6881280, -440401920, -430080, 11560550400, 739875225600, 47352014438400, 46242201600, -1242990379008000, -79551384256512000, -5091288592416768000, -4971961516032000],
   [1, 64, 4096, 16, 26880, 1720320, 110100480, 430080, 722534400, 46242201600, 2959500902400, 11560550400, 19421724672000, 1242990379008000, 79551384256512000, 310747594752000]]
def coverRows : List (List ℤ) :=
  [coverRows0, coverRows4, coverRows8, coverRows12].flatten
def rowMatrix : Matrix (Fin 15) (Fin 16) ℤ :=
  IntegerOrdinaryCover.matrix coverRows (by decide +kernel)
def coverTable : Fin 45→List (Fin 15×ℚ) :=
  IntegerOrdinaryCover.table [[(14,(1:ℚ))],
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
    [(14,(1:ℚ))]] (by decide +kernel)
def comb (a : Need) : List (Fin 15×ℚ) :=
  coverTable ⟨(a.i*5+a.j)%45,Nat.mod_lt _ (by decide)⟩
theorem exactCover_ok : homogeneousCoverCheck 9 5 1 1 cols rowMatrix comb=true := by
  exact IntegerOrdinaryCover.of_rep _ _ cols coverRows comb (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pivot : Fin 15 ⊕ Fin 1 ≃ Fin 16 := finSumFinEquiv
def inverse : Matrix (Fin 15) (Fin 15) (ZMod 1009) :=
  !![439, 951, 554, 672, 456, 841, 361, 302, 624, 541, 41, 371, 357, 809, 754;
    772, 33, 634, 815, 2, 353, 791, 488, 499, 169, 216, 176, 289, 861, 965;
    831, 435, 535, 119, 477, 912, 164, 772, 856, 55, 688, 945, 913, 906, 473;
    930, 289, 918, 158, 382, 545, 949, 869, 166, 905, 123, 181, 684, 313, 660;
    675, 215, 273, 328, 97, 80, 494, 834, 723, 427, 431, 390, 728, 941, 427;
    404, 177, 779, 348, 671, 778, 704, 796, 723, 89, 560, 833, 284, 66, 860;
    538, 770, 697, 749, 532, 508, 374, 669, 657, 552, 183, 763, 691, 28, 361;
    348, 714, 446, 551, 514, 300, 298, 973, 250, 148, 946, 305, 140, 927, 203;
    637, 762, 976, 229, 451, 210, 541, 434, 626, 370, 169, 768, 903, 1001, 1004;
    106, 937, 802, 458, 482, 620, 342, 805, 386, 291, 388, 232, 766, 152, 296;
    926, 583, 967, 723, 811, 920, 830, 991, 42, 776, 45, 923, 208, 352, 993;
    217, 513, 861, 445, 97, 421, 162, 867, 895, 351, 133, 31, 469, 234, 358;
    231, 951, 195, 543, 885, 163, 819, 394, 574, 576, 945, 102, 411, 448, 835;
    389, 700, 70, 798, 776, 339, 855, 191, 822, 713, 294, 862, 990, 445, 837;
    777, 435, 807, 402, 871, 612, 660, 883, 335, 956, 136, 728, 478, 374, 627]
theorem inverse_ok : inverse*reduceMat 1009 (pivotBlock rowMatrix pivot)=1 :=
  IntegerOrdinaryProducts.inverse _ _ (by decide +kernel)

def kernel0 : Fin 16→ZMod 1009 := ![501,286,139,134,147,227,646,510,67,343,338,715,405,684,242,1]
private def productVectors : List (Fin 16 → ZMod 1009) := [kernel0]

private theorem productVectors_ok :
    ∀ z ∈ productVectors, reduceMat 1009 rowMatrix *ᵥ z = 0 :=
  IntegerOrdinaryProducts.kernels _ _ (by decide +kernel)

theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 :=
  IntegerOrdinaryProducts.kernelAt productVectors_ok 0 (by decide)

def system : MonomialSystem 9 5 2 1009 where
  n := 3
  N := 16
  R := 15
  free := 1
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
  W := 4
  hw := by decide
  budget := by decide
  lo := -12
  hi := 2
  exponent_bounds := by decide

def topColumns : Finset (Fin 16) :=
  topIndices Finset.univ 9 5 2 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 4
theorem top_ok : topColumns=({2,3,6,7,10,11,14,15}:Finset (Fin 16)) := by decide +kernel

def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  927*a^0*b^14+8*a^2*b^12+343*a^4*b^10+842*a^6*b^8+283*a^8*b^6+11*a^10*b^4+139*a^12*b^2+134*a^14*b^0
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 5 2
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-12) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (2:Fin 16)∉({3,6,7,10,11,14,15}:Finset (Fin 16))),
    Finset.sum_insert (by decide : (3:Fin 16)∉({6,7,10,11,14,15}:Finset (Fin 16))),
    Finset.sum_insert (by decide : (6:Fin 16)∉({7,10,11,14,15}:Finset (Fin 16))),
    Finset.sum_insert (by decide : (7:Fin 16)∉({10,11,14,15}:Finset (Fin 16))),
    Finset.sum_insert (by decide : (10:Fin 16)∉({11,14,15}:Finset (Fin 16))),
    Finset.sum_insert (by decide : (11:Fin 16)∉({14,15}:Finset (Fin 16))),
    Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),
    Finset.sum_singleton]
  change (139:ZMod 1009)*2^0*a^12*b^2+(
    (134:ZMod 1009)*2^0*a^14*b^0+(
    (646:ZMod 1009)*2^1*a^8*b^6+(
    (510:ZMod 1009)*2^1*a^10*b^4+(
    (338:ZMod 1009)*2^2*a^4*b^10+(
    (715:ZMod 1009)*2^2*a^6*b^8+(
    (242:ZMod 1009)*2^3*a^0*b^14+(
    (1:ZMod 1009)*2^3*a^2*b^12)))))))=poly0 a b
  rw [show (139:ZMod 1009)*2^0=139 by decide,
    show (134:ZMod 1009)*2^0=134 by decide,
    show (646:ZMod 1009)*2^1=283 by decide,
    show (510:ZMod 1009)*2^1=11 by decide,
    show (338:ZMod 1009)*2^2=343 by decide,
    show (715:ZMod 1009)*2^2=842 by decide,
    show (242:ZMod 1009)*2^3=927 by decide,
    show (1:ZMod 1009)*2^3=8 by decide]
  unfold poly0
  ring

def pointCheck (t : ZMod 1009) : Bool := decide (poly0 t 1≠0)
private theorem group0 : groupCheck pointCheck 0=true := by decide +kernel
private theorem group1 : groupCheck pointCheck 1=true := by decide +kernel
private theorem group2 : groupCheck pointCheck 2=true := by decide +kernel
private theorem group3 : groupCheck pointCheck 3=true := by decide +kernel
theorem affine_nonzero (t : ZMod 1009) : poly0 t 1≠0 :=
  of_decide_eq_true (affine_of_groups pointCheck group0 group1 group2 group3 t)
theorem infinity_nonzero : system.value kernel0 1 0≠0 := by rw [value0_formula]; decide

theorem projective_covered : ∀ a b : ZMod 1009,a≠0 ∨ b≠0 →
    ∃ (sys : MonomialSystem 9 5 2 1009) (z : Fin sys.N→ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  apply coverage_from_representatives
  · intro t
    refine ⟨system,kernel0,kernel0_ok,?_⟩
    rw [value0_formula]
    exact affine_nonzero t
  · exact ⟨system,kernel0,kernel0_ok,infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels 9) (centeredLabels 5) F G).card≤1)
    (hD : G.M=2*F.M) : False :=
  no_centered_of_projective_exclusion 9 5 2 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK9L5D2

#print axioms Conjectures.Erdos.P931.IntegerK9L5D2.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK9L5D2.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK9L5D2.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK9L5D2.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK9L5D2.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK9L5D2.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK9L5D2.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK9L5D2.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK9L5D2.no_centered



/-! Frozen ordinary 16+4, integer slope 4: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK16L4D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def cols : Fin 17→Col 3 :=
  ![⟨0,0,0,by decide⟩,
    ⟨2,0,0,by decide⟩,
    ⟨4,0,0,by decide⟩,
    ⟨6,0,0,by decide⟩,
    ⟨8,0,0,by decide⟩,
    ⟨10,0,0,by decide⟩,
    ⟨12,0,0,by decide⟩,
    ⟨0,2,0,by decide⟩,
    ⟨2,2,0,by decide⟩,
    ⟨4,2,0,by decide⟩,
    ⟨1,1,1,by decide⟩,
    ⟨3,1,1,by decide⟩,
    ⟨5,1,1,by decide⟩,
    ⟨0,0,2,by decide⟩,
    ⟨2,0,2,by decide⟩,
    ⟨4,0,2,by decide⟩,
    ⟨6,0,2,by decide⟩]
def coverRows0 : List (List ℤ) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 416179814400, 416179814400, 416179814400, 173205637914018447360000, 173205637914018447360000, 173205637914018447360000, 173205637914018447360000],
   [1, 1, 1, 1, 1, 1, 1, 9, 9, 9, -416179814400, -416179814400, -416179814400, 19245070879335383040000, 19245070879335383040000, 19245070879335383040000, 19245070879335383040000],
   [1, 9, 81, 729, 6561, 59049, 531441, 1, 9, 81, -1605264998400, -14447384985600, -130026464870400, 286319523898683555840000, 2576875715088152002560000, 23191881435793368023040000, 208726932922140312207360000],
   [1, 9, 81, 729, 6561, 59049, 531441, 9, 81, 729, 1605264998400, 14447384985600, 130026464870400, 31813280433187061760000, 286319523898683555840000, 2576875715088152002560000, 23191881435793368023040000]]
def coverRows4 : List (List ℤ) :=
  [[1, 25, 625, 15625, 390625, 9765625, 244140625, 1, 25, 625, 4459069440000, 111476736000000, 2786918400000000, 795332010829676544000000, 19883300270741913600000000, 497082506768547840000000000, 12427062669213696000000000000],
   [1, 25, 625, 15625, 390625, 9765625, 244140625, 9, 225, 5625, -4459069440000, -111476736000000, -2786918400000000, 88370223425519616000000, 2209255585637990400000000, 55231389640949760000000000, 1380784741023744000000000000],
   [1, 49, 2401, 117649, 5764801, 282475249, 13841287201, 1, 49, 2401, -13733933875200, -672962759884800, -32975175234355200, 3849406932415634472960000, 188620939688366089175040000, 9242426044729938369576960000, 452878876191766980109271040000],
   [1, 49, 2401, 117649, 5764801, 282475249, 13841287201, 9, 441, 21609, 13733933875200, 672962759884800, 32975175234355200, 427711881379514941440000, 20957882187596232130560000, 1026936227192215374397440000, 50319875132418553345474560000]]
def coverRows8 : List (List ℤ) :=
  [[1, 81, 6561, 531441, 43046721, 3486784401, 282429536481, 1, 81, 6561, 52973744947200, 4290873340723200, 347560740598579200, 34644662391740710256640000, 2806217653730997530787840000, 227303629952210799993815040000, 18411594026129074799499018240000],
   [1, 81, 6561, 531441, 43046721, 3486784401, 282429536481, 9, 729, 59049, -52973744947200, -4290873340723200, -347560740598579200, 3849406932415634472960000, 311801961525666392309760000, 25255958883578977777090560000, 2045732669569897199944335360000],
   [1, 121, 14641, 1771561, 214358881, 25937424601, 3138428376721, 1, 121, 14641, -280564649164800, -33948322548940800, -4107747028421836800, 650549771578242225930240000, 78716522360967309337559040000, 9524699205677044429844643840000, 1152488603886922376011201904640000],
   [1, 121, 14641, 1771561, 214358881, 25937424601, 3138428376721, 9, 1089, 131769, 280564649164800, 33948322548940800, 4107747028421836800, 72283307953138025103360000, 8746280262329701037506560000, 1058299911741893825538293760000, 128054289320769152890133544960000]]
def coverRows12 : List (List ℤ) :=
  [[1, 169, 28561, 4826809, 815730721, 137858491849, 23298085122481, 1, 169, 28561, 2321034824908800, 392254885409587200, 66291075634220236800, 31876938807333869070581760000, 5387202658439423872928317440000, 910437249276262634524885647360000, 153863895127688385234705674403840000],
   [1, 169, 28561, 4826809, 815730721, 137858491849, 23298085122481, 9, 1521, 257049, -2321034824908800, -392254885409587200, -66291075634220236800, 3541882089703763230064640000, 598578073159935985880924160000, 101159694364029181613876183040000, 17095988347520931692745074933760000],
   [1, 225, 50625, 11390625, 2562890625, 576650390625, 129746337890625, 1, 225, 50625, -40171756584960000, -9038645231616000000, -2033695177113600000000, 7172311231650120540880896000000, 1613770027121277121698201600000000, 363098256102287352382095360000000000, 81697107623014654285971456000000000000],
   [1, 225, 50625, 11390625, 2562890625, 576650390625, 129746337890625, 9, 2025, 455625, 40171756584960000, 9038645231616000000, 2033695177113600000000, 796923470183346726764544000000, 179307780791253013522022400000000, 40344250678031928042455040000000000, 9077456402557183809552384000000000000]]
def coverRows : List (List ℤ) :=
  [coverRows0, coverRows4, coverRows8, coverRows12].flatten
def rowMatrix : Matrix (Fin 16) (Fin 17) ℤ :=
  IntegerOrdinaryCover.matrix coverRows (by decide +kernel)
def coverTable : Fin 64→List (Fin 16×ℚ) :=
  IntegerOrdinaryCover.table [[(15,(1:ℚ))],
    [(14,(1:ℚ))],
    [(14,(1:ℚ))],
    [(15,(1:ℚ))],
    [(13,(1:ℚ))],
    [(12,(1:ℚ))],
    [(12,(1:ℚ))],
    [(13,(1:ℚ))],
    [(11,(1:ℚ))],
    [(10,(1:ℚ))],
    [(10,(1:ℚ))],
    [(11,(1:ℚ))],
    [(9,(1:ℚ))],
    [(8,(1:ℚ))],
    [(8,(1:ℚ))],
    [(9,(1:ℚ))],
    [(7,(1:ℚ))],
    [(6,(1:ℚ))],
    [(6,(1:ℚ))],
    [(7,(1:ℚ))],
    [(5,(1:ℚ))],
    [(4,(1:ℚ))],
    [(4,(1:ℚ))],
    [(5,(1:ℚ))],
    [(3,(1:ℚ))],
    [(2,(1:ℚ))],
    [(2,(1:ℚ))],
    [(3,(1:ℚ))],
    [(1,(1:ℚ))],
    [(0,(1:ℚ))],
    [(0,(1:ℚ))],
    [(1,(1:ℚ))],
    [(1,(1:ℚ))],
    [(0,(1:ℚ))],
    [(0,(1:ℚ))],
    [(1,(1:ℚ))],
    [(3,(1:ℚ))],
    [(2,(1:ℚ))],
    [(2,(1:ℚ))],
    [(3,(1:ℚ))],
    [(5,(1:ℚ))],
    [(4,(1:ℚ))],
    [(4,(1:ℚ))],
    [(5,(1:ℚ))],
    [(7,(1:ℚ))],
    [(6,(1:ℚ))],
    [(6,(1:ℚ))],
    [(7,(1:ℚ))],
    [(9,(1:ℚ))],
    [(8,(1:ℚ))],
    [(8,(1:ℚ))],
    [(9,(1:ℚ))],
    [(11,(1:ℚ))],
    [(10,(1:ℚ))],
    [(10,(1:ℚ))],
    [(11,(1:ℚ))],
    [(13,(1:ℚ))],
    [(12,(1:ℚ))],
    [(12,(1:ℚ))],
    [(13,(1:ℚ))],
    [(15,(1:ℚ))],
    [(14,(1:ℚ))],
    [(14,(1:ℚ))],
    [(15,(1:ℚ))]] (by decide +kernel)
def comb (a : Need) : List (Fin 16×ℚ) :=
  coverTable ⟨(a.i*4+a.j)%64,Nat.mod_lt _ (by decide)⟩
theorem exactCover_ok : homogeneousCoverCheck 16 4 1 1 cols rowMatrix comb=true := by
  exact IntegerOrdinaryCover.of_rep _ _ cols coverRows comb (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def pivot : Fin 16 ⊕ Fin 1 ≃ Fin 17 := finSumFinEquiv
def inverse : Matrix (Fin 16) (Fin 16) (ZMod 1009) :=
  !![627, 679, 310, 247, 468, 893, 350, 7, 371, 968, 232, 525, 953, 144, 600, 699;
    629, 605, 703, 346, 566, 252, 347, 892, 205, 565, 282, 481, 900, 680, 404, 215;
    464, 441, 126, 441, 953, 861, 467, 497, 54, 772, 841, 71, 167, 880, 964, 73;
    156, 84, 700, 376, 405, 904, 157, 911, 123, 865, 522, 90, 81, 253, 883, 553;
    913, 706, 140, 259, 153, 968, 819, 281, 539, 736, 403, 387, 499, 901, 570, 807;
    198, 175, 235, 543, 844, 390, 830, 96, 577, 463, 152, 792, 282, 345, 918, 223;
    792, 424, 671, 347, 762, 263, 942, 354, 841, 609, 212, 629, 564, 684, 261, 726;
    201, 182, 508, 280, 403, 827, 857, 470, 28, 124, 989, 3, 386, 390, 790, 625;
    375, 522, 471, 463, 102, 982, 321, 732, 690, 156, 743, 105, 478, 283, 856, 793;
    872, 649, 414, 73, 75, 447, 137, 815, 894, 716, 506, 230, 924, 498, 214, 608;
    673, 246, 934, 285, 811, 997, 55, 629, 887, 982, 934, 324, 26, 63, 725, 510;
    348, 162, 168, 660, 147, 34, 17, 143, 370, 138, 874, 742, 861, 989, 242, 159;
    833, 517, 779, 107, 935, 197, 318, 521, 781, 445, 639, 671, 688, 1004, 72, 574;
    784, 890, 46, 84, 257, 622, 930, 70, 671, 486, 932, 87, 921, 47, 504, 741;
    534, 257, 595, 250, 628, 545, 16, 430, 927, 35, 403, 671, 522, 725, 411, 114;
    336, 134, 555, 30, 991, 442, 893, 580, 731, 944, 591, 463, 165, 155, 783, 279]
theorem inverse_ok : inverse*reduceMat 1009 (pivotBlock rowMatrix pivot)=1 :=
  IntegerOrdinaryProducts.inverse _ _ (by decide +kernel)

def kernel0 : Fin 17→ZMod 1009 := ![685,57,60,176,159,729,259,188,331,830,836,608,679,620,671,79,1]
private def productVectors : List (Fin 17 → ZMod 1009) := [kernel0]

private theorem productVectors_ok :
    ∀ z ∈ productVectors, reduceMat 1009 rowMatrix *ᵥ z = 0 :=
  IntegerOrdinaryProducts.kernels _ _ (by decide +kernel)

theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 :=
  IntegerOrdinaryProducts.kernelAt productVectors_ok 0 (by decide)

def system : MonomialSystem 16 4 4 1009 where
  n := 3
  N := 17
  R := 16
  free := 1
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
  W := 12
  hw := by decide
  budget := by decide
  lo := -6
  hi := 2
  exponent_bounds := by decide

def topColumns : Finset (Fin 17) :=
  topIndices Finset.univ 16 4 4 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 12
theorem top_ok : topColumns=({6,9,12,16}:Finset (Fin 17)) := by decide +kernel

def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  16*a^0*b^8+698*a^4*b^4+259*a^6*b^2+830*a^8*b^0
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 4 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-6) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (6:Fin 17)∉({9,12,16}:Finset (Fin 17))),
    Finset.sum_insert (by decide : (9:Fin 17)∉({12,16}:Finset (Fin 17))),
    Finset.sum_insert (by decide : (12:Fin 17)∉({16}:Finset (Fin 17))),
    Finset.sum_singleton]
  change (259:ZMod 1009)*4^0*a^6*b^2+(
    (830:ZMod 1009)*4^0*a^8*b^0+(
    (679:ZMod 1009)*4^1*a^4*b^4+(
    (1:ZMod 1009)*4^2*a^0*b^8)))=poly0 a b
  rw [show (259:ZMod 1009)*4^0=259 by decide,
    show (830:ZMod 1009)*4^0=830 by decide,
    show (679:ZMod 1009)*4^1=698 by decide,
    show (1:ZMod 1009)*4^2=16 by decide]
  unfold poly0
  ring

def pointCheck (t : ZMod 1009) : Bool := decide (poly0 t 1≠0)
private theorem group0 : groupCheck pointCheck 0=true := by decide +kernel
private theorem group1 : groupCheck pointCheck 1=true := by decide +kernel
private theorem group2 : groupCheck pointCheck 2=true := by decide +kernel
private theorem group3 : groupCheck pointCheck 3=true := by decide +kernel
theorem affine_nonzero (t : ZMod 1009) : poly0 t 1≠0 :=
  of_decide_eq_true (affine_of_groups pointCheck group0 group1 group2 group3 t)
theorem infinity_nonzero : system.value kernel0 1 0≠0 := by rw [value0_formula]; decide

theorem projective_covered : ∀ a b : ZMod 1009,a≠0 ∨ b≠0 →
    ∃ (sys : MonomialSystem 16 4 4 1009) (z : Fin sys.N→ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  apply coverage_from_representatives
  · intro t
    refine ⟨system,kernel0,kernel0_ok,?_⟩
    rw [value0_formula]
    exact affine_nonzero t
  · exact ⟨system,kernel0,kernel0_ok,infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels 16) (centeredLabels 4) F G).card≤1)
    (hD : G.M=4*F.M) : False :=
  no_centered_of_projective_exclusion 16 4 4 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK16L4D4

#print axioms Conjectures.Erdos.P931.IntegerK16L4D4.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK16L4D4.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK16L4D4.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK16L4D4.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK16L4D4.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK16L4D4.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK16L4D4.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK16L4D4.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK16L4D4.no_centered



/-! Frozen ordinary 17+3, integer slope 6: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK17L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def cols : Fin 17→Col 3 :=
  ![⟨1,0,0,by decide⟩,
    ⟨3,0,0,by decide⟩,
    ⟨5,0,0,by decide⟩,
    ⟨7,0,0,by decide⟩,
    ⟨9,0,0,by decide⟩,
    ⟨11,0,0,by decide⟩,
    ⟨13,0,0,by decide⟩,
    ⟨1,2,0,by decide⟩,
    ⟨1,0,1,by decide⟩,
    ⟨3,0,1,by decide⟩,
    ⟨5,0,1,by decide⟩,
    ⟨7,0,1,by decide⟩,
    ⟨9,0,1,by decide⟩,
    ⟨1,0,2,by decide⟩,
    ⟨3,0,2,by decide⟩,
    ⟨5,0,2,by decide⟩,
    ⟨1,0,3,by decide⟩]
def coverRows0 : List (List ℤ) :=
  [[2, 8, 32, 128, 512, 2048, 8192, 0, 59929893273600, 239719573094400, 958878292377600, 3835513169510400, 15342052678041600, 1795796053892543262228480000, 7183184215570173048913920000, 28732736862280692195655680000, 53810932925466075774111792249176064000000],
   [2, 8, 32, 128, 512, 2048, 8192, 8, -29964946636800, -119859786547200, -479439146188800, -1917756584755200, -7671026339020800, 448949013473135815557120000, 1795796053892543262228480000, 7183184215570173048913920000, -6726366615683259471763974031147008000000],
   [4, 64, 1024, 16384, 262144, 4194304, 67108864, 0, -171228266496000, -2739652263936000, -43834436222976000, -701350979567616000, -11221615673081856000, 7329779811806299029504000000, 117276476988900784472064000000, 1876423631822412551553024000000, -313766372743242424338844269674496000000000],
   [4, 64, 1024, 16384, 262144, 4194304, 67108864, 16, 85614133248000, 1369826131968000, 21917218111488000, 350675489783808000, 5610807836540928000, 1832444952951574757376000000, 29319119247225196118016000000, 469105907955603137888256000000, 39220796592905303042355533709312000000000]]
def coverRows4 : List (List ℤ) :=
  [[6, 216, 7776, 279936, 10077696, 362797056, 13060694016, 0, 470877732864000, 16951598383104000, 610257541791744000, 21969271504502784000, 790893774162100224000, 36954306551190090940416000000, 1330355035842843273854976000000, 47892781290342357858779136000000, 2900160014730942130520845298171904000000000],
   [6, 216, 7776, 279936, 10077696, 362797056, 13060694016, 24, -235438866432000, -8475799191552000, -305128770895872000, -10984635752251392000, -395446887081050112000, 9238576637797522735104000000, 332588758960710818463744000000, 11973195322585589464694784000000, -362520001841367766315105662271488000000000],
   [8, 512, 32768, 2097152, 134217728, 8589934592, 549755813888, 0, -1506808745164800, -96435759690547200, -6171888620195020800, -395000871692481331200, -25280055788318805196800, 283809074313139898422394880000, 18163780756040953499033272320000, 1162481968386621023938129428480000, -53455749391520725349760220535904534528000000],
   [8, 512, 32768, 2097152, 134217728, 8589934592, 549755813888, 32, 753404372582400, 48217879845273600, 3085944310097510400, 197500435846240665600, 12640027894159402598400, 70952268578284974605598720000, 4540945189010238374758318080000, 290620492096655255984532357120000, 6681968673940090668720027566988066816000000]]
def coverRows8 : List (List ℤ) :=
  [[10, 1000, 100000, 10000000, 1000000000, 100000000000, 10000000000000, 0, 6121410527232000, 612141052723200000, 61214105272320000000, 6121410527232000000000, 612141052723200000000000, 3747166684290675221358182400000, 374716668429067522135818240000000, 37471666842906752213581824000000000, 2293794558850996749871546963230122311680000000],
   [10, 1000, 100000, 10000000, 1000000000, 100000000000, 10000000000000, 40, -3060705263616000, -306070526361600000, -30607052636160000000, -3060705263616000000000, -306070526361600000000000, 936791671072668805339545600000, 93679167107266880533954560000000, 9367916710726688053395456000000000, -286724319856374593733943370403765288960000000],
   [12, 1728, 248832, 35831808, 5159780352, 743008370688, 106993205379072, 0, -34279898952499200, -4936305449159884800, -710827984679023411200, -102359229793779371212800, -14739729090304229454643200, 97925956016129645784827166720000, 14101337666322668993015112007680000, 2030592623950464334994176129105920000, -279740989754983781406556660760153583255552000000],
   [12, 1728, 248832, 35831808, 5159780352, 743008370688, 106993205379072, 48, 17139949476249600, 2468152724579942400, 355413992339511705600, 51179614896889685606400, 7369864545152114727321600, 24481489004032411446206791680000, 3525334416580667248253778001920000, 507648155987616083748544032276480000, 34967623719372972675819582595019197906944000000]]
def coverRows12 : List (List ℤ) :=
  [[14, 2744, 537824, 105413504, 20661046784, 4049565169664, 793714773254144, 0, 299949115834368000, 58790026703536128000, 11522845233893081088000, 2258477665843043893248000, 442661622505236603076608000, 6426390863558508004629282816000000, 1259572609257467568907339431936000000, 246876231414463643505838528659456000000, 137685018395031079911039606467888091758592000000000],
   [14, 2744, 537824, 105413504, 20661046784, 4049565169664, 793714773254144, 56, -149974557917184000, -29395013351768064000, -5761422616946540544000, -1129238832921521946624000, -221330811252618301538304000, 1606597715889627001157320704000000, 314893152314366892226834857984000000, 61719057853615910876459632164864000000, -17210627299378884988879950808486011469824000000000],
   [16, 4096, 1048576, 268435456, 68719476736, 17592186044416, 4503599627370496, 0, -5484783832399872000, -1404104661094367232000, -359450793240158011392000, -92019403069480450916352000, -23556967185786995434586112000, 1880178355509689199068681601024000000, 481325659010480434961582489862144000000, 123219368706682991350165117404708864000000, -644523240395482632360706546391393855820791808000000000],
   [16, 4096, 1048576, 268435456, 68719476736, 17592186044416, 4503599627370496, 64, 2742391916199936000, 702052330547183616000, 179725396620079005696000, 46009701534740225458176000, 11778483592893497717293056000, 470044588877422299767170400256000000, 120331414752620108740395622465536000000, 30804842176670747837541279351177216000000, 80565405049435329045088318298924231977598976000000000]]
def coverRows : List (List ℤ) :=
  [coverRows0, coverRows4, coverRows8, coverRows12].flatten
def rowMatrix : Matrix (Fin 16) (Fin 17) ℤ :=
  IntegerOrdinaryCover.matrix coverRows (by decide +kernel)
def coverTable : Fin 51→List (Fin 16×ℚ) :=
  IntegerOrdinaryCover.table [[(15,(-1:ℚ))],
    [(14,(-1:ℚ))],
    [(15,(-1:ℚ))],
    [(13,(-1:ℚ))],
    [(12,(-1:ℚ))],
    [(13,(-1:ℚ))],
    [(11,(-1:ℚ))],
    [(10,(-1:ℚ))],
    [(11,(-1:ℚ))],
    [(9,(-1:ℚ))],
    [(8,(-1:ℚ))],
    [(9,(-1:ℚ))],
    [(7,(-1:ℚ))],
    [(6,(-1:ℚ))],
    [(7,(-1:ℚ))],
    [(5,(-1:ℚ))],
    [(4,(-1:ℚ))],
    [(5,(-1:ℚ))],
    [(3,(-1:ℚ))],
    [(2,(-1:ℚ))],
    [(3,(-1:ℚ))],
    [(1,(-1:ℚ))],
    [(0,(-1:ℚ))],
    [(1,(-1:ℚ))],
    [],
    [],
    [],
    [(1,(1:ℚ))],
    [(0,(1:ℚ))],
    [(1,(1:ℚ))],
    [(3,(1:ℚ))],
    [(2,(1:ℚ))],
    [(3,(1:ℚ))],
    [(5,(1:ℚ))],
    [(4,(1:ℚ))],
    [(5,(1:ℚ))],
    [(7,(1:ℚ))],
    [(6,(1:ℚ))],
    [(7,(1:ℚ))],
    [(9,(1:ℚ))],
    [(8,(1:ℚ))],
    [(9,(1:ℚ))],
    [(11,(1:ℚ))],
    [(10,(1:ℚ))],
    [(11,(1:ℚ))],
    [(13,(1:ℚ))],
    [(12,(1:ℚ))],
    [(13,(1:ℚ))],
    [(15,(1:ℚ))],
    [(14,(1:ℚ))],
    [(15,(1:ℚ))]] (by decide +kernel)
def comb (a : Need) : List (Fin 16×ℚ) :=
  coverTable ⟨(a.i*3+a.j)%51,Nat.mod_lt _ (by decide)⟩
theorem exactCover_ok : homogeneousCoverCheck 17 3 1 1 cols rowMatrix comb=true := by
  exact IntegerOrdinaryCover.direct _ _ _ _ cols coverRows comb (by decide +kernel)

def pivot : Fin 16 ⊕ Fin 1 ≃ Fin 17 := finSumFinEquiv
def inverse : Matrix (Fin 16) (Fin 16) (ZMod 1009) :=
  !![22, 221, 764, 982, 551, 181, 203, 392, 596, 405, 935, 145, 189, 330, 214, 452;
    99, 61, 129, 768, 709, 78, 1007, 115, 287, 680, 653, 194, 568, 723, 164, 24;
    19, 932, 303, 261, 922, 83, 103, 811, 443, 104, 433, 676, 467, 176, 154, 43;
    456, 665, 846, 448, 115, 844, 210, 617, 478, 575, 512, 466, 712, 341, 674, 569;
    866, 416, 237, 482, 81, 954, 747, 225, 975, 292, 460, 497, 191, 530, 199, 104;
    501, 611, 572, 77, 572, 530, 727, 140, 346, 269, 76, 172, 253, 891, 992, 703;
    275, 36, 589, 841, 558, 865, 931, 634, 974, 508, 319, 541, 165, 723, 926, 815;
    456, 195, 181, 522, 480, 229, 573, 939, 78, 39, 171, 289, 35, 454, 879, 23;
    452, 424, 836, 561, 250, 625, 883, 761, 477, 443, 217, 123, 532, 312, 417, 820;
    498, 764, 875, 587, 904, 193, 96, 752, 395, 55, 163, 442, 550, 477, 878, 418;
    554, 657, 424, 504, 264, 903, 708, 998, 1007, 122, 388, 446, 256, 556, 876, 75;
    362, 115, 826, 726, 627, 855, 862, 669, 399, 254, 822, 538, 650, 708, 170, 742;
    339, 569, 27, 518, 688, 242, 48, 108, 535, 414, 629, 972, 882, 730, 109, 929;
    318, 242, 715, 519, 272, 186, 677, 526, 91, 921, 279, 95, 207, 116, 155, 903;
    405, 160, 705, 522, 907, 474, 579, 896, 790, 195, 361, 683, 639, 813, 973, 653;
    64, 775, 348, 899, 754, 152, 10, 832, 686, 232, 535, 901, 176, 789, 399, 469]
theorem inverse_ok : inverse*reduceMat 1009 (pivotBlock rowMatrix pivot)=1 :=
  IntegerOrdinaryProducts.inverse _ _ (by decide +kernel)

def kernel0 : Fin 17→ZMod 1009 := ![932,512,794,748,677,617,146,63,903,934,301,786,231,813,7,373,1]
private def productVectors : List (Fin 17 → ZMod 1009) := [kernel0]

private theorem productVectors_ok :
    ∀ z ∈ productVectors, reduceMat 1009 rowMatrix *ᵥ z = 0 :=
  IntegerOrdinaryProducts.kernels _ _ (by decide +kernel)

theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 :=
  IntegerOrdinaryProducts.kernelAt productVectors_ok 0 (by decide)

def system : MonomialSystem 17 3 6 1009 where
  n := 3
  N := 17
  R := 16
  free := 1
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
  W := 13
  hw := by decide
  budget := by decide
  lo := -6
  hi := 2
  exponent_bounds := by decide

def topColumns : Finset (Fin 17) :=
  topIndices Finset.univ 17 3 6 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 13
theorem top_ok : topColumns=({6,7,12,15,16}:Finset (Fin 17)) := by decide +kernel

def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  216*a^0*b^8+311*a^2*b^6+377*a^4*b^4+146*a^6*b^2+63*a^8*b^0
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 6
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-6) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (6:Fin 17)∉({7,12,15,16}:Finset (Fin 17))),
    Finset.sum_insert (by decide : (7:Fin 17)∉({12,15,16}:Finset (Fin 17))),
    Finset.sum_insert (by decide : (12:Fin 17)∉({15,16}:Finset (Fin 17))),
    Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),
    Finset.sum_singleton]
  change (146:ZMod 1009)*6^0*a^6*b^2+(
    (63:ZMod 1009)*6^0*a^8*b^0+(
    (231:ZMod 1009)*6^1*a^4*b^4+(
    (373:ZMod 1009)*6^2*a^2*b^6+(
    (1:ZMod 1009)*6^3*a^0*b^8))))=poly0 a b
  rw [show (146:ZMod 1009)*6^0=146 by decide,
    show (63:ZMod 1009)*6^0=63 by decide,
    show (231:ZMod 1009)*6^1=377 by decide,
    show (373:ZMod 1009)*6^2=311 by decide,
    show (1:ZMod 1009)*6^3=216 by decide]
  unfold poly0
  ring

def pointCheck (t : ZMod 1009) : Bool := decide (poly0 t 1≠0)
private theorem group0 : groupCheck pointCheck 0=true := by decide +kernel
private theorem group1 : groupCheck pointCheck 1=true := by decide +kernel
private theorem group2 : groupCheck pointCheck 2=true := by decide +kernel
private theorem group3 : groupCheck pointCheck 3=true := by decide +kernel
theorem affine_nonzero (t : ZMod 1009) : poly0 t 1≠0 :=
  of_decide_eq_true (affine_of_groups pointCheck group0 group1 group2 group3 t)
theorem infinity_nonzero : system.value kernel0 1 0≠0 := by rw [value0_formula]; decide

theorem projective_covered : ∀ a b : ZMod 1009,a≠0 ∨ b≠0 →
    ∃ (sys : MonomialSystem 17 3 6 1009) (z : Fin sys.N→ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  apply coverage_from_representatives
  · intro t
    refine ⟨system,kernel0,kernel0_ok,?_⟩
    rw [value0_formula]
    exact affine_nonzero t
  · exact ⟨system,kernel0,kernel0_ok,infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels 17) (centeredLabels 3) F G).card≤1)
    (hD : G.M=6*F.M) : False :=
  no_centered_of_projective_exclusion 17 3 6 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK17L3D6

#print axioms Conjectures.Erdos.P931.IntegerK17L3D6.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK17L3D6.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK17L3D6.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK17L3D6.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK17L3D6.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK17L3D6.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK17L3D6.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK17L3D6.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK17L3D6.no_centered
