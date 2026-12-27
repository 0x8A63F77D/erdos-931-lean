module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks

@[expose] public section

/-! Frozen ordinary 12+4, integer slope 3: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK12L4D3
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def cols : Fin 14→Col 3 :=
  ![⟨0,1,0,by decide⟩,
    ⟨2,1,0,by decide⟩,
    ⟨4,1,0,by decide⟩,
    ⟨6,1,0,by decide⟩,
    ⟨0,3,0,by decide⟩,
    ⟨1,0,1,by decide⟩,
    ⟨3,0,1,by decide⟩,
    ⟨5,0,1,by decide⟩,
    ⟨7,0,1,by decide⟩,
    ⟨1,2,1,by decide⟩,
    ⟨0,1,2,by decide⟩,
    ⟨2,1,2,by decide⟩,
    ⟨1,0,3,by decide⟩,
    ⟨3,0,3,by decide⟩]
def rowMatrix : Matrix (Fin 12) (Fin 14) ℤ :=
  !![1, 1, 1, 1, 1, 11059200, 11059200, 11059200, 11059200, 11059200, 122305904640000, 122305904640000, 1352605460594688000000, 1352605460594688000000;
    3, 3, 3, 3, 27, -3686400, -3686400, -3686400, -3686400, -33177600, 40768634880000, 40768634880000, -50096498540544000000, -50096498540544000000;
    1, 9, 81, 729, 1, -46448640, -418037760, -3762339840, -33861058560, -46448640, 239719573094400, 2157476157849600, -11134648151615471616000, -100211833364539244544000;
    3, 27, 243, 2187, 27, 15482880, 139345920, 1254113280, 11287019520, 139345920, 79906524364800, 719158719283200, 412394375985758208000, 3711549383871823872000;
    1, 25, 625, 15625, 1, 154828800, 3870720000, 96768000000, 2419200000000, 154828800, 958878292377600, 23971957309440000, 148461975354872954880000, 3711549383871823872000000;
    3, 75, 1875, 46875, 27, -51609600, -1290240000, -32256000000, -806400000000, -464486400, 319626097459200, 7990652436480000, -5498591679810109440000, -137464791995252736000000;
    1, 49, 2401, 117649, 1, -650280960, -31863767040, -1561324584960, -76504904663040, -650280960, 8629904631398400, 422865326938521600, -5611862668414197694464000, -274981270752295687028736000;
    3, 147, 7203, 352947, 27, 216760320, 10621255680, 520441528320, 25501634887680, 1950842880, 2876634877132800, 140955108979507200, 207846765496822136832000, 10184491509344284704768000;
    1, 81, 6561, 531441, 1, 4180377600, 338610585600, 27427457433600, 2221624052121600, 4180377600, 215747615784960000, 17475556878581760000, 901906500280853200896000000, 73054426522749109272576000000;
    3, 243, 19683, 1594323, 27, -1393459200, -112870195200, -9142485811200, -740541350707200, -12541132800, 71915871928320000, 5825185626193920000, -33403944454846414848000000, -2705719500842559602688000000;
    1, 121, 14641, 1771561, 1, -56202854400, -6800545382400, -822865991270400, -99566784943718400, -56202854400, 26105461509980160000, 3158760842707599360000, -1467201452290219079368704000000, -177531375727116508603613184000000;
    3, 363, 43923, 5314683, 27, 18734284800, 2266848460800, 274288663756800, 33188928314572800, 168608563200, 8701820503326720000, 1052920280902533120000, 54340794529267373309952000000, 6575236138041352170504192000000]
def coverTable : Fin 48→List (Fin 12×ℚ) :=
  ![[(11,(-1:ℚ))],
    [(10,(-1:ℚ))],
    [(10,(1:ℚ))],
    [(11,(1:ℚ))],
    [(9,(-1:ℚ))],
    [(8,(-1:ℚ))],
    [(8,(1:ℚ))],
    [(9,(1:ℚ))],
    [(7,(-1:ℚ))],
    [(6,(-1:ℚ))],
    [(6,(1:ℚ))],
    [(7,(1:ℚ))],
    [(5,(-1:ℚ))],
    [(4,(-1:ℚ))],
    [(4,(1:ℚ))],
    [(5,(1:ℚ))],
    [(3,(-1:ℚ))],
    [(2,(-1:ℚ))],
    [(2,(1:ℚ))],
    [(3,(1:ℚ))],
    [(1,(-1:ℚ))],
    [(0,(-1:ℚ))],
    [(0,(1:ℚ))],
    [(1,(1:ℚ))],
    [(1,(-1:ℚ))],
    [(0,(-1:ℚ))],
    [(0,(1:ℚ))],
    [(1,(1:ℚ))],
    [(3,(-1:ℚ))],
    [(2,(-1:ℚ))],
    [(2,(1:ℚ))],
    [(3,(1:ℚ))],
    [(5,(-1:ℚ))],
    [(4,(-1:ℚ))],
    [(4,(1:ℚ))],
    [(5,(1:ℚ))],
    [(7,(-1:ℚ))],
    [(6,(-1:ℚ))],
    [(6,(1:ℚ))],
    [(7,(1:ℚ))],
    [(9,(-1:ℚ))],
    [(8,(-1:ℚ))],
    [(8,(1:ℚ))],
    [(9,(1:ℚ))],
    [(11,(-1:ℚ))],
    [(10,(-1:ℚ))],
    [(10,(1:ℚ))],
    [(11,(1:ℚ))]]
def comb (a : Need) : List (Fin 12×ℚ) :=
  coverTable ⟨(a.i*4+a.j)%48,Nat.mod_lt _ (by decide)⟩
theorem exactCover_ok : homogeneousCoverCheck 12 4 1 1 cols rowMatrix comb=true := by
  decide +kernel

def pivot : Fin 12 ⊕ Fin 2 ≃ Fin 14 := finSumFinEquiv
def inverse : Matrix (Fin 12) (Fin 12) (ZMod 1009) :=
  !![20, 163, 375, 481, 74, 279, 156, 847, 965, 634, 303, 665;
    38, 550, 17, 744, 870, 182, 871, 214, 501, 135, 730, 193;
    543, 668, 341, 368, 328, 115, 911, 599, 546, 284, 358, 993;
    465, 739, 73, 426, 483, 881, 383, 380, 51, 832, 563, 778;
    280, 280, 584, 571, 845, 675, 466, 384, 22, 525, 956, 550;
    815, 576, 659, 19, 762, 206, 529, 381, 586, 742, 685, 94;
    599, 465, 754, 883, 752, 906, 934, 172, 416, 328, 581, 273;
    215, 967, 863, 705, 661, 171, 540, 410, 505, 7, 243, 767;
    227, 21, 538, 100, 578, 13, 480, 334, 984, 984, 220, 566;
    499, 925, 522, 879, 91, 959, 913, 758, 331, 816, 671, 708;
    656, 354, 232, 144, 957, 686, 491, 833, 477, 293, 214, 717;
    436, 416, 462, 357, 985, 17, 749, 703, 67, 306, 328, 219]
theorem inverse_ok : inverse*reduceMat 1009 (pivotBlock rowMatrix pivot)=1 :=
  inverse_of_check _ _ (by decide +kernel)

def kernel0 : Fin 14→ZMod 1009 := ![715,761,324,92,618,58,477,186,663,844,114,249,1,0]
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 :=
  kernel_of_check _ _ (by decide +kernel)

def kernel1 : Fin 14→ZMod 1009 := ![462,517,825,34,902,402,581,925,131,495,108,666,0,1]
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1=0 :=
  kernel_of_check _ _ (by decide +kernel)

def system : MonomialSystem 12 4 3 1009 where
  n := 3
  N := 14
  R := 12
  free := 2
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
  W := 9
  hw := by decide
  budget := by decide
  lo := -9
  hi := 3
  exponent_bounds := by decide

def topColumns : Finset (Fin 14) :=
  topIndices Finset.univ 12 4 3 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 9
theorem top_ok : topColumns=({3,4,8,9,11,13}:Finset (Fin 14)) := by decide +kernel

def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  223*a^4*b^8+980*a^6*b^6+514*a^8*b^4+92*a^10*b^2+618*a^12*b^0
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 4 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-9) 3 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (3:Fin 14)∉({4,8,9,11,13}:Finset (Fin 14))),
    Finset.sum_insert (by decide : (4:Fin 14)∉({8,9,11,13}:Finset (Fin 14))),
    Finset.sum_insert (by decide : (8:Fin 14)∉({9,11,13}:Finset (Fin 14))),
    Finset.sum_insert (by decide : (9:Fin 14)∉({11,13}:Finset (Fin 14))),
    Finset.sum_insert (by decide : (11:Fin 14)∉({13}:Finset (Fin 14))),
    Finset.sum_singleton]
  change (92:ZMod 1009)*3^0*a^10*b^2+(
    (618:ZMod 1009)*3^0*a^12*b^0+(
    (663:ZMod 1009)*3^1*a^6*b^6+(
    (844:ZMod 1009)*3^1*a^8*b^4+(
    (249:ZMod 1009)*3^2*a^4*b^8+(
    (0:ZMod 1009)*3^3*a^0*b^12)))))=poly0 a b
  rw [show (92:ZMod 1009)*3^0=92 by decide,
    show (618:ZMod 1009)*3^0=618 by decide,
    show (663:ZMod 1009)*3^1=980 by decide,
    show (844:ZMod 1009)*3^1=514 by decide,
    show (249:ZMod 1009)*3^2=223 by decide,
    show (0:ZMod 1009)*3^3=0 by decide]
  unfold poly0
  ring

def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  27*a^0*b^12+949*a^4*b^8+393*a^6*b^6+476*a^8*b^4+34*a^10*b^2+902*a^12*b^0
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 4 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-9) 3 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (3:Fin 14)∉({4,8,9,11,13}:Finset (Fin 14))),
    Finset.sum_insert (by decide : (4:Fin 14)∉({8,9,11,13}:Finset (Fin 14))),
    Finset.sum_insert (by decide : (8:Fin 14)∉({9,11,13}:Finset (Fin 14))),
    Finset.sum_insert (by decide : (9:Fin 14)∉({11,13}:Finset (Fin 14))),
    Finset.sum_insert (by decide : (11:Fin 14)∉({13}:Finset (Fin 14))),
    Finset.sum_singleton]
  change (34:ZMod 1009)*3^0*a^10*b^2+(
    (902:ZMod 1009)*3^0*a^12*b^0+(
    (131:ZMod 1009)*3^1*a^6*b^6+(
    (495:ZMod 1009)*3^1*a^8*b^4+(
    (666:ZMod 1009)*3^2*a^4*b^8+(
    (1:ZMod 1009)*3^3*a^0*b^12)))))=poly1 a b
  rw [show (34:ZMod 1009)*3^0=34 by decide,
    show (902:ZMod 1009)*3^0=902 by decide,
    show (131:ZMod 1009)*3^1=393 by decide,
    show (495:ZMod 1009)*3^1=476 by decide,
    show (666:ZMod 1009)*3^2=949 by decide,
    show (1:ZMod 1009)*3^3=27 by decide]
  unfold poly1
  ring

def pointCheck (t : ZMod 1009) : Bool := decide (poly0 t 1≠0 ∨ poly1 t 1≠0)
private theorem group0 : groupCheck pointCheck 0=true := by decide +kernel
private theorem group1 : groupCheck pointCheck 1=true := by decide +kernel
private theorem group2 : groupCheck pointCheck 2=true := by decide +kernel
private theorem group3 : groupCheck pointCheck 3=true := by decide +kernel
theorem affine_nonzero (t : ZMod 1009) : poly0 t 1≠0 ∨ poly1 t 1≠0 :=
  of_decide_eq_true (affine_of_groups pointCheck group0 group1 group2 group3 t)
theorem infinity_nonzero : system.value kernel0 1 0≠0 := by rw [value0_formula]; decide

theorem projective_covered : ∀ a b : ZMod 1009,a≠0 ∨ b≠0 →
    ∃ (sys : MonomialSystem 12 4 3 1009) (z : Fin sys.N→ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  apply coverage_from_representatives
  · intro t
    rcases affine_nonzero t with h0|h1
    · refine ⟨system,kernel0,kernel0_ok,?_⟩
      rw [value0_formula]
      exact h0
    · refine ⟨system,kernel1,kernel1_ok,?_⟩
      rw [value1_formula]
      exact h1
  · exact ⟨system,kernel0,kernel0_ok,infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels 12) (centeredLabels 4) F G).card≤1)
    (hD : G.M=3*F.M) : False :=
  no_centered_of_projective_exclusion 12 4 3 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK12L4D3

#print axioms Conjectures.Erdos.P931.IntegerK12L4D3.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L4D3.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L4D3.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L4D3.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L4D3.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK12L4D3.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L4D3.value1_formula
#print axioms Conjectures.Erdos.P931.IntegerK12L4D3.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK12L4D3.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK12L4D3.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK12L4D3.no_centered
