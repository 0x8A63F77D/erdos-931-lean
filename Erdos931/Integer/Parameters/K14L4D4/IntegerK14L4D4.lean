module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks

@[expose] public section

/-! Frozen ordinary 14+4, integer slope 4: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK14L4D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def cols : Fin 15→Col 3 :=
  ![⟨1,0,0,by decide⟩,
    ⟨3,0,0,by decide⟩,
    ⟨5,0,0,by decide⟩,
    ⟨7,0,0,by decide⟩,
    ⟨9,0,0,by decide⟩,
    ⟨1,2,0,by decide⟩,
    ⟨0,1,1,by decide⟩,
    ⟨2,1,1,by decide⟩,
    ⟨4,1,1,by decide⟩,
    ⟨1,0,2,by decide⟩,
    ⟨3,0,2,by decide⟩,
    ⟨5,0,2,by decide⟩,
    ⟨7,0,2,by decide⟩,
    ⟨0,1,3,by decide⟩,
    ⟨2,1,3,by decide⟩]
def rowMatrix : Matrix (Fin 14) (Fin 15) ℤ :=
  !![1, 1, 1, 1, 1, 1, -1857945600, -1857945600, -1857945600, 3451961852559360000, 3451961852559360000, 3451961852559360000, 3451961852559360000, -6413557335330511650816000000, -6413557335330511650816000000;
    1, 1, 1, 1, 1, 9, 1857945600, 1857945600, 1857945600, 383551316951040000, 383551316951040000, 383551316951040000, 383551316951040000, 712617481703390183424000000, 712617481703390183424000000;
    3, 27, 243, 2187, 19683, 3, 2477260800, 22295347200, 200658124800, 18410463213649920000, 165694168922849280000, 1491247520305643520000, 13421227682750791680000, 15202506276338990579712000000, 136822556487050915217408000000;
    3, 27, 243, 2187, 19683, 27, -2477260800, -22295347200, -200658124800, 2045607023738880000, 18410463213649920000, 165694168922849280000, 1491247520305643520000, -1689167364037665619968000000, -15202506276338990579712000000;
    5, 125, 3125, 78125, 1953125, 5, -4459069440, -111476736000, -2786918400000, 99416501353709568000, 2485412533842739200000, 62135313346068480000000, 1553382833651712000000000, -88661016603608993060880384000, -2216525415090224826522009600000;
    5, 125, 3125, 78125, 1953125, 45, 4459069440, 111476736000, 2786918400000, 11046277928189952000, 276156948204748800000, 6903923705118720000000, 172598092627968000000000, 9851224067067665895653376000, 246280601676691647391334400000;
    7, 343, 16807, 823543, 40353607, 7, 11147673600, 546236006400, 26765564313600, 869894386844958720000, 42624824955402977280000, 2088616422814745886720000, 102342204717922548449280000, 1385328384431390516576256000000, 67881090837138135312236544000000;
    7, 343, 16807, 823543, 40353607, 63, -11147673600, -546236006400, -26765564313600, 96654931871662080000, 4736091661711441920000, 232068491423860654080000, 11371356079769172049920000, -153925376047932279619584000000, -7542343426348681701359616000000;
    9, 729, 59049, 4782969, 387420489, 9, -40874803200, -3310859059200, -268179583795200, 15036745829748572160000, 1217976412209634344960000, 98656089388980381941760000, 7991143240507410937282560000, -68291558506599288057888768000000, -5531616239034542332688990208000000;
    9, 729, 59049, 4782969, 387420489, 81, 40874803200, 3310859059200, 268179583795200, 1670749536638730240000, 135330712467737149440000, 10961787709886709104640000, 887904804500823437475840000, 7587950945177698673098752000000, 614624026559393592520998912000000;
    11, 1331, 161051, 19487171, 2357947691, 11, 245248819200, 29675107123200, 3590687961907200, 661616816508937175040000, 80055634797581398179840000, 9686731810507349179760640000, 1172094549071389250751037440000, 14750976637425446220503973888000000, 1784868173128478992680980840448000000;
    11, 1331, 161051, 19487171, 2357947691, 99, -245248819200, -29675107123200, -3590687961907200, 73512979612104130560000, 8895070533064599797760000, 1076303534500816575528960000, 130232727674598805639004160000, -1638997404158382913389330432000000, -198318685903164332520108982272000000;
    13, 2197, 371293, 62748517, 10604499373, 13, -3188234649600, -538811655782400, -91059169827225600, 132142922351830452142080000, 22332153877459346412011520000, 3774134005290629543629946880000, 637828646894116392873461022720000, -32407895672423705346447230631936000000, -5476934368639606203549581976797184000000;
    13, 2197, 371293, 62748517, 10604499373, 117, 3188234649600, 538811655782400, 91059169827225600, 14682546927981161349120000, 2481350430828816268001280000, 419348222810069949292216320000, 70869849654901821430384558080000, 3600877296935967260716358959104000000, 608548263182178467061064664088576000000]
def coverTable : Fin 56→List (Fin 14×ℚ) :=
  ![[(13,(-1:ℚ))],
    [(12,(-1:ℚ))],
    [(12,(-1:ℚ))],
    [(13,(-1:ℚ))],
    [(11,(-1:ℚ))],
    [(10,(-1:ℚ))],
    [(10,(-1:ℚ))],
    [(11,(-1:ℚ))],
    [(9,(-1:ℚ))],
    [(8,(-1:ℚ))],
    [(8,(-1:ℚ))],
    [(9,(-1:ℚ))],
    [(7,(-1:ℚ))],
    [(6,(-1:ℚ))],
    [(6,(-1:ℚ))],
    [(7,(-1:ℚ))],
    [(5,(-1:ℚ))],
    [(4,(-1:ℚ))],
    [(4,(-1:ℚ))],
    [(5,(-1:ℚ))],
    [(3,(-1:ℚ))],
    [(2,(-1:ℚ))],
    [(2,(-1:ℚ))],
    [(3,(-1:ℚ))],
    [(1,(-1:ℚ))],
    [(0,(-1:ℚ))],
    [(0,(-1:ℚ))],
    [(1,(-1:ℚ))],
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
    [(13,(1:ℚ))]]
def comb (a : Need) : List (Fin 14×ℚ) :=
  coverTable ⟨(a.i*4+a.j)%56,Nat.mod_lt _ (by decide)⟩
theorem exactCover_ok : homogeneousCoverCheck 14 4 1 1 cols rowMatrix comb=true := by
  decide +kernel

def pivot : Fin 14 ⊕ Fin 1 ≃ Fin 15 := finSumFinEquiv
def inverse : Matrix (Fin 14) (Fin 14) (ZMod 1009) :=
  !![112, 197, 621, 110, 683, 454, 243, 619, 184, 911, 643, 495, 481, 973;
    666, 238, 727, 237, 56, 914, 581, 91, 83, 752, 564, 546, 309, 329;
    692, 440, 414, 145, 237, 721, 167, 448, 318, 419, 530, 715, 321, 149;
    455, 167, 529, 633, 364, 298, 996, 950, 496, 110, 783, 485, 722, 824;
    240, 682, 876, 87, 690, 516, 329, 955, 989, 972, 959, 462, 402, 557;
    714, 704, 494, 157, 924, 509, 378, 999, 943, 559, 468, 576, 251, 77;
    806, 355, 288, 733, 429, 97, 452, 27, 348, 775, 998, 457, 551, 536;
    344, 682, 117, 259, 872, 337, 478, 542, 444, 162, 910, 754, 372, 967;
    308, 232, 1003, 616, 232, 992, 614, 313, 55, 608, 105, 167, 828, 280;
    118, 208, 76, 296, 695, 95, 212, 892, 265, 110, 897, 631, 357, 962;
    316, 209, 403, 938, 690, 169, 884, 837, 350, 136, 301, 921, 119, 862;
    714, 40, 37, 308, 415, 736, 732, 20, 946, 371, 140, 298, 705, 132;
    28, 121, 173, 502, 918, 19, 965, 900, 389, 471, 593, 1008, 565, 610;
    739, 127, 315, 853, 488, 207, 657, 613, 154, 863, 287, 257, 299, 742]
theorem inverse_ok : inverse*reduceMat 1009 (pivotBlock rowMatrix pivot)=1 :=
  inverse_of_check _ _ (by decide +kernel)

def kernel0 : Fin 15→ZMod 1009 := ![11,600,405,613,328,685,716,287,286,124,634,145,565,566,1]
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 :=
  kernel_of_check _ _ (by decide +kernel)

def system : MonomialSystem 14 4 4 1009 where
  n := 3
  N := 15
  R := 14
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
  W := 9
  hw := by decide
  budget := by decide
  lo := -8
  hi := 2
  exponent_bounds := by decide

def topColumns : Finset (Fin 15) :=
  topIndices Finset.univ 14 4 4 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 9
theorem top_ok : topColumns=({4,5,8,12,14}:Finset (Fin 15)) := by decide +kernel

def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  64*a^0*b^10+968*a^2*b^8+135*a^6*b^4+328*a^8*b^2+685*a^10*b^0
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 4 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-8) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (4:Fin 15)∉({5,8,12,14}:Finset (Fin 15))),
    Finset.sum_insert (by decide : (5:Fin 15)∉({8,12,14}:Finset (Fin 15))),
    Finset.sum_insert (by decide : (8:Fin 15)∉({12,14}:Finset (Fin 15))),
    Finset.sum_insert (by decide : (12:Fin 15)∉({14}:Finset (Fin 15))),
    Finset.sum_singleton]
  change (328:ZMod 1009)*4^0*a^8*b^2+(
    (685:ZMod 1009)*4^0*a^10*b^0+(
    (286:ZMod 1009)*4^1*a^6*b^4+(
    (565:ZMod 1009)*4^2*a^2*b^8+(
    (1:ZMod 1009)*4^3*a^0*b^10))))=poly0 a b
  rw [show (328:ZMod 1009)*4^0=328 by decide,
    show (685:ZMod 1009)*4^0=685 by decide,
    show (286:ZMod 1009)*4^1=135 by decide,
    show (565:ZMod 1009)*4^2=968 by decide,
    show (1:ZMod 1009)*4^3=64 by decide]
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
    ∃ (sys : MonomialSystem 14 4 4 1009) (z : Fin sys.N→ZMod 1009),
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
    (hj : (exceptional (centeredLabels 14) (centeredLabels 4) F G).card≤1)
    (hD : G.M=4*F.M) : False :=
  no_centered_of_projective_exclusion 14 4 4 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK14L4D4

#print axioms Conjectures.Erdos.P931.IntegerK14L4D4.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L4D4.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L4D4.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L4D4.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L4D4.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK14L4D4.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK14L4D4.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK14L4D4.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK14L4D4.no_centered
