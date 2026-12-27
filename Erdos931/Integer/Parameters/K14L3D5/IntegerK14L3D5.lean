module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks

@[expose] public section

/-! Frozen ordinary 14+3, integer slope 5: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK14L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def cols : Fin 15→Col 3 :=
  ![⟨0,0,0,by decide⟩,
    ⟨2,0,0,by decide⟩,
    ⟨4,0,0,by decide⟩,
    ⟨6,0,0,by decide⟩,
    ⟨8,0,0,by decide⟩,
    ⟨10,0,0,by decide⟩,
    ⟨0,2,0,by decide⟩,
    ⟨1,0,1,by decide⟩,
    ⟨3,0,1,by decide⟩,
    ⟨5,0,1,by decide⟩,
    ⟨7,0,1,by decide⟩,
    ⟨0,0,2,by decide⟩,
    ⟨2,0,2,by decide⟩,
    ⟨4,0,2,by decide⟩,
    ⟨1,0,3,by decide⟩]
def rowMatrix : Matrix (Fin 14) (Fin 15) ℤ :=
  !![1, 1, 1, 1, 1, 1, 0, -7431782400, -7431782400, -7431782400, -7431782400, 55231389640949760000, 55231389640949760000, 55231389640949760000, -410467669461152745652224000000;
    1, 1, 1, 1, 1, 1, 4, 3715891200, 3715891200, 3715891200, 3715891200, 13807847410237440000, 13807847410237440000, 13807847410237440000, 51308458682644093206528000000;
    1, 9, 81, 729, 6561, 59049, 0, 29727129600, 267544166400, 2407897497600, 21671077478400, 98189137139466240000, 883702234255196160000, 7953320108296765440000, 2918881205057086191304704000000;
    1, 9, 81, 729, 6561, 59049, 4, -14863564800, -133772083200, -1203948748800, -10835538739200, 24547284284866560000, 220925558563799040000, 1988330027074191360000, -364860150632135773913088000000;
    1, 25, 625, 15625, 390625, 9765625, 0, -89181388800, -2229534720000, -55738368000000, -1393459200000000, 318132804331870617600, 7953320108296765440000, 198833002707419136000000, -28371525313154877779481722880000;
    1, 25, 625, 15625, 390625, 9765625, 4, 44590694400, 1114767360000, 27869184000000, 696729600000000, 79533201082967654400, 1988330027074191360000, 49708250676854784000000, 3546440664144359722435215360000;
    1, 49, 2401, 117649, 5764801, 282475249, 0, 312134860800, 15294608179200, 749435800780800, 36722354238259200, 1988330027074191360000, 97428171326635376640000, 4773980395005133455360000, 620627116225262951426162688000000;
    1, 49, 2401, 117649, 5764801, 282475249, 4, -156067430400, -7647304089600, -374717900390400, -18361177119129600, 497082506768547840000, 24357042831658844160000, 1193495098751283363840000, -77578389528157868928270336000000;
    1, 81, 6561, 531441, 43046721, 3486784401, 0, -1471492915200, -119190926131200, -9654465016627200, -782011666346803200, 26731992586219683840000, 2165291399483794391040000, 175388603358187345674240000, -39335937699801189921343930368000000;
    1, 81, 6561, 531441, 43046721, 3486784401, 4, 735746457600, 59595463065600, 4827232508313600, 391005833173401600, 6682998146554920960000, 541322849870948597760000, 43847150839546836418560000, 4916992212475148740167991296000000;
    1, 121, 14641, 1771561, 214358881, 25937424601, 0, 10790948044800, 1305704713420800, 157990270323916800, 19116822709193932800, 962351733103908618240000, 116444559705572942807040000, 14089791724374326079651840000, 10384687552747514139234797617152000000;
    1, 121, 14641, 1771561, 214358881, 25937424601, 4, -5395474022400, -652852356710400, -78995135161958400, -9558411354596966400, 240587933275977154560000, 29111139926393235701760000, 3522447931093581519912960000, -1298085944093439267404349702144000000;
    1, 169, 28561, 4826809, 815730721, 137858491849, 0, -165788201779200, -28018206100684800, -4735076831015731200, -800227984441658572800, 162637442894560556482560000, 27485727849180734045552640000, 4645088006511544053698396160000, -26963369199456522848244095885770752000000;
    1, 169, 28561, 4826809, 815730721, 137858491849, 4, 82894100889600, 14009103050342400, 2367538415507865600, 400113992220829286400, 40659360723640139120640000, 6871431962295183511388160000, 1161272001627886013424599040000, 3370421149932065356030511985721344000000]
def coverTable : Fin 42→List (Fin 14×ℚ) :=
  ![[(13,(1:ℚ))],
    [(12,(1:ℚ))],
    [(13,(1:ℚ))],
    [(11,(1:ℚ))],
    [(10,(1:ℚ))],
    [(11,(1:ℚ))],
    [(9,(1:ℚ))],
    [(8,(1:ℚ))],
    [(9,(1:ℚ))],
    [(7,(1:ℚ))],
    [(6,(1:ℚ))],
    [(7,(1:ℚ))],
    [(5,(1:ℚ))],
    [(4,(1:ℚ))],
    [(5,(1:ℚ))],
    [(3,(1:ℚ))],
    [(2,(1:ℚ))],
    [(3,(1:ℚ))],
    [(1,(1:ℚ))],
    [(0,(1:ℚ))],
    [(1,(1:ℚ))],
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
    [(13,(1:ℚ))]]
def comb (a : Need) : List (Fin 14×ℚ) :=
  coverTable ⟨(a.i*3+a.j)%42,Nat.mod_lt _ (by decide)⟩
theorem exactCover_ok : homogeneousCoverCheck 14 3 1 1 cols rowMatrix comb=true := by
  decide +kernel

def pivot : Fin 14 ⊕ Fin 1 ≃ Fin 15 := finSumFinEquiv
def inverse : Matrix (Fin 14) (Fin 14) (ZMod 1009) :=
  !![552, 543, 203, 299, 149, 680, 661, 549, 980, 525, 66, 770, 417, 670;
    586, 141, 201, 544, 501, 568, 174, 910, 224, 518, 192, 809, 140, 546;
    861, 794, 345, 56, 783, 47, 485, 827, 899, 212, 55, 144, 608, 947;
    175, 179, 893, 553, 320, 356, 611, 56, 572, 772, 963, 440, 502, 671;
    441, 94, 84, 697, 674, 660, 210, 691, 632, 948, 88, 411, 898, 535;
    720, 678, 838, 230, 199, 763, 915, 809, 110, 873, 931, 957, 323, 735;
    603, 707, 364, 220, 447, 96, 393, 433, 393, 785, 318, 750, 761, 793;
    492, 363, 901, 959, 636, 893, 647, 878, 485, 461, 778, 412, 97, 70;
    928, 643, 668, 590, 967, 372, 504, 522, 978, 903, 456, 338, 544, 668;
    1001, 294, 449, 421, 950, 823, 938, 410, 848, 278, 597, 220, 262, 581;
    474, 631, 549, 244, 64, 136, 750, 147, 865, 275, 813, 188, 521, 397;
    583, 299, 70, 468, 128, 196, 369, 620, 548, 88, 953, 487, 376, 869;
    722, 719, 665, 381, 290, 610, 754, 760, 63, 22, 607, 366, 935, 169;
    409, 806, 359, 691, 581, 689, 65, 31, 177, 1008, 704, 456, 732, 355]
theorem inverse_ok : inverse*reduceMat 1009 (pivotBlock rowMatrix pivot)=1 :=
  inverse_of_check _ _ (by decide +kernel)

def kernel0 : Fin 15→ZMod 1009 := ![262,163,125,313,347,681,455,274,967,131,210,80,1001,578,1]
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 :=
  kernel_of_check _ _ (by decide +kernel)

def system : MonomialSystem 14 3 5 1009 where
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
  W := 10
  hw := by decide
  budget := by decide
  lo := -6
  hi := 2
  exponent_bounds := by decide

def topColumns : Finset (Fin 15) :=
  topIndices Finset.univ 14 3 5 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 10
theorem top_ok : topColumns=({5,6,10,13,14}:Finset (Fin 15)) := by decide +kernel

def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  125*a^0*b^8+324*a^2*b^6+41*a^4*b^4+681*a^6*b^2+455*a^8*b^0
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-6) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (5:Fin 15)∉({6,10,13,14}:Finset (Fin 15))),
    Finset.sum_insert (by decide : (6:Fin 15)∉({10,13,14}:Finset (Fin 15))),
    Finset.sum_insert (by decide : (10:Fin 15)∉({13,14}:Finset (Fin 15))),
    Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),
    Finset.sum_singleton]
  change (681:ZMod 1009)*5^0*a^6*b^2+(
    (455:ZMod 1009)*5^0*a^8*b^0+(
    (210:ZMod 1009)*5^1*a^4*b^4+(
    (578:ZMod 1009)*5^2*a^2*b^6+(
    (1:ZMod 1009)*5^3*a^0*b^8))))=poly0 a b
  rw [show (681:ZMod 1009)*5^0=681 by decide,
    show (455:ZMod 1009)*5^0=455 by decide,
    show (210:ZMod 1009)*5^1=41 by decide,
    show (578:ZMod 1009)*5^2=324 by decide,
    show (1:ZMod 1009)*5^3=125 by decide]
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
    ∃ (sys : MonomialSystem 14 3 5 1009) (z : Fin sys.N→ZMod 1009),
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
    (hj : (exceptional (centeredLabels 14) (centeredLabels 3) F G).card≤1)
    (hD : G.M=5*F.M) : False :=
  no_centered_of_projective_exclusion 14 3 5 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK14L3D5

#print axioms Conjectures.Erdos.P931.IntegerK14L3D5.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L3D5.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L3D5.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L3D5.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK14L3D5.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK14L3D5.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK14L3D5.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK14L3D5.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK14L3D5.no_centered
