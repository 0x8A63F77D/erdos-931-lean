module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks

@[expose] public section


/-! Frozen ordinary 15+4, integer slope 4: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK15L4D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def cols : Fin 16→Col 3 :=
  ![⟨1,0,0,by decide⟩,
    ⟨3,0,0,by decide⟩,
    ⟨5,0,0,by decide⟩,
    ⟨7,0,0,by decide⟩,
    ⟨9,0,0,by decide⟩,
    ⟨11,0,0,by decide⟩,
    ⟨1,2,0,by decide⟩,
    ⟨3,2,0,by decide⟩,
    ⟨1,1,1,by decide⟩,
    ⟨3,1,1,by decide⟩,
    ⟨5,1,1,by decide⟩,
    ⟨1,0,2,by decide⟩,
    ⟨3,0,2,by decide⟩,
    ⟨5,0,2,by decide⟩,
    ⟨7,0,2,by decide⟩,
    ⟨1,1,3,by decide⟩]
def rowMatrix : Matrix (Fin 14) (Fin 16) ℤ :=
  !![2, 8, 32, 128, 512, 2048, 2, 8, -59454259200, -237817036800, -951268147200, 1767404468510392320000, 7069617874041569280000, 28278471496166277120000, 113113885984665108480000, -52539861691027551443484672000000;
    2, 8, 32, 128, 512, 2048, 18, 72, 59454259200, 237817036800, 951268147200, 196378274278932480000, 785513097115729920000, 3142052388462919680000, 12568209553851678720000, 5837762410114172382609408000000;
    4, 64, 1024, 16384, 262144, 4194304, 4, 64, 178362777600, 2853804441600, 45660871065600, 7953320108296765440000, 127253121732748247040000, 2036049947723971952640000, 32576799163583551242240000, 354644066414435972243521536000000;
    4, 64, 1024, 16384, 262144, 4194304, 36, 576, -178362777600, -2853804441600, -45660871065600, 883702234255196160000, 14139235748083138560000, 226227771969330216960000, 3619644351509283471360000, -39404896268270663582613504000000;
    6, 216, 7776, 279936, 10077696, 362797056, 6, 216, -535088332800, -19263179980800, -693474479308800, 47719920649780592640000, 1717917143392101335040000, 61845017162115648061440000, 2226420617836163330211840000, -4255728796973231666922258432000000;
    6, 216, 7776, 279936, 10077696, 362797056, 54, 1944, 535088332800, 19263179980800, 693474479308800, 5302213405531176960000, 190879682599122370560000, 6871668573568405340160000, 247380068648462592245760000, 472858755219247962991362048000000;
    8, 512, 32768, 2097152, 134217728, 8589934592, 8, 512, 1961990553600, 125567395430400, 8036313307545600, 481175866551954309120000, 30795255459325075783680000, 1970896349396804850155520000, 126137366361395510409953280000, 118007813099403569764031791104000000;
    8, 512, 32768, 2097152, 134217728, 8589934592, 72, 4608, -1961990553600, -125567395430400, -8036313307545600, 53463985172439367680000, 3421695051036119531520000, 218988483266311650017280000, 14015262929043945601105920000, -13111979233267063307114643456000000;
    10, 1000, 100000, 10000000, 1000000000, 100000000000, 10, 1000, -9809952768000, -980995276800000, -98099527680000000, 9623517331039086182400000, 962351733103908618240000000, 96235173310390861824000000000, 9623517331039086182400000000000, -9440625047952285581122543288320000000;
    10, 1000, 100000, 10000000, 1000000000, 100000000000, 90, 9000, 9809952768000, 980995276800000, 98099527680000000, 1069279703448787353600000, 106927970344878735360000000, 10692797034487873536000000000, 1069279703448787353600000000000, 1048958338661365064569171476480000000;
    12, 1728, 248832, 35831808, 5159780352, 743008370688, 12, 1728, 76517631590400, 11018538949017600, 1586669608658534400, 487912328683681669447680000, 70259375330450160400465920000, 10117350047584823097667092480000, 1456898406852214526064061317120000, 3111157984552675713258934140665856000000;
    12, 1728, 248832, 35831808, 5159780352, 743008370688, 108, 15552, -76517631590400, -11018538949017600, -1586669608658534400, 54212480964853518827520000, 7806597258938906711162880000, 1124150005287202566407454720000, 161877600761357169562673479680000, -345684220505852857028770460073984000000;
    14, 2744, 537824, 105413504, 20661046784, 4049565169664, 14, 2744, -1249787982643200, -244958444598067200, -48011855141221171200, 111569285825668541747036160000, 21867580021831034182419087360000, 4286045684278882699754141122560000, 840064954118661009151811660021760000, -9959853761214632516712934495651627008000000;
    14, 2744, 537824, 105413504, 20661046784, 4049565169664, 126, 24696, 1249787982643200, 244958444598067200, 48011855141221171200, 12396587313963171305226240000, 2429731113536781575824343040000, 476227298253209188861571235840000, 93340550457629001016867962224640000, 1106650417912736946301437166183514112000000]
def coverTable : Fin 60→List (Fin 14×ℚ) :=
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
    [],
    [],
    [],
    [],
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
  coverTable ⟨(a.i*4+a.j)%60,Nat.mod_lt _ (by decide)⟩
theorem exactCover_ok : homogeneousCoverCheck 15 4 1 1 cols rowMatrix comb=true := by
  decide +kernel

def pivot : Fin 14 ⊕ Fin 2 ≃ Fin 16 := finSumFinEquiv
def inverse : Matrix (Fin 14) (Fin 14) (ZMod 1009) :=
  !![738, 360, 789, 901, 893, 989, 95, 898, 406, 916, 971, 576, 191, 498;
    328, 288, 537, 664, 903, 93, 860, 646, 741, 840, 37, 69, 90, 719;
    566, 601, 937, 402, 308, 520, 122, 810, 356, 501, 680, 416, 54, 273;
    89, 559, 593, 549, 168, 558, 946, 533, 892, 683, 531, 713, 131, 571;
    710, 641, 443, 559, 424, 137, 187, 870, 9, 116, 553, 126, 12, 11;
    163, 923, 203, 667, 77, 409, 676, 994, 672, 504, 629, 543, 210, 271;
    605, 792, 454, 374, 455, 942, 93, 575, 271, 277, 314, 35, 91, 973;
    87, 862, 811, 278, 211, 738, 124, 272, 35, 598, 23, 776, 703, 828;
    787, 978, 926, 84, 195, 561, 638, 830, 417, 890, 462, 166, 499, 794;
    202, 693, 379, 782, 782, 113, 988, 168, 881, 19, 641, 978, 379, 411;
    329, 484, 908, 26, 989, 833, 750, 140, 236, 621, 641, 691, 1006, 901;
    161, 951, 960, 248, 159, 953, 729, 811, 485, 295, 760, 105, 94, 927;
    489, 642, 267, 243, 474, 657, 915, 96, 709, 930, 369, 58, 179, 374;
    24, 442, 424, 300, 711, 764, 991, 373, 827, 8, 653, 978, 881, 917]
theorem inverse_ok : inverse*reduceMat 1009 (pivotBlock rowMatrix pivot)=1 :=
  inverse_of_check _ _ (by decide +kernel)

def kernel0 : Fin 16→ZMod 1009 := ![238,683,86,830,523,188,211,406,667,1005,508,947,151,925,1,0]
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 :=
  kernel_of_check _ _ (by decide +kernel)

def kernel1 : Fin 16→ZMod 1009 := ![647,696,299,767,835,146,936,760,606,407,1003,915,231,348,0,1]
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1=0 :=
  kernel_of_check _ _ (by decide +kernel)

def system : MonomialSystem 15 4 4 1009 where
  n := 3
  N := 16
  R := 14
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
  W := 11
  hw := by decide
  budget := by decide
  lo := -8
  hi := 2
  exponent_bounds := by decide

def topColumns : Finset (Fin 16) :=
  topIndices Finset.univ 15 4 4 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 11
theorem top_ok : topColumns=({5,7,10,14,15}:Finset (Fin 16)) := by decide +kernel

def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  16*a^2*b^8+14*a^6*b^4+188*a^8*b^2+406*a^10*b^0
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 4 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-8) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (5:Fin 16)∉({7,10,14,15}:Finset (Fin 16))),
    Finset.sum_insert (by decide : (7:Fin 16)∉({10,14,15}:Finset (Fin 16))),
    Finset.sum_insert (by decide : (10:Fin 16)∉({14,15}:Finset (Fin 16))),
    Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),
    Finset.sum_singleton]
  change (188:ZMod 1009)*4^0*a^8*b^2+(
    (406:ZMod 1009)*4^0*a^10*b^0+(
    (508:ZMod 1009)*4^1*a^6*b^4+(
    (1:ZMod 1009)*4^2*a^2*b^8+(
    (0:ZMod 1009)*4^3*a^0*b^10))))=poly0 a b
  rw [show (188:ZMod 1009)*4^0=188 by decide,
    show (406:ZMod 1009)*4^0=406 by decide,
    show (508:ZMod 1009)*4^1=14 by decide,
    show (1:ZMod 1009)*4^2=16 by decide,
    show (0:ZMod 1009)*4^3=0 by decide]
  unfold poly0
  ring

def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  64*a^0*b^10+985*a^6*b^4+146*a^8*b^2+760*a^10*b^0
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 4 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-8) 2 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (5:Fin 16)∉({7,10,14,15}:Finset (Fin 16))),
    Finset.sum_insert (by decide : (7:Fin 16)∉({10,14,15}:Finset (Fin 16))),
    Finset.sum_insert (by decide : (10:Fin 16)∉({14,15}:Finset (Fin 16))),
    Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),
    Finset.sum_singleton]
  change (146:ZMod 1009)*4^0*a^8*b^2+(
    (760:ZMod 1009)*4^0*a^10*b^0+(
    (1003:ZMod 1009)*4^1*a^6*b^4+(
    (0:ZMod 1009)*4^2*a^2*b^8+(
    (1:ZMod 1009)*4^3*a^0*b^10))))=poly1 a b
  rw [show (146:ZMod 1009)*4^0=146 by decide,
    show (760:ZMod 1009)*4^0=760 by decide,
    show (1003:ZMod 1009)*4^1=985 by decide,
    show (0:ZMod 1009)*4^2=0 by decide,
    show (1:ZMod 1009)*4^3=64 by decide]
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
    ∃ (sys : MonomialSystem 15 4 4 1009) (z : Fin sys.N→ZMod 1009),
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
    (hj : (exceptional (centeredLabels 15) (centeredLabels 4) F G).card≤1)
    (hD : G.M=4*F.M) : False :=
  no_centered_of_projective_exclusion 15 4 4 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK15L4D4

#print axioms Conjectures.Erdos.P931.IntegerK15L4D4.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK15L4D4.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK15L4D4.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK15L4D4.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK15L4D4.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK15L4D4.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerK15L4D4.value1_formula
#print axioms Conjectures.Erdos.P931.IntegerK15L4D4.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK15L4D4.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK15L4D4.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK15L4D4.no_centered



