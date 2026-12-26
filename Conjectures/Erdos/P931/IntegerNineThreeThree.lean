module
public import Conjectures.Erdos.P931.IntegerProjectiveRepresentatives

@[expose] public section

/-!
# Actual frozen (9,3,3) integer-slope system

This is the smallest ordinary single-system triple by matrix size
in the frozen schedule. Template i = (n,A,B,eps,eta)=(3,1,1,0,0).
All 10×11 integer entries, the full 27-row exact rational cover,
the true mod-1009 pivot inverse and kernel vector, and every
projective point are verified with ordinary kernel computation.
-/
namespace Conjectures.Erdos.P931.IntegerNineThreeThree
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open scoped BigOperators
noncomputable section

local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

def cols : Fin 11→Col 3 :=
  ![⟨0,0,0,by decide⟩,
    ⟨2,0,0,by decide⟩,
    ⟨4,0,0,by decide⟩,
    ⟨6,0,0,by decide⟩,
    ⟨0,2,0,by decide⟩,
    ⟨0,0,1,by decide⟩,
    ⟨2,0,1,by decide⟩,
    ⟨4,0,1,by decide⟩,
    ⟨0,0,2,by decide⟩,
    ⟨2,0,2,by decide⟩,
    ⟨0,0,3,by decide⟩]

def rowMatrix : Matrix (Fin 10) (Fin 11) ℤ :=
  !![1, 0, 0, 0, 0, -36864, 0, 0, 1358954496, 0, -50096498540544;
    1, 0, 0, 0, 4, 18432, 0, 0, 339738624, 0, 6262062317568;
    1, 4, 16, 64, 0, 46080, 184320, 737280, 2123366400, 8493465600, 97844723712000;
    1, 4, 16, 64, 4, -23040, -92160, -368640, 530841600, 2123366400, -12230590464000;
    1, 16, 256, 4096, 0, -92160, -1474560, -23592960, 8493465600, 135895449600, -782757789696000;
    1, 16, 256, 4096, 4, 46080, 737280, 11796480, 2123366400, 33973862400, 97844723712000;
    1, 36, 1296, 46656, 0, 322560, 11612160, 418037760, 104044953600, 3745618329600, 33560740233216000;
    1, 36, 1296, 46656, 4, -161280, -5806080, -209018880, 26011238400, 936404582400, -4195092529152000;
    1, 64, 4096, 262144, 0, -2580480, -165150720, -10569646080, 6658877030400, 426168129945600, -17183098999406592000;
    1, 64, 4096, 262144, 4, 1290240, 82575360, 5284823040, 1664719257600, 106542032486400, 2147887374925824000]

def reflected (m i : ℕ) : ℕ := max (m-i) (i-m)

def comb (a : Need) : List (Fin 10×ℚ) :=
  [(⟨(2*reflected 4 a.i+reflected 1 a.j)%10,Nat.mod_lt _ (by decide)⟩,1)]

/-- The actual original full (not modular) Taylor rows are covered. -/
theorem exactCover_ok : homogeneousCoverCheck 9 3 1 1 cols rowMatrix comb=true := by
  decide +kernel

def pivot : Fin 10 ⊕ Fin 1 ≃ Fin 11 := finSumFinEquiv

def inverse : Matrix (Fin 10) (Fin 10) (ZMod 1009) :=
  !![364, 244, 678, 167, 928, 163, 836, 582, 222, 862;
    604, 415, 288, 674, 754, 430, 738, 229, 643, 270;
    270, 731, 803, 693, 252, 457, 532, 975, 161, 171;
    663, 167, 522, 23, 274, 680, 970, 816, 598, 332;
    360, 898, 578, 638, 592, 818, 781, 690, 968, 740;
    542, 43, 652, 430, 406, 62, 636, 960, 791, 523;
    243, 289, 126, 839, 635, 396, 992, 299, 22, 195;
    725, 785, 947, 673, 782, 426, 663, 145, 919, 998;
    293, 231, 739, 37, 641, 989, 456, 808, 898, 962;
    31, 143, 349, 987, 837, 513, 730, 614, 71, 770]

theorem inverse_ok : inverse*reduceMat 1009 (pivotBlock rowMatrix pivot)=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

def kernel : Fin 11→ZMod 1009 := ![514, 341, 621, 957, 275, 525, 925, 147, 74, 757, 1]

theorem kernel_ok : reduceMat 1009 rowMatrix *ᵥ kernel=0 := by
  funext i
  revert i
  decide +kernel

def system : MonomialSystem 9 3 3 1009 where
  n := 3
  N := 11
  R := 10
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
  W := 6
  hw := by decide
  budget := by decide
  lo := -6
  hi := 2
  exponent_bounds := by decide

def topColumns : Finset (Fin 11) :=
  topIndices Finset.univ 9 3 3 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 6

theorem top_ok : topColumns=({3,4,7,9,10}:Finset (Fin 11)) := by decide +kernel

def homogeneousPoly (a b : ZMod 1009) : ZMod 1009 :=
  27*b^8+759*a^2*b^6+441*a^4*b^4+957*a^6*b^2+275*a^8

/-- Exact polynomial readback from the REAL kernel vector and
the REAL pre-reduction top support. -/
theorem value_formula (a b : ZMod 1009) : system.value kernel a b=homogeneousPoly a b := by
  change homogeneousTopLinear topColumns 3 3 (fun i=>(cols i).v) (fun i=>(cols i).s)
    kernel (-6) 2 a b=homogeneousPoly a b
  unfold homogeneousTopLinear
  rw [top_ok,Finset.sum_insert (by decide : (3:Fin 11)∉({4,7,9,10}:Finset (Fin 11))),
    Finset.sum_insert (by decide : (4:Fin 11)∉({7,9,10}:Finset (Fin 11))),
    Finset.sum_insert (by decide : (7:Fin 11)∉({9,10}:Finset (Fin 11))),
    Finset.sum_insert (by decide : (9:Fin 11)∉({10}:Finset (Fin 11))),Finset.sum_singleton]
  change (957:ZMod 1009)*3^0*a^6*b^2+
    ((275:ZMod 1009)*3^0*a^8*b^0+
    ((147:ZMod 1009)*3^1*a^4*b^4+
    ((757:ZMod 1009)*3^2*a^2*b^6+
      (1:ZMod 1009)*3^3*a^0*b^8)))=homogeneousPoly a b
  rw [show (147:ZMod 1009)*3^1=441 by decide,
    show (757:ZMod 1009)*3^2=759 by decide,
    show (1:ZMod 1009)*3^3=27 by decide]
  unfold homogeneousPoly
  ring

def affinePoly (a : ZMod 1009) : ZMod 1009 := homogeneousPoly a 1

def blockOK (b : ℕ) : Bool :=
  (List.range 32).all fun j => decide (affinePoly ((32*b+j:ℕ):ZMod 1009)≠0)

def groupOK (g : ℕ) : Bool :=
  (List.range 8).all fun j => blockOK (8*g+j)

-- Four modest direct kernel checks. The 1024 evaluated naturals
-- cover every one of the 1009 residues (with a harmless overlap).
private theorem group0 : groupOK 0=true := by decide +kernel
private theorem group1 : groupOK 1=true := by decide +kernel
private theorem group2 : groupOK 2=true := by decide +kernel
private theorem group3 : groupOK 3=true := by decide +kernel

private theorem group_ok (g : ℕ) (hg : g<4) : groupOK g=true := by
  have h : g=0 ∨ g=1 ∨ g=2 ∨ g=3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact group0
  · exact group1
  · exact group2
  · exact group3

/-- Every affine projective representative, not a random sample. -/
theorem affine_nonzero (t : ZMod 1009) : affinePoly t≠0 := by
  let b := t.val/32
  let j := t.val%32
  let g := b/8
  let h := b%8
  have ht : t.val<1009 := ZMod.val_lt t
  have hb : b<32 := by dsimp [b]; omega
  have hg : g<4 := by dsimp [g]; omega
  have hh : h<8 := Nat.mod_lt _ (by decide)
  have hj : j<32 := Nat.mod_lt _ (by decide)
  have eg := group_ok g hg
  unfold groupOK at eg
  have eb := List.all_eq_true.mp eg h (List.mem_range.mpr hh)
  have he : 8*g+h=b := Nat.div_add_mod b 8
  rw [he] at eb
  unfold blockOK at eb
  have ej := List.all_eq_true.mp eb j (List.mem_range.mpr hj)
  have ez : affinePoly ((32*b+j:ℕ):ZMod 1009)≠0 := of_decide_eq_true ej
  have hv : 32*b+j=t.val := Nat.div_add_mod t.val 32
  rw [hv,ZMod.natCast_zmod_val] at ez
  exact ez

theorem infinity_nonzero : system.value kernel 1 0≠0 := by
  rw [value_formula]
  decide

/-- Verified coverage of every nonzero pair on the actual
projective residue line by this one true matrix/kernel. -/
theorem projective_covered : ∀ a b : ZMod 1009,a≠0 ∨ b≠0 →
    ∃ (sys : MonomialSystem 9 3 3 1009) (z : Fin sys.N→ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  apply coverage_from_representatives
  · intro t
    refine ⟨system,kernel,kernel_ok,?_⟩
    rw [value_formula]
    exact affine_nonzero t
  · exact ⟨system,kernel,kernel_ok,infinity_nonzero⟩

/-- A fully actual finite-kernel exclusion, with no remaining
arithmetic certificate premise, for the frozen centered 9+3,
integer-sloped (d=3), one-pole geometry. -/
theorem no_centered_nine_three_three {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels 9) (centeredLabels 3) F G).card≤1)
    (hD : G.M=3*F.M) : False :=
  no_centered_of_projective_exclusion 9 3 3 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerNineThreeThree

#print axioms Conjectures.Erdos.P931.IntegerNineThreeThree.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerNineThreeThree.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerNineThreeThree.kernel_ok
#print axioms Conjectures.Erdos.P931.IntegerNineThreeThree.top_ok
#print axioms Conjectures.Erdos.P931.IntegerNineThreeThree.value_formula
#print axioms Conjectures.Erdos.P931.IntegerNineThreeThree.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerNineThreeThree.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerNineThreeThree.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerNineThreeThree.no_centered_nine_three_three
