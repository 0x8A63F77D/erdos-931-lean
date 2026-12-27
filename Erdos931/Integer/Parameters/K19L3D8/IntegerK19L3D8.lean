module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard55Value12

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def pointCheck (t : ZMod 1009) : Bool := decide (poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0 ∨ poly3 t 1≠0 ∨ poly4 t 1≠0 ∨ poly5 t 1≠0 ∨ poly6 t 1≠0 ∨ poly7 t 1≠0 ∨ poly8 t 1≠0 ∨ poly9 t 1≠0 ∨ poly10 t 1≠0 ∨ poly11 t 1≠0 ∨ poly12 t 1≠0 ∨ poly13 t 1≠0)
theorem group0 : groupCheck pointCheck 0=true := by decide +kernel
theorem group1 : groupCheck pointCheck 1=true := by decide +kernel
theorem group2 : groupCheck pointCheck 2=true := by decide +kernel
theorem group3 : groupCheck pointCheck 3=true := by decide +kernel
theorem affine_nonzero (t : ZMod 1009) : poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0 ∨ poly3 t 1≠0 ∨ poly4 t 1≠0 ∨ poly5 t 1≠0 ∨ poly6 t 1≠0 ∨ poly7 t 1≠0 ∨ poly8 t 1≠0 ∨ poly9 t 1≠0 ∨ poly10 t 1≠0 ∨ poly11 t 1≠0 ∨ poly12 t 1≠0 ∨ poly13 t 1≠0 :=
  of_decide_eq_true (affine_of_groups pointCheck group0 group1 group2 group3 t)
theorem infinity_nonzero : system.value kernel0 1 0≠0 := by rw [value0_formula]; decide

theorem projective_covered : ∀ a b : ZMod 1009,a≠0 ∨ b≠0 →
    ∃ (sys : MonomialSystem 19 3 8 1009) (z : Fin sys.N→ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  apply coverage_from_representatives
  · intro t
    rcases affine_nonzero t with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13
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
    · refine ⟨system,kernel7,kernel7_ok,?_⟩
      rw [value7_formula]
      exact h7
    · refine ⟨system,kernel8,kernel8_ok,?_⟩
      rw [value8_formula]
      exact h8
    · refine ⟨system,kernel9,kernel9_ok,?_⟩
      rw [value9_formula]
      exact h9
    · refine ⟨system,kernel10,kernel10_ok,?_⟩
      rw [value10_formula]
      exact h10
    · refine ⟨system,kernel11,kernel11_ok,?_⟩
      rw [value11_formula]
      exact h11
    · refine ⟨system,kernel12,kernel12_ok,?_⟩
      rw [value12_formula]
      exact h12
    · refine ⟨system,kernel13,kernel13_ok,?_⟩
      rw [value13_formula]
      exact h13
  · exact ⟨system,kernel0,kernel0_ok,infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels 19) (centeredLabels 3) F G).card≤1)
    (hD : G.M=8*F.M) : False :=
  no_centered_of_projective_exclusion 19 3 8 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK19L3D8

#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value1_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value2_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel3_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value3_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel4_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value4_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel5_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value5_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel6_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value6_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel7_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value7_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel8_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value8_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel9_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value9_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel10_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value10_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel11_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value11_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel12_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value12_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.kernel13_ok
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.value13_formula
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK19L3D8.no_centered
