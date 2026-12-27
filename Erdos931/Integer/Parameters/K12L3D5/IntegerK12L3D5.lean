module
public import Erdos931.Integer.Parameters.K12L3D5.IntegerK12L3D5Shard30Value4

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK12L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def pointCheck (t : ZMod 1009) : Bool := decide (poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0 ∨ poly3 t 1≠0 ∨ poly4 t 1≠0 ∨ poly5 t 1≠0)
theorem group0 : groupCheck pointCheck 0=true := by decide +kernel
theorem group1 : groupCheck pointCheck 1=true := by decide +kernel
theorem group2 : groupCheck pointCheck 2=true := by decide +kernel
theorem group3 : groupCheck pointCheck 3=true := by decide +kernel
theorem affine_nonzero (t : ZMod 1009) : poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0 ∨ poly3 t 1≠0 ∨ poly4 t 1≠0 ∨ poly5 t 1≠0 :=
  of_decide_eq_true (affine_of_groups pointCheck group0 group1 group2 group3 t)
theorem infinity_nonzero : system.value kernel0 1 0≠0 := by rw [value0_formula]; decide

theorem projective_covered : ∀ a b : ZMod 1009,a≠0 ∨ b≠0 →
    ∃ (sys : MonomialSystem 12 3 5 1009) (z : Fin sys.N→ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  apply coverage_from_representatives
  · intro t
    rcases affine_nonzero t with h0|h1|h2|h3|h4|h5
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
  · exact ⟨system,kernel0,kernel0_ok,infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels 12) (centeredLabels 3) F G).card≤1)
    (hD : G.M=5*F.M) : False :=
  no_centered_of_projective_exclusion 12 3 5 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK12L3D5

#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.value1_formula
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.value2_formula
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.kernel3_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.value3_formula
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.kernel4_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.value4_formula
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.kernel5_ok
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.value5_formula
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK12L3D5.no_centered
