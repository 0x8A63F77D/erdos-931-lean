module
public import Erdos931.Integer.Parameters.K13L4D4.IntegerK13L4D4Shard25Value0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK13L4D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def pointCheck (t : ZMod 1009) : Bool := decide (poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0 ∨ poly3 t 1≠0)
theorem group0 : groupCheck pointCheck 0=true := by decide +kernel
theorem group1 : groupCheck pointCheck 1=true := by decide +kernel
theorem group2 : groupCheck pointCheck 2=true := by decide +kernel
theorem group3 : groupCheck pointCheck 3=true := by decide +kernel
theorem affine_nonzero (t : ZMod 1009) : poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0 ∨ poly3 t 1≠0 :=
  of_decide_eq_true (affine_of_groups pointCheck group0 group1 group2 group3 t)
theorem infinity_nonzero : system.value kernel2 1 0≠0 := by rw [value2_formula]; decide

theorem projective_covered : ∀ a b : ZMod 1009,a≠0 ∨ b≠0 →
    ∃ (sys : MonomialSystem 13 4 4 1009) (z : Fin sys.N→ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  apply coverage_from_representatives
  · intro t
    rcases affine_nonzero t with h0|h1|h2|h3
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
  · exact ⟨system,kernel2,kernel2_ok,infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels 13) (centeredLabels 4) F G).card≤1)
    (hD : G.M=4*F.M) : False :=
  no_centered_of_projective_exclusion 13 4 4 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK13L4D4

#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.value1_formula
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.value2_formula
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.kernel3_ok
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.value3_formula
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK13L4D4.no_centered
