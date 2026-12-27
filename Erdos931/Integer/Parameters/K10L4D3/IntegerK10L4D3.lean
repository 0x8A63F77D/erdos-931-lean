module
public import Erdos931.Integer.Parameters.K10L4D3.IntegerK10L4D3Shard23Value0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK10L4D3
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def pointCheck (t : ZMod 1009) : Bool := decide (poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0)
theorem group0 : groupCheck pointCheck 0=true := by decide +kernel
theorem group1 : groupCheck pointCheck 1=true := by decide +kernel
theorem group2 : groupCheck pointCheck 2=true := by decide +kernel
theorem group3 : groupCheck pointCheck 3=true := by decide +kernel
theorem affine_nonzero (t : ZMod 1009) : poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0 :=
  of_decide_eq_true (affine_of_groups pointCheck group0 group1 group2 group3 t)
theorem infinity_nonzero : system.value kernel1 1 0≠0 := by rw [value1_formula]; decide

theorem projective_covered : ∀ a b : ZMod 1009,a≠0 ∨ b≠0 →
    ∃ (sys : MonomialSystem 10 4 3 1009) (z : Fin sys.N→ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  apply coverage_from_representatives
  · intro t
    rcases affine_nonzero t with h0|h1|h2
    · refine ⟨system,kernel0,kernel0_ok,?_⟩
      rw [value0_formula]
      exact h0
    · refine ⟨system,kernel1,kernel1_ok,?_⟩
      rw [value1_formula]
      exact h1
    · refine ⟨system,kernel2,kernel2_ok,?_⟩
      rw [value2_formula]
      exact h2
  · exact ⟨system,kernel1,kernel1_ok,infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels 10) (centeredLabels 4) F G).card≤1)
    (hD : G.M=3*F.M) : False :=
  no_centered_of_projective_exclusion 10 4 3 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK10L4D3

#print axioms Conjectures.Erdos.P931.IntegerK10L4D3.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK10L4D3.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK10L4D3.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK10L4D3.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK10L4D3.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK10L4D3.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerK10L4D3.value1_formula
#print axioms Conjectures.Erdos.P931.IntegerK10L4D3.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerK10L4D3.value2_formula
#print axioms Conjectures.Erdos.P931.IntegerK10L4D3.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK10L4D3.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK10L4D3.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK10L4D3.no_centered
