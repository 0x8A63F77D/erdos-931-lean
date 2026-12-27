module
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0J

@[expose] public section

/-! Frozen multi-system (24,3,10) codes="j"
(j: 108x120):
sharded sparse Markowitz LU composition via no_centered_of_projective_exclusion. -/
namespace Conjectures.Erdos.P931.IntegerMultiK24L3D10
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def coverPolysRev : List (List Nat) := [Sys0_J.poly10Rev]
private theorem group0 : groupCheck (anyPolyNonzero coverPolysRev) 0 = true := by decide +kernel
private theorem group1 : groupCheck (anyPolyNonzero coverPolysRev) 1 = true := by decide +kernel
private theorem group2 : groupCheck (anyPolyNonzero coverPolysRev) 2 = true := by decide +kernel
private theorem group3 : groupCheck (anyPolyNonzero coverPolysRev) 3 = true := by decide +kernel

theorem affine_nonzero (t : ZMod 1009) :
    ∃ p ∈ coverPolysRev, (evalHornerRev p t.val : ZMod 1009) ≠ 0 :=
  exists_nonzero_of_groups coverPolysRev group0 group1 group2 group3 t

theorem infinity_nonzero : Sys0_J.system.value Sys0_J.kernel0 1 0 ≠ 0 := by
  rw [Sys0_J.value0_formula, evalHomogFrom_one_zero Sys0_J.poly0 0 12 (by decide) (by decide)]
  decide

theorem projective_covered : ∀ a b : ZMod 1009, a ≠ 0 ∨ b ≠ 0 →
    ∃ (sys : MonomialSystem 24 3 10 1009) (z : Fin sys.N → ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z = 0 ∧ sys.value z a b ≠ 0 := by
  apply coverage_from_representatives
  · intro t
    obtain ⟨p, hp, hne⟩ := affine_nonzero t
    rw [show p = Sys0_J.poly10Rev by simpa [coverPolysRev] using hp, ← Sys0_J.poly10_rev] at hne
    refine ⟨Sys0_J.system, Sys0_J.kernel10, Sys0_J.kernel10_ok, ?_⟩
    rw [Sys0_J.value10_formula, show 12 = Sys0_J.poly10.length - 1 by decide]
    rwa [← evalHornerRev_sound Sys0_J.poly10 t]
  · exact ⟨Sys0_J.system, Sys0_J.kernel0, Sys0_J.kernel0_ok, infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles = ∅) (hGP : G.poles = ∅)
    (hj : (exceptional (centeredLabels 24) (centeredLabels 3) F G).card ≤ 1)
    (hD : G.M = 10 * F.M) : False :=
  no_centered_of_projective_exclusion 24 3 10 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D10

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.no_centered
