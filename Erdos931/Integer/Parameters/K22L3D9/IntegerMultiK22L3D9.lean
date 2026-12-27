module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0J

@[expose] public section

/-! Frozen multi-system (22,3,9) codes="j"
(j: 99x114):
sharded sparse Markowitz LU composition via no_centered_of_projective_exclusion. -/
namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def coverPolysRev : List (List Nat) := [Sys0_J.poly13Rev]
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
    ∃ (sys : MonomialSystem 22 3 9 1009) (z : Fin sys.N → ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z = 0 ∧ sys.value z a b ≠ 0 := by
  apply coverage_from_representatives
  · intro t
    obtain ⟨p, hp, hne⟩ := affine_nonzero t
    rw [show p = Sys0_J.poly13Rev by simpa [coverPolysRev] using hp, ← Sys0_J.poly13_rev] at hne
    refine ⟨Sys0_J.system, Sys0_J.kernel13, Sys0_J.kernel13_ok, ?_⟩
    rw [Sys0_J.value13_formula, show 12 = Sys0_J.poly13.length - 1 by decide]
    rwa [← evalHornerRev_sound Sys0_J.poly13 t]
  · exact ⟨Sys0_J.system, Sys0_J.kernel0, Sys0_J.kernel0_ok, infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles = ∅) (hGP : G.poles = ∅)
    (hj : (exceptional (centeredLabels 22) (centeredLabels 3) F G).card ≤ 1)
    (hD : G.M = 9 * F.M) : False :=
  no_centered_of_projective_exclusion 22 3 9 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.no_centered
