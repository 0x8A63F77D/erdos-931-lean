module
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0D

@[expose] public section

/-! Frozen multi-system (19,4,6) codes="d"
(d: 110x117):
sharded sparse Markowitz LU composition via no_centered_of_projective_exclusion. -/
namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def coverPolysRev : List (List Nat) := [Sys0_D.poly3Rev, Sys0_D.poly4Rev]
private theorem group0 : groupCheck (anyPolyNonzero coverPolysRev) 0 = true := by decide +kernel
private theorem group1 : groupCheck (anyPolyNonzero coverPolysRev) 1 = true := by decide +kernel
private theorem group2 : groupCheck (anyPolyNonzero coverPolysRev) 2 = true := by decide +kernel
private theorem group3 : groupCheck (anyPolyNonzero coverPolysRev) 3 = true := by decide +kernel

theorem affine_nonzero (t : ZMod 1009) :
    ∃ p ∈ coverPolysRev, (evalHornerRev p t.val : ZMod 1009) ≠ 0 :=
  exists_nonzero_of_groups coverPolysRev group0 group1 group2 group3 t

theorem infinity_nonzero : Sys0_D.system.value Sys0_D.kernel4 1 0 ≠ 0 := by
  rw [Sys0_D.value4_formula, evalHomogFrom_one_zero Sys0_D.poly4 0 16 (by decide) (by decide)]
  decide

theorem projective_covered : ∀ a b : ZMod 1009, a ≠ 0 ∨ b ≠ 0 →
    ∃ (sys : MonomialSystem 19 4 6 1009) (z : Fin sys.N → ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z = 0 ∧ sys.value z a b ≠ 0 := by
  apply coverage_from_representatives
  · intro t
    obtain ⟨p, hp, hne⟩ := affine_nonzero t
    simp only [coverPolysRev, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [← Sys0_D.poly3_rev] at hne
      refine ⟨Sys0_D.system, Sys0_D.kernel3, Sys0_D.kernel3_ok, ?_⟩
      rw [Sys0_D.value3_formula, show 16 = Sys0_D.poly3.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys0_D.poly3 t]
    · rw [← Sys0_D.poly4_rev] at hne
      refine ⟨Sys0_D.system, Sys0_D.kernel4, Sys0_D.kernel4_ok, ?_⟩
      rw [Sys0_D.value4_formula, show 16 = Sys0_D.poly4.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys0_D.poly4 t]
  · exact ⟨Sys0_D.system, Sys0_D.kernel4, Sys0_D.kernel4_ok, infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles = ∅) (hGP : G.poles = ∅)
    (hj : (exceptional (centeredLabels 19) (centeredLabels 4) F G).card ≤ 1)
    (hD : G.M = 6 * F.M) : False :=
  no_centered_of_projective_exclusion 19 4 6 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerMultiK19L4D6

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.no_centered
