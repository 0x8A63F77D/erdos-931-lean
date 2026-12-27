module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0K

@[expose] public section

/-! Frozen multi-system (22,4,7) codes="k"
(k: 132x141):
sharded sparse Markowitz LU composition via no_centered_of_projective_exclusion. -/
namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def coverPolysRev : List (List Nat) := [Sys0_K.poly4Rev, Sys0_K.poly5Rev]
private theorem group0 : groupCheck (anyPolyNonzero coverPolysRev) 0 = true := by decide +kernel
private theorem group1 : groupCheck (anyPolyNonzero coverPolysRev) 1 = true := by decide +kernel
private theorem group2 : groupCheck (anyPolyNonzero coverPolysRev) 2 = true := by decide +kernel
private theorem group3 : groupCheck (anyPolyNonzero coverPolysRev) 3 = true := by decide +kernel

theorem affine_nonzero (t : ZMod 1009) :
    ∃ p ∈ coverPolysRev, (evalHornerRev p t.val : ZMod 1009) ≠ 0 :=
  exists_nonzero_of_groups coverPolysRev group0 group1 group2 group3 t

theorem infinity_nonzero : Sys0_K.system.value Sys0_K.kernel5 1 0 ≠ 0 := by
  rw [Sys0_K.value5_formula, evalHomogFrom_one_zero Sys0_K.poly5 0 16 (by decide) (by decide)]
  decide

theorem projective_covered : ∀ a b : ZMod 1009, a ≠ 0 ∨ b ≠ 0 →
    ∃ (sys : MonomialSystem 22 4 7 1009) (z : Fin sys.N → ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z = 0 ∧ sys.value z a b ≠ 0 := by
  apply coverage_from_representatives
  · intro t
    obtain ⟨p, hp, hne⟩ := affine_nonzero t
    simp only [coverPolysRev, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [← Sys0_K.poly4_rev] at hne
      refine ⟨Sys0_K.system, Sys0_K.kernel4, Sys0_K.kernel4_ok, ?_⟩
      rw [Sys0_K.value4_formula, show 16 = Sys0_K.poly4.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys0_K.poly4 t]
    · rw [← Sys0_K.poly5_rev] at hne
      refine ⟨Sys0_K.system, Sys0_K.kernel5, Sys0_K.kernel5_ok, ?_⟩
      rw [Sys0_K.value5_formula, show 16 = Sys0_K.poly5.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys0_K.poly5 t]
  · exact ⟨Sys0_K.system, Sys0_K.kernel5, Sys0_K.kernel5_ok, infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles = ∅) (hGP : G.poles = ∅)
    (hj : (exceptional (centeredLabels 22) (centeredLabels 4) F G).card ≤ 1)
    (hD : G.M = 7 * F.M) : False :=
  no_centered_of_projective_exclusion 22 4 7 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.no_centered
