module
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S0D
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S1E

@[expose] public section

/-! Frozen multi-system (7,4,2) codes="de"
(d: 38x39, e: 98x108):
sharded sparse Markowitz LU composition via no_centered_of_projective_exclusion. -/
namespace Conjectures.Erdos.P931.IntegerMultiK7L4D2
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def coverPolysRev : List (List Nat) := [Sys1_E.poly4Rev, Sys0_D.poly0Rev]
private theorem group0 : groupCheck (anyPolyNonzero coverPolysRev) 0 = true := by decide +kernel
private theorem group1 : groupCheck (anyPolyNonzero coverPolysRev) 1 = true := by decide +kernel
private theorem group2 : groupCheck (anyPolyNonzero coverPolysRev) 2 = true := by decide +kernel
private theorem group3 : groupCheck (anyPolyNonzero coverPolysRev) 3 = true := by decide +kernel

theorem affine_nonzero (t : ZMod 1009) :
    ∃ p ∈ coverPolysRev, (evalHornerRev p t.val : ZMod 1009) ≠ 0 :=
  exists_nonzero_of_groups coverPolysRev group0 group1 group2 group3 t

theorem infinity_nonzero : Sys0_D.system.value Sys0_D.kernel0 1 0 ≠ 0 := by
  rw [Sys0_D.value0_formula, evalHomogFrom_one_zero Sys0_D.poly0 0 16 (by decide) (by decide)]
  decide

theorem projective_covered : ∀ a b : ZMod 1009, a ≠ 0 ∨ b ≠ 0 →
    ∃ (sys : MonomialSystem 7 4 2 1009) (z : Fin sys.N → ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z = 0 ∧ sys.value z a b ≠ 0 := by
  apply coverage_from_representatives
  · intro t
    obtain ⟨p, hp, hne⟩ := affine_nonzero t
    simp only [coverPolysRev, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [← Sys1_E.poly4_rev] at hne
      refine ⟨Sys1_E.system, Sys1_E.kernel4, Sys1_E.kernel4_ok, ?_⟩
      rw [Sys1_E.value4_formula, show 20 = Sys1_E.poly4.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys1_E.poly4 t]
    · rw [← Sys0_D.poly0_rev] at hne
      refine ⟨Sys0_D.system, Sys0_D.kernel0, Sys0_D.kernel0_ok, ?_⟩
      rw [Sys0_D.value0_formula, show 16 = Sys0_D.poly0.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys0_D.poly0 t]
  · exact ⟨Sys0_D.system, Sys0_D.kernel0, Sys0_D.kernel0_ok, infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles = ∅) (hGP : G.poles = ∅)
    (hj : (exceptional (centeredLabels 7) (centeredLabels 4) F G).card ≤ 1)
    (hD : G.M = 2 * F.M) : False :=
  no_centered_of_projective_exclusion 7 4 2 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerMultiK7L4D2

#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.no_centered
