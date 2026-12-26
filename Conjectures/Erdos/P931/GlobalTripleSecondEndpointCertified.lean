module
public import Conjectures.Erdos.P931.GlobalTripleCellCore
public import Conjectures.Erdos.P931.JetThirdSecondEndpointAllBlocks
public import Conjectures.Erdos.P931.TripleProjective

@[expose] public section
namespace Conjectures.Erdos.P931
open JetThirdCore ProjectiveTransport TripleProjective
noncomputable section
theorem secondEndpointCertified_from_rows (hrows : ∀ (t : TaylorType) (u v : ℕ) (c : Coord),
      t.i ≤ 1 → t.j ≤ 1 → 0 < t.x → 0 < t.y → 0 < t.threshold →
      c.a+2*c.b+3*c.c < t.blockHeight u v →
      contractedRow (secondEndpointGroups.map ZJetGroup.toQ) t.i t.j t.p t.r u v c.a c.b c.c = 0) : CertifiedTripleSlope (5/4:ℚ) := by
  have he : ((30:ℤ):ℚ)/((24:ℤ):ℚ) = (5/4:ℚ) := by norm_num
  have hq : 0 < evalCoeffs (headCoeffs secondEndpointGroups 26 (-10)) (((30:ℤ):ℚ)/((24:ℤ):ℚ)) := by
    rw [he,headCoeffs_sound]
    exact secondEndpointPos
  have hcert := triplePole_endpoint secondEndpointGroups 30 24 (by decide)
    [(6, 6), (16, -2), (26, -10)] secondEndpointEndGroups
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num)
    (by decide) hq
    (by
      intro p hp hne
      rw [he]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact secondEndpointEndZero0
      · exact secondEndpointEndZero1
      · exact False.elim (hne rfl))
  rw [he] at hcert
  exact ⟨secondEndpointGroups, tripleZWeights_of_support secondEndpointGroups 28 30 24 secondEndpointSupport,
    tripleFiniteRows_from_contracted secondEndpointGroups hrows, hcert⟩


theorem secondEndpointCertified : CertifiedTripleSlope (5/4:ℚ) :=
  secondEndpointCertified_from_rows secondEndpointAllContracted

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
theorem noTripleProjective_secondEndpoint
    (f g : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) (hg : ∀ c : K, g ≠ RatFunc.C c)
    (a h b j : K) (hh : h ≠ 0) (hj : j ≠ 0)
    (hp : pPoles f = pPoles g)
    (hbudget : (pPoles f).card +
      (symmetricDifference (pMarks f (apLabels a h)) (pMarks g (apLabels b j))).card ≤ 2)
    (hRatio : ∀ P ∈ pPoles f, (polePart P g : ℚ)/(polePart P f : ℚ) = 5/4) :
    False := by
  obtain ⟨gs, hw, hrows, hcert⟩ := secondEndpointCertified
  exact tripleProjectiveRigidity_from_certificates gs hw hrows
    f g hf hg a h b j hh hj hp hbudget (5/4) (by norm_num) (by norm_num) hRatio hcert
end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.secondEndpointCertified
#print axioms Conjectures.Erdos.P931.noTripleProjective_secondEndpoint
