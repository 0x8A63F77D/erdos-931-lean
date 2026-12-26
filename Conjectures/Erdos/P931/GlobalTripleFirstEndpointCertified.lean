module
public import Conjectures.Erdos.P931.GlobalTripleCellCore
public import Conjectures.Erdos.P931.JetThirdFirstEndpointAllBlocks
public import Conjectures.Erdos.P931.TripleProjective

@[expose] public section
namespace Conjectures.Erdos.P931
open JetThirdCore ProjectiveTransport TripleProjective
noncomputable section
def TripleSourceRows (gs : List ZJetGroup) : Prop :=
  ∀ (t : TaylorType) (u v : ℕ) (c : Coord),
      t.i ≤ 1 → t.j ≤ 1 → 0 < t.x → 0 < t.y → 0 < t.threshold →
      c.a+2*c.b+3*c.c < t.blockHeight u v →
      contractedRow (gs.map ZJetGroup.toQ) t.i t.j t.p t.r u v c.a c.b c.c = 0

theorem firstEndpointCertified_from_rows (hrows : TripleSourceRows firstEndpointGroups) : CertifiedTripleSlope (7/6:ℚ) := by
  have he : ((7:ℤ):ℚ)/((6:ℤ):ℚ) = (7/6:ℚ) := by norm_num
  have hq : 0 < evalCoeffs (headCoeffs firstEndpointGroups 26 (-10)) (((7:ℤ):ℚ)/((6:ℤ):ℚ)) := by
    rw [he,headCoeffs_sound]
    exact firstEndpointPos
  have hcert := triplePole_endpoint firstEndpointGroups 7 6 (by decide)
    [(12, 2), (26, -10)] firstEndpointEndGroups
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> norm_num)
    (by decide) hq
    (by
      intro p hp hne
      rw [he]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact firstEndpointEndZero0
      · exact False.elim (hne rfl))
  rw [he] at hcert
  exact ⟨firstEndpointGroups, tripleZWeights_of_support firstEndpointGroups 6 7 6 firstEndpointSupport,
    tripleFiniteRows_from_contracted firstEndpointGroups hrows, hcert⟩


theorem firstEndpointCertified : CertifiedTripleSlope (7/6:ℚ) :=
  firstEndpointCertified_from_rows firstEndpointAllContracted

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
theorem noTripleProjective_firstEndpoint
    (f g : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) (hg : ∀ c : K, g ≠ RatFunc.C c)
    (a h b j : K) (hh : h ≠ 0) (hj : j ≠ 0)
    (hp : pPoles f = pPoles g)
    (hbudget : (pPoles f).card +
      (symmetricDifference (pMarks f (apLabels a h)) (pMarks g (apLabels b j))).card ≤ 2)
    (hRatio : ∀ P ∈ pPoles f, (polePart P g : ℚ)/(polePart P f : ℚ) = 7/6) :
    False := by
  obtain ⟨gs, hw, hrows, hcert⟩ := firstEndpointCertified
  exact tripleProjectiveRigidity_from_certificates gs hw hrows
    f g hf hg a h b j hh hj hp hbudget (7/6) (by norm_num) (by norm_num) hRatio hcert
end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.firstEndpointCertified
#print axioms Conjectures.Erdos.P931.noTripleProjective_firstEndpoint
