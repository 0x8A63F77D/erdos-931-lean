module
public import Conjectures.Erdos.P931.GlobalTripleCellCore
public import Conjectures.Erdos.P931.TripleProjective
public import Conjectures.Erdos.P931.JetThirdThirdEndpointAllBlocks

@[expose] public section

namespace Conjectures.Erdos.P931
open JetThirdCore ProjectiveTransport TripleProjective
noncomputable section

theorem thirdEndpointCertified_from_rows (hrows : ∀ (t : TaylorType) (u v : ℕ) (c : Coord),
      t.i ≤ 1 → t.j ≤ 1 → 0 < t.x → 0 < t.y → 0 < t.threshold →
      c.a+2*c.b+3*c.c < t.blockHeight u v →
      contractedRow (thirdEndpointGroups.map ZJetGroup.toQ) t.i t.j t.p t.r u v c.a c.b c.c = 0) : CertifiedTripleSlope (4/3:ℚ) := by
  have he : ((16:ℤ):ℚ)/((12:ℤ):ℚ) = (4/3:ℚ) := by norm_num
  have hq : 0 < evalCoeffs (headCoeffs thirdEndpointGroups 26 (-10)) (((16:ℤ):ℚ)/((12:ℤ):ℚ)) := by
    rw [he,headCoeffs_sound]
    exact thirdEndpointPos
  have hcert := triplePole_endpoint thirdEndpointGroups 16 12 (by decide)
    [(2, 8), (10, 2), (18, -4), (26, -10)] thirdEndpointEndGroups
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) hq
    (by
      intro p hp hne
      rw [he]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact thirdEndpointEndZero0
      · exact thirdEndpointEndZero1
      · exact thirdEndpointEndZero2
      · exact False.elim (hne rfl))
  rw [he] at hcert
  exact ⟨thirdEndpointGroups, tripleZWeights_of_support thirdEndpointGroups 15 16 12 thirdEndpointSupport,
    tripleFiniteRows_from_contracted thirdEndpointGroups hrows, hcert⟩

theorem thirdEndpointCertified : CertifiedTripleSlope (4/3:ℚ) :=
  thirdEndpointCertified_from_rows thirdEndpointAllContracted

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.thirdEndpointCertified
