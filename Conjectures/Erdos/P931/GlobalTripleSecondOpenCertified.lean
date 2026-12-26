module
public import Conjectures.Erdos.P931.GlobalTripleCellCore
public import Conjectures.Erdos.P931.TripleProjective
public import Conjectures.Erdos.P931.JetThirdSecondOpenAllBlocks

@[expose] public section

namespace Conjectures.Erdos.P931
open JetThirdCore ProjectiveTransport TripleProjective
noncomputable section

theorem secondOpenCertified_from_rows (hrows : ∀ (t : TaylorType) (u v : ℕ) (c : Coord),
      t.i ≤ 1 → t.j ≤ 1 → 0 < t.x → 0 < t.y → 0 < t.threshold →
      c.a+2*c.b+3*c.c < t.blockHeight u v →
      contractedRow (secondOpenGroups.map ZJetGroup.toQ) t.i t.j t.p t.r u v c.a c.b c.c = 0) (z : ℚ) (ha : (7/6:ℚ) < z) (hb : z < (5/4:ℚ)) :
    CertifiedTripleSlope z := by
  have hs := secondOpenSupport
  have hα : ((28:ℤ):ℚ)/((24:ℤ):ℚ) = (7/6:ℚ) := by norm_num
  have hβ : ((30:ℤ):ℚ)/((24:ℤ):ℚ) = (5/4:ℚ) := by norm_num
  have hq : 0 < evalCoeffs (headCoeffs secondOpenGroups 26 (-10)) z := by
    rw [headCoeffs_sound]
    exact secondOpenPos z ha hb
  exact ⟨secondOpenGroups, tripleZWeights_of_support secondOpenGroups 28 30 24 hs,
    tripleFiniteRows_from_contracted secondOpenGroups hrows,
    triplePole_open secondOpenGroups 28 30 24 (by decide) hs z
      (by rw [hα]; exact ha) (by rw [hβ]; exact hb) hq⟩

theorem secondOpenCertified (z : ℚ) (ha : (7/6:ℚ) < z) (hb : z < (5/4:ℚ)) :
    CertifiedTripleSlope z :=
  secondOpenCertified_from_rows secondOpenAllContracted z ha hb

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.secondOpenCertified
