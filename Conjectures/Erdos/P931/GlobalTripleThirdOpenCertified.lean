module
public import Conjectures.Erdos.P931.GlobalTripleCellCore
public import Conjectures.Erdos.P931.TripleProjective
public import Conjectures.Erdos.P931.JetThirdThirdOpenAllBlocks

@[expose] public section

namespace Conjectures.Erdos.P931
open JetThirdCore ProjectiveTransport TripleProjective
noncomputable section

theorem thirdOpenCertified_from_rows (hrows : ∀ (t : TaylorType) (u v : ℕ) (c : Coord),
      t.i ≤ 1 → t.j ≤ 1 → 0 < t.x → 0 < t.y → 0 < t.threshold →
      c.a+2*c.b+3*c.c < t.blockHeight u v →
      contractedRow (thirdOpenGroups.map ZJetGroup.toQ) t.i t.j t.p t.r u v c.a c.b c.c = 0) (z : ℚ) (ha : (5/4:ℚ) < z) (hb : z < (4/3:ℚ)) :
    CertifiedTripleSlope z := by
  have hs := thirdOpenSupport
  have hα : ((15:ℤ):ℚ)/((12:ℤ):ℚ) = (5/4:ℚ) := by norm_num
  have hβ : ((16:ℤ):ℚ)/((12:ℤ):ℚ) = (4/3:ℚ) := by norm_num
  have hq : 0 < evalCoeffs (headCoeffs thirdOpenGroups 26 (-10)) z := by
    rw [headCoeffs_sound]
    exact thirdOpenPos z ha hb
  exact ⟨thirdOpenGroups, tripleZWeights_of_support thirdOpenGroups 15 16 12 hs,
    tripleFiniteRows_from_contracted thirdOpenGroups hrows,
    triplePole_open thirdOpenGroups 15 16 12 (by decide) hs z
      (by rw [hα]; exact ha) (by rw [hβ]; exact hb) hq⟩

theorem thirdOpenCertified (z : ℚ) (ha : (5/4:ℚ) < z) (hb : z < (4/3:ℚ)) :
    CertifiedTripleSlope z :=
  thirdOpenCertified_from_rows thirdOpenAllContracted z ha hb

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.thirdOpenCertified
