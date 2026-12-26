module
public import Conjectures.Erdos.P931.GlobalTripleCellCore
public import Conjectures.Erdos.P931.TripleProjective
public import Conjectures.Erdos.P931.JetThirdFourthOpenAllBlocks

@[expose] public section

namespace Conjectures.Erdos.P931
open JetThirdCore ProjectiveTransport TripleProjective
noncomputable section

theorem fourthOpenCertified_from_rows (hrows : ∀ (t : TaylorType) (u v : ℕ) (c : Coord),
      t.i ≤ 1 → t.j ≤ 1 → 0 < t.x → 0 < t.y → 0 < t.threshold →
      c.a+2*c.b+3*c.c < t.blockHeight u v →
      contractedRow (fourthOpenGroups.map ZJetGroup.toQ) t.i t.j t.p t.r u v c.a c.b c.c = 0) (z : ℚ) (ha : (4/3:ℚ) < z) (hb : z < (3/2:ℚ)) :
    CertifiedTripleSlope z := by
  have hs := fourthOpenSupport
  have hα : ((8:ℤ):ℚ)/((6:ℤ):ℚ) = (4/3:ℚ) := by norm_num
  have hβ : ((9:ℤ):ℚ)/((6:ℤ):ℚ) = (3/2:ℚ) := by norm_num
  have hq : 0 < evalCoeffs (headCoeffs fourthOpenGroups 26 (-10)) z := by
    rw [headCoeffs_sound]
    exact fourthOpenPos z ha hb
  exact ⟨fourthOpenGroups, tripleZWeights_of_support fourthOpenGroups 8 9 6 hs,
    tripleFiniteRows_from_contracted fourthOpenGroups hrows,
    triplePole_open fourthOpenGroups 8 9 6 (by decide) hs z
      (by rw [hα]; exact ha) (by rw [hβ]; exact hb) hq⟩

theorem fourthOpenCertified (z : ℚ) (ha : (4/3:ℚ) < z) (hb : z < (3/2:ℚ)) :
    CertifiedTripleSlope z :=
  fourthOpenCertified_from_rows fourthOpenAllContracted z ha hb

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.fourthOpenCertified
