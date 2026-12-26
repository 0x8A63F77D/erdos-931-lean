module
public import Conjectures.Erdos.P931.GlobalTripleCellCore
public import Conjectures.Erdos.P931.JetThirdFirstOpenAll
public import Conjectures.Erdos.P931.TripleProjective

@[expose] public section
namespace Conjectures.Erdos.P931
open JetThirdCore ProjectiveTransport TripleProjective
noncomputable section
theorem firstOpenCertified_from_rows (hrows : ∀ (t : TaylorType) (u v : ℕ) (c : Coord),
      t.i ≤ 1 → t.j ≤ 1 → 0 < t.x → 0 < t.y → 0 < t.threshold →
      c.a+2*c.b+3*c.c < t.blockHeight u v →
      contractedRow (firstOpenGroups.map ZJetGroup.toQ) t.i t.j t.p t.r u v c.a c.b c.c = 0) (z : ℚ) (ha : (1:ℚ) < z) (hb : z < (7/6:ℚ)) :
    CertifiedTripleSlope z := by
  have hs := supportOpen_to_cell firstOpenGroups firstOpenSupport
  have hα : ((6:ℤ):ℚ)/((6:ℤ):ℚ) = (1:ℚ) := by norm_num
  have hβ : ((7:ℤ):ℚ)/((6:ℤ):ℚ) = (7/6:ℚ) := by norm_num
  have hq : 0 < evalCoeffs (headCoeffs firstOpenGroups 26 (-10)) z := by
    rw [headCoeffs_sound]
    exact firstOpenPos z ha hb
  exact ⟨firstOpenGroups, tripleZWeights_of_support firstOpenGroups 6 7 6 hs,
    tripleFiniteRows_from_contracted firstOpenGroups hrows,
    triplePole_open firstOpenGroups 6 7 6 (by decide) hs z
      (by rw [hα]; exact ha) (by rw [hβ]; exact hb) hq⟩


theorem firstOpenCertified (z : ℚ) (ha : (1:ℚ) < z) (hb : z < (7/6:ℚ)) :
    CertifiedTripleSlope z :=
  firstOpenCertified_from_rows firstOpenAllContracted z ha hb

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
theorem noTripleProjective_firstOpen
    (f g : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) (hg : ∀ c : K, g ≠ RatFunc.C c)
    (a h b j : K) (hh : h ≠ 0) (hj : j ≠ 0)
    (hp : pPoles f = pPoles g)
    (hbudget : (pPoles f).card +
      (symmetricDifference (pMarks f (apLabels a h)) (pMarks g (apLabels b j))).card ≤ 2)
    (z : ℚ) (hz1 : 1 < z) (hz2 : z < 7/6)
    (hRatio : ∀ P ∈ pPoles f, (polePart P g : ℚ)/(polePart P f : ℚ) = z) :
    False := by
  obtain ⟨gs, hw, hrows, hcert⟩ := firstOpenCertified z hz1 hz2
  have hz3 : z < (3/2:ℚ) := lt_trans hz2 (by norm_num)
  exact tripleProjectiveRigidity_from_certificates gs hw hrows
    f g hf hg a h b j hh hj hp hbudget z hz1 hz3 hRatio hcert
end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.firstOpenCertified
#print axioms Conjectures.Erdos.P931.noTripleProjective_firstOpen
