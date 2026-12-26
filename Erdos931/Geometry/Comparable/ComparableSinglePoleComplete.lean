module
public import Erdos931.Geometry.Comparable.ComparablePolynomialEscape
public import Erdos931.Geometry.Comparable.ComparableSinglePoleSmallCase
public import Erdos931.Geometry.Comparable.ComparableSinglePoleFourClosure

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial

/-- Full comparable-growth one-pole contradiction for actual polynomial
coordinates after negating the two original starting coordinates.
No coefficient, trace, or local ramification estimate is assumed. -/
theorem noComparableSinglePole_polynomial (p g : ℂ[X]) (k l : ℕ)
    (hp : 0<p.natDegree) (hdeg : g.natDegree=p.natDegree)
    (hl : 3≤l) (hkl : l≤k)
    (hb : ((comparableIntervalMarks p k \ comparableIntervalMarks g l) ∪
      (comparableIntervalMarks g l \ comparableIntervalMarks p k)).card≤1)
    (hesc : comparableNegativeOrderedEscape p g k) : False := by
  classical
  have hg : 0<g.natDegree := by omega
  obtain ⟨hc,hreal⟩ := comparable_leading_ratio_ordered p g hdeg.symm k hesc
  rcases comparable_singlePole_reduction p g hp hdeg k l hl hkl hc hreal hb with
    ⟨b,hb',htrans⟩|⟨heq,hc',hsub,hhole⟩
  · exact comparable_escape_not_translation p g k (hl.trans hkl) hesc b hb' htrans
  · subst l
    have hbe : (comparableIntervalMarks p k \ comparableIntervalMarks g k).card≤1 :=
      (Finset.card_le_card Finset.subset_union_left).trans hb
    let c := (g.leadingCoeff/p.leadingCoeff).re
    have hcE : g.leadingCoeff/p.leadingCoeff=(c:ℂ) := Complex.ext (by simp [c]) (by simpa using hreal)
    have hs := comparable_inverse_slope_lower p g k hp hdeg (by omega) hbe hhole c hc' hcE
    by_cases hk3 : k=3
    · subst k
      obtain ⟨a,ha,hshare⟩ := comparable_uncentered_unique_exclusive p g hp hg 3 (by decide)
        hsub hbe hhole
      have hI : (Finset.range 3).image (fun j : ℕ=>(j:ℂ))=({0,1,2}:Finset ℂ) := by
        rw [show Finset.range 3=({0,1,2}:Finset ℕ) by decide]
        simp
      rw [hI] at ha hshare
      exact comparable_threeGrid_no_extra p g a hp hdeg.symm ha hshare
    · by_cases hk4 : k=4
      · subst k
        have hs' : (2/3:ℝ)≤c⁻¹ := by norm_num at hs; exact hs
        have hsE : p.leadingCoeff/g.leadingCoeff=(↑(c⁻¹):ℂ) := by
          calc
            _ = (g.leadingCoeff/p.leadingCoeff)⁻¹ := (inv_div _ _).symm
            _ = _ := by rw [hcE]; simp
        exact comparable_singlePole_four_no_extra_of_s p g hp hdeg hsub hbe (by simpa using hhole)
          c⁻¹ hs' hsE
      · exact comparable_singlePole_long_no_extra p g k hp hdeg (by omega) hsub hbe hhole c hc' hcE

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.noComparableSinglePole_polynomial
