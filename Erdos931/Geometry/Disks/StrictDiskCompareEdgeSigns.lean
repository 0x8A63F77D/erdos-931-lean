module
public import Erdos931.Geometry.Disks.StrictDiskLevelComparison

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- At a high early node, an adjacent node cannot have early norm
below one if no strict crossing remains in the grid. If the late
node is exactly unit, boundary rejection prevents adjacent late norm
from becoming positive; otherwise fixed mode follows from no strict
crossing. -/
theorem strictDisk_compare_mode (O : ValuationSubring K) (a b c d : O.ValueGroup)
    (ha : 1<a)
    (hF : ¬(a<1 ∧ 1<b ∨ b<1 ∧ 1<a))
    (hG : ¬(c<1 ∧ 1<d ∨ d<1 ∧ 1<c))
    (hb : c=1→d≤1) :
    1≤b ∧ (if decide (1<c) then 1≤c else c≤1) ∧
      (if decide (1<c) then 1≤d else d≤1) := by
  classical
  have h₁ : 1≤b := by
    by_contra! h
    exact hF (Or.inr ⟨h,ha⟩)
  refine ⟨h₁,?_⟩
  by_cases h : 1<c
  · rw [decide_eq_true h]
    change 1≤c ∧ 1≤d
    refine ⟨h.le,?_⟩
    by_contra! hh
    exact hG (Or.inr ⟨hh,h⟩)
  · rw [decide_eq_false h]
    change c≤1 ∧ d≤1
    have hc : c≤1 := le_of_not_gt h
    refine ⟨hc,?_⟩
    rcases lt_or_eq_of_le hc with hl|he
    · by_contra! h'
      exact hG (Or.inl ⟨hl,h'⟩)
    · exact hb he

/-- At a local maximum in the lower vertex, actual comparison slope
toward its parent is nonpositive, and a zero slope gives equal
comparison at the parent. -/
theorem strictDisk_compare_outward_sign (O : ValuationSubring K) (A B : Finset K)
    (r s : O.ValueGroup) (hr : r≠0) (hrs : r<s)
    (hB : B∈strictDiskLevel O A r)
    (hgap : ∀ x∈A,∀ y∈A,strictDiskDist O x y≤r ∨ s≤strictDiskDist O x y)
    (P Q U V : K[X]) (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (M D : ℕ)
    (hmax : strictDiskLevelCompare O s (strictDiskParentAt O A s B) P Q U V M D≤
      strictDiskLevelCompare O r B P Q U V M D)
    (hhigh : 1<strictDiskLevelCompare O r B P Q U V M D)
    (hF : ¬(strictDiskLevelValue O r B P Q<1 ∧ 1<strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q ∨
      strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q<1 ∧ 1<strictDiskLevelValue O r B P Q))
    (hG : ¬(strictDiskLevelValue O r B U V<1 ∧ 1<strictDiskLevelValue O s (strictDiskParentAt O A s B) U V ∨
      strictDiskLevelValue O s (strictDiskParentAt O A s B) U V<1 ∧ 1<strictDiskLevelValue O r B U V))
    (hbound : strictDiskLevelValue O r B U V=1→strictDiskLevelValue O s (strictDiskParentAt O A s B) U V≤1) :
    let q := strictDiskCompareSlope P Q U V M D (decide (1<strictDiskLevelValue O r B U V)) B
    q≤0 ∧ (q=0→strictDiskLevelCompare O s (strictDiskParentAt O A s B) P Q U V M D=
      strictDiskLevelCompare O r B P Q U V M D) := by
  dsimp only
  have hEarly := strictDisk_levelCompare_high_early O r B P Q U V M D hhigh
  obtain ⟨hF',hG₀,hG₁⟩:=strictDisk_compare_mode O _ _ _ _ hEarly hF hG hbound
  have he := strictDisk_levelCompare_edge O A B r s hr hrs.le hB hgap P Q U V hP hQ hU hV M D
    (decide (1<strictDiskLevelValue O r B U V)) hEarly.le hF' hG₀ hG₁
  have hw : 1<s/r := by rw [lt_div_iff₀ (pos_iff_ne_zero.mpr hr),one_mul];exact hrs
  refine ⟨strictDisk_slope_nonpos O _ _ _ hw (strictDisk_levelCompare_nonzero O r B P Q U V M D)
    _ he hmax,?_⟩
  intro hz
  rw [he,hz,zpow_zero,one_mul]

/-- At a local maximum in the upper vertex, actual radial slope
from a child is nonnegative, and zero gives equal comparison in
that child. The late mode is the mode of the upper vertex. -/
theorem strictDisk_compare_inward_sign (O : ValuationSubring K) (A B : Finset K)
    (r s : O.ValueGroup) (hr : r≠0) (hrs : r<s)
    (hB : B∈strictDiskLevel O A r)
    (hgap : ∀ x∈A,∀ y∈A,strictDiskDist O x y≤r ∨ s≤strictDiskDist O x y)
    (P Q U V : K[X]) (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (M D : ℕ)
    (hmax : strictDiskLevelCompare O r B P Q U V M D≤
      strictDiskLevelCompare O s (strictDiskParentAt O A s B) P Q U V M D)
    (hhigh : 1<strictDiskLevelCompare O s (strictDiskParentAt O A s B) P Q U V M D)
    (hF : ¬(strictDiskLevelValue O r B P Q<1 ∧ 1<strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q ∨
      strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q<1 ∧ 1<strictDiskLevelValue O r B P Q))
    (hG : ¬(strictDiskLevelValue O r B U V<1 ∧ 1<strictDiskLevelValue O s (strictDiskParentAt O A s B) U V ∨
      strictDiskLevelValue O s (strictDiskParentAt O A s B) U V<1 ∧ 1<strictDiskLevelValue O r B U V))
    (hbound : strictDiskLevelValue O s (strictDiskParentAt O A s B) U V=1→strictDiskLevelValue O r B U V≤1) :
    let q := strictDiskCompareSlope P Q U V M D
      (decide (1<strictDiskLevelValue O s (strictDiskParentAt O A s B) U V)) B
    0≤q ∧ (q=0→strictDiskLevelCompare O r B P Q U V M D=
      strictDiskLevelCompare O s (strictDiskParentAt O A s B) P Q U V M D) := by
  dsimp only
  have hEarly := strictDisk_levelCompare_high_early O s (strictDiskParentAt O A s B) P Q U V M D hhigh
  have hF' : ¬(strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q<1 ∧ 1<strictDiskLevelValue O r B P Q ∨
      strictDiskLevelValue O r B P Q<1 ∧ 1<strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q) := by
    rwa [or_comm]
  have hG' : ¬(strictDiskLevelValue O s (strictDiskParentAt O A s B) U V<1 ∧ 1<strictDiskLevelValue O r B U V ∨
      strictDiskLevelValue O r B U V<1 ∧ 1<strictDiskLevelValue O s (strictDiskParentAt O A s B) U V) := by
    rwa [or_comm]
  obtain ⟨hF₀,hG₁,hG₀⟩:=strictDisk_compare_mode O _ _ _ _ hEarly hF' hG' hbound
  let q := strictDiskCompareSlope P Q U V M D
      (decide (1<strictDiskLevelValue O s (strictDiskParentAt O A s B) U V)) B
  have he := strictDisk_levelCompare_edge O A B r s hr hrs.le hB hgap P Q U V hP hQ hU hV M D
    (decide (1<strictDiskLevelValue O s (strictDiskParentAt O A s B) U V)) hF₀ hEarly.le hG₀ hG₁
  change _=(s/r)^q*_ at he
  have hw : 1<s/r := by rw [lt_div_iff₀ (pos_iff_ne_zero.mpr hr),one_mul];exact hrs
  change 0≤q ∧ (q=0→_)
  constructor
  · by_contra! h
    have hh : (s/r)^q<1 := by simpa only [zpow_zero] using zpow_lt_zpow_right₀ hw h
    have hlt := mul_lt_mul_of_pos_right hh (pos_iff_ne_zero.mpr (strictDisk_levelCompare_nonzero O r B P Q U V M D))
    rw [←he,one_mul] at hlt
    exact hlt.not_ge hmax
  · intro hz
    rw [he,hz,zpow_zero,one_mul]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_compare_mode
#print axioms Conjectures.Erdos.P931.strictDisk_compare_outward_sign
#print axioms Conjectures.Erdos.P931.strictDisk_compare_inward_sign
