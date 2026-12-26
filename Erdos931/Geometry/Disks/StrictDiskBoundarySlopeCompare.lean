module
public import Erdos931.Geometry.Disks.StrictDiskLevelComparison

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- At a unit boundary, a branch with positive early logarithmic
slope must have positive late slope, and the normalized comparison
bounds their ratio. This is exact signed-power order algebra. -/
theorem strictDisk_branch_slope_compare (O : ValuationSubring K)
    (w : O.ValueGroup) (hw : 1<w) (e f : ℤ) (he : 0<e)
    (M D : ℕ) (hD : 0<D)
    (h : (max 1 (w^e))^D/(max 1 (w^f))^M≤1) :
    0<f ∧ (D:ℤ)*e≤(M:ℤ)*f := by
  have hwpos : 0<w := zero_lt_one.trans hw
  have he' := one_lt_zpow₀ hw he
  have hf : 0<f := by
    by_contra! hf
    have hfw : w^f≤1 := by simpa only [zpow_zero] using zpow_le_zpow_right₀ hw.le hf
    rw [max_eq_left hfw,max_eq_right he'.le,one_pow,div_one] at h
    exact (one_lt_pow₀ he' hD.ne').not_ge h
  have hf' := one_lt_zpow₀ hw hf
  rw [max_eq_right he'.le,max_eq_right hf'.le,div_le_iff₀ (pow_pos (zpow_pos hwpos _) _),one_mul] at h
  have hg : w^((D:ℤ)*e)≤w^((M:ℤ)*f) := by
    rw [mul_comm (D:ℤ) e,mul_comm (M:ℤ) f,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
    exact h
  exact ⟨hf,(zpow_le_zpow_iff_right₀ hw).mp hg⟩

/-- Actual upward branch at a common unit node, with early positive
slope. The late positive slope and ratio bound follow from the
global vertex comparison at its parent. -/
theorem strictDisk_boundary_up_slope (O : ValuationSubring K) (A B : Finset K)
    (r s : O.ValueGroup) (hr : r≠0) (hrs : r<s)
    (hB : B∈strictDiskLevel O A r)
    (hgap : ∀ x∈A,∀ y∈A,strictDiskDist O x y≤r ∨ s≤strictDiskDist O x y)
    (P Q U V : K[X]) (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (M D : ℕ) (hD : 0<D)
    (hunitF : strictDiskLevelValue O r B P Q=1)
    (hunitG : strictDiskLevelValue O r B U V=1)
    (hFpos : 0<strictDiskClusterSlope P Q B)
    (hcmp : strictDiskLevelCompare O s (strictDiskParentAt O A s B) P Q U V M D≤1) :
    0<strictDiskClusterSlope U V B ∧
      (D:ℤ)*strictDiskClusterSlope P Q B≤(M:ℤ)*strictDiskClusterSlope U V B := by
  have heF := strictDisk_levelValue_edge O A B r s hr hrs.le hB hgap P Q hP hQ
  have heG := strictDisk_levelValue_edge O A B r s hr hrs.le hB hgap U V hU hV
  rw [hunitF,mul_one] at heF
  rw [hunitG,mul_one] at heG
  unfold strictDiskLevelCompare at hcmp
  rw [heF,heG] at hcmp
  have hw : 1<s/r := by rw [lt_div_iff₀ (pos_iff_ne_zero.mpr hr),one_mul];exact hrs
  exact strictDisk_branch_slope_compare O _ hw _ _ hFpos M D hD hcmp

/-- Actual inward branch at the common unit upper node. The inward
order is minus the radial slope of the child; the normalized
comparison at that child gives the same pole-inclusion ratio. -/
theorem strictDisk_boundary_down_slope (O : ValuationSubring K) (A B : Finset K)
    (r s : O.ValueGroup) (hr : r≠0) (hrs : r<s)
    (hB : B∈strictDiskLevel O A r)
    (hgap : ∀ x∈A,∀ y∈A,strictDiskDist O x y≤r ∨ s≤strictDiskDist O x y)
    (P Q U V : K[X]) (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (M D : ℕ) (hD : 0<D)
    (hunitF : strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q=1)
    (hunitG : strictDiskLevelValue O s (strictDiskParentAt O A s B) U V=1)
    (hFneg : strictDiskClusterSlope P Q B<0)
    (hcmp : strictDiskLevelCompare O r B P Q U V M D≤1) :
    strictDiskClusterSlope U V B<0 ∧
      (D:ℤ)*(-strictDiskClusterSlope P Q B)≤(M:ℤ)*(-strictDiskClusterSlope U V B) := by
  have heF := strictDisk_levelValue_edge O A B r s hr hrs.le hB hgap P Q hP hQ
  have heG := strictDisk_levelValue_edge O A B r s hr hrs.le hB hgap U V hU hV
  have hw : 1<s/r := by rw [lt_div_iff₀ (pos_iff_ne_zero.mpr hr),one_mul];exact hrs
  have hF' : strictDiskLevelValue O r B P Q=(s/r)^(-strictDiskClusterSlope P Q B) := by
    rw [hunitF] at heF
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_right heF.symm
  have hG' : strictDiskLevelValue O r B U V=(s/r)^(-strictDiskClusterSlope U V B) := by
    rw [hunitG] at heG
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_right heG.symm
  unfold strictDiskLevelCompare at hcmp
  rw [hF',hG'] at hcmp
  obtain ⟨hg,hm⟩:=strictDisk_branch_slope_compare O _ hw _ _ (neg_pos.mpr hFneg) M D hD hcmp
  exact ⟨neg_pos.mp hg,hm⟩

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_branch_slope_compare
#print axioms Conjectures.Erdos.P931.strictDisk_boundary_up_slope
#print axioms Conjectures.Erdos.P931.strictDisk_boundary_down_slope
