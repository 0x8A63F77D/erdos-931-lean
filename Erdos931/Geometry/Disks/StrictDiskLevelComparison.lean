module
public import Erdos931.Geometry.Disks.StrictDiskLevelValue
public import Erdos931.Geometry.Disks.StrictDiskFiniteMaximum

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def strictDiskLevelCompare (O : ValuationSubring K) (r : O.ValueGroup)
    (B : Finset K) (P Q U V : K[X]) (M D : ℕ) : O.ValueGroup :=
  (max 1 (strictDiskLevelValue O r B P Q))^D /
    (max 1 (strictDiskLevelValue O r B U V))^M

def strictDiskCompareSlope (P Q U V : K[X]) (M D : ℕ) (gHigh : Bool)
    (B : Finset K) : ℤ :=
  (D:ℤ)*strictDiskClusterSlope P Q B -
    (if gHigh then (M:ℤ)*strictDiskClusterSlope U V B else 0)

theorem strictDisk_levelCompare_nonzero (O : ValuationSubring K) (r : O.ValueGroup)
    (B : Finset K) (P Q U V : K[X]) (M D : ℕ) :
    strictDiskLevelCompare O r B P Q U V M D≠0 := by
  unfold strictDiskLevelCompare
  exact div_ne_zero (pow_ne_zero _ ((zero_lt_one.trans_le (le_max_left _ _)).ne'))
    (pow_ne_zero _ ((zero_lt_one.trans_le (le_max_left _ _)).ne'))

theorem strictDisk_levelCompare_high_early (O : ValuationSubring K) (r : O.ValueGroup)
    (B : Finset K) (P Q U V : K[X]) (M D : ℕ)
    (h : 1<strictDiskLevelCompare O r B P Q U V M D) :
    1<strictDiskLevelValue O r B P Q := by
  by_contra! hF
  unfold strictDiskLevelCompare at h
  rw [max_eq_left hF,one_pow,lt_div_iff₀ (pow_pos
    (zero_lt_one.trans_le (le_max_left _ _)) _),one_mul] at h
  exact h.not_ge (one_le_pow₀ (le_max_left _ _))

/-- Mode-dependent comparison slopes obey actual layer harmonicity,
since both original signed root-multiplicity slopes do. -/
theorem strictDisk_compareSlope_harmonic (O : ValuationSubring K)
    (A C : Finset K) (r s : O.ValueGroup) (hrs : r≤s)
    (hC : C∈strictDiskLevel O A s) (P Q U V : K[X]) (M D : ℕ) (gHigh : Bool) :
    (∑ B∈strictDiskLevelChildren O A C r,strictDiskCompareSlope P Q U V M D gHigh B)=
      strictDiskCompareSlope P Q U V M D gHigh C := by
  cases gHigh <;> simp only [strictDiskCompareSlope,Bool.false_eq_true,ite_false,
    ite_true,sub_zero,Finset.sum_sub_distrib,←Finset.mul_sum,
    strictDisk_level_slope_harmonic O A C r s hrs hC]

private theorem strictDisk_compare_power (O : ValuationSubring K)
    (w a b : O.ValueGroup) (hw : w≠0) (e f : ℤ) (M D : ℕ) :
    (w^e*a)^D/(w^f*b)^M =
      w^((D:ℤ)*e-(M:ℤ)*f)*(a^D/b^M) := by
  rw [mul_pow,mul_pow,mul_div_mul_comm]
  congr 1
  simp only [←zpow_natCast,←zpow_mul]
  rw [←zpow_sub₀ hw]
  congr 1
  ring

/-- The normalized comparison is an actual signed-power edge
relation when early is high (or unit) and the late mode is fixed
on both endpoints. -/
theorem strictDisk_levelCompare_edge (O : ValuationSubring K) (A B : Finset K)
    (r s : O.ValueGroup) (hr : r≠0) (hrs : r≤s)
    (hB : B∈strictDiskLevel O A r)
    (hgap : ∀ x∈A,∀ y∈A,strictDiskDist O x y≤r ∨ s≤strictDiskDist O x y)
    (P Q U V : K[X]) (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (M D : ℕ) (gHigh : Bool)
    (hF : 1≤strictDiskLevelValue O r B P Q)
    (hF' : 1≤strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q)
    (hG : if gHigh then 1≤strictDiskLevelValue O r B U V else strictDiskLevelValue O r B U V≤1)
    (hG' : if gHigh then 1≤strictDiskLevelValue O s (strictDiskParentAt O A s B) U V
      else strictDiskLevelValue O s (strictDiskParentAt O A s B) U V≤1) :
    strictDiskLevelCompare O s (strictDiskParentAt O A s B) P Q U V M D=
      (s/r)^(strictDiskCompareSlope P Q U V M D gHigh B)*
        strictDiskLevelCompare O r B P Q U V M D := by
  have hs : s≠0 := ((pos_iff_ne_zero.mpr hr).trans_le hrs).ne'
  have heF := strictDisk_levelValue_edge O A B r s hr hrs hB hgap P Q hP hQ
  have heG := strictDisk_levelValue_edge O A B r s hr hrs hB hgap U V hU hV
  unfold strictDiskLevelCompare strictDiskCompareSlope
  rw [max_eq_right hF,max_eq_right hF']
  cases gHigh
  · change strictDiskLevelValue O r B U V≤1 at hG
    change strictDiskLevelValue O s (strictDiskParentAt O A s B) U V≤1 at hG'
    rw [max_eq_left hG,max_eq_left hG',heF,mul_pow]
    simp only [Bool.false_eq_true,ite_false,sub_zero,one_pow,div_one]
    congr 1
    rw [←zpow_natCast,←zpow_mul]
    congr 1
    ring
  · change 1≤strictDiskLevelValue O r B U V at hG
    change 1≤strictDiskLevelValue O s (strictDiskParentAt O A s B) U V at hG'
    rw [max_eq_right hG,max_eq_right hG',heF,heG]
    simp only [ite_true]
    exact strictDisk_compare_power O _ _ _ (div_ne_zero hs hr) _ _ M D

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_levelCompare_nonzero
#print axioms Conjectures.Erdos.P931.strictDisk_levelCompare_high_early
#print axioms Conjectures.Erdos.P931.strictDisk_compareSlope_harmonic
#print axioms Conjectures.Erdos.P931.strictDisk_levelCompare_edge
