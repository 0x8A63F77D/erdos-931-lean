module
public import Erdos931.Geometry.Disks.StrictDiskActualHarmonic

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def strictDiskPositiveNorm (O : ValuationSubring K) (x : K) (r : O.ValueGroup)
    (P Q : K[X]) : O.ValueGroup :=
  max 1 (strictDiskGaussRat O x r P Q)

def strictDiskComparison (O : ValuationSubring K) (x : K) (r : O.ValueGroup)
    (P Q U V : K[X]) (M D : ℕ) : O.ValueGroup :=
  (strictDiskPositiveNorm O x r P Q)^D /
    (strictDiskPositiveNorm O x r U V)^M

/-- Along a common positive annulus, the normalized multiplicative
comparison corresponding to D H_F−M H_G has the exact integer slope
D s_F−M s_G. This permits the same finite harmonic maximum principle
without real logarithms. -/
theorem strictDisk_comparison_slope (O : ValuationSubring K)
    (x : K) (r s : O.ValueGroup) (hr : r≠0) (hrs : r≤s)
    (P Q U V : K[X])
    (hP : ∀ a∈P.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hQ : ∀ a∈Q.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hU : ∀ a∈U.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hV : ∀ a∈V.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (M D : ℕ)
    (hF : 1≤strictDiskGaussRat O x r P Q) (hF' : 1≤strictDiskGaussRat O x s P Q)
    (hG : 1≤strictDiskGaussRat O x r U V) (hG' : 1≤strictDiskGaussRat O x s U V) :
    strictDiskComparison O x s P Q U V M D =
      (s/r)^((D:ℤ)*((strictDiskInnerCount O x r P.roots:ℤ)-
        strictDiskInnerCount O x r Q.roots) -
        (M:ℤ)*((strictDiskInnerCount O x r U.roots:ℤ)-
        strictDiskInnerCount O x r V.roots))*
      strictDiskComparison O x r P Q U V M D := by
  have hs : s≠0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hr) hrs).ne'
  unfold strictDiskComparison strictDiskPositiveNorm
  rw [max_eq_right hF,max_eq_right hF',max_eq_right hG,max_eq_right hG',
    strictDisk_gaussRat_slope O x r s hr hrs P Q hP hQ,
    strictDisk_gaussRat_slope O x r s hr hrs U V hU hV,mul_pow,mul_pow,
    mul_div_mul_comm]
  congr 1
  simp only [←zpow_natCast,←zpow_mul]
  rw [←zpow_sub₀ (div_ne_zero hs hr)]
  congr 1
  ring

/-- On a positive early annulus with late norm at most one at both
ends, comparison slope is D times the early radial slope. -/
theorem strictDisk_comparison_early_slope (O : ValuationSubring K)
    (x : K) (r s : O.ValueGroup) (hr : r≠0) (hrs : r≤s)
    (P Q U V : K[X])
    (hP : ∀ a∈P.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hQ : ∀ a∈Q.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (M D : ℕ)
    (hF : 1≤strictDiskGaussRat O x r P Q) (hF' : 1≤strictDiskGaussRat O x s P Q)
    (hG : strictDiskGaussRat O x r U V≤1) (hG' : strictDiskGaussRat O x s U V≤1) :
    strictDiskComparison O x s P Q U V M D =
      (s/r)^((D:ℤ)*((strictDiskInnerCount O x r P.roots:ℤ)-
        strictDiskInnerCount O x r Q.roots))*
      strictDiskComparison O x r P Q U V M D := by
  unfold strictDiskComparison strictDiskPositiveNorm
  rw [max_eq_right hF,max_eq_right hF',max_eq_left hG,max_eq_left hG']
  simp only [one_pow,div_one]
  rw [strictDisk_gaussRat_slope O x r s hr hrs P Q hP hQ,mul_pow]
  congr 1
  rw [←zpow_natCast,←zpow_mul]
  congr 1
  ring

/-- In particular, proportional actual pole orders force comparison
constant on the common positive tail. -/
theorem strictDisk_comparison_const (O : ValuationSubring K)
    (x : K) (r s : O.ValueGroup) (hr : r≠0) (hrs : r≤s)
    (P Q U V : K[X])
    (hP : ∀ a∈P.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hQ : ∀ a∈Q.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hU : ∀ a∈U.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hV : ∀ a∈V.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (M D : ℕ)
    (hF : 1≤strictDiskGaussRat O x r P Q) (hF' : 1≤strictDiskGaussRat O x s P Q)
    (hG : 1≤strictDiskGaussRat O x r U V) (hG' : 1≤strictDiskGaussRat O x s U V)
    (hprop : (D:ℤ)*((strictDiskInnerCount O x r P.roots:ℤ)-
        strictDiskInnerCount O x r Q.roots) =
        (M:ℤ)*((strictDiskInnerCount O x r U.roots:ℤ)-
        strictDiskInnerCount O x r V.roots)) :
    strictDiskComparison O x s P Q U V M D =
      strictDiskComparison O x r P Q U V M D := by
  rw [strictDisk_comparison_slope O x r s hr hrs P Q U V hP hQ hU hV M D hF hF' hG hG',
    hprop,sub_self,zpow_zero,one_mul]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_comparison_slope
#print axioms Conjectures.Erdos.P931.strictDisk_comparison_early_slope
#print axioms Conjectures.Erdos.P931.strictDisk_comparison_const
