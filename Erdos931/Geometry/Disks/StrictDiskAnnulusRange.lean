module
public import Erdos931.Geometry.Disks.StrictDiskComparisonSlope

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- A literal signed-power segment is monotone in one of the two
directions, even in an arbitrary ordered valuation group. -/
theorem strictDisk_zpow_segment (O : ValuationSubring K)
    (u v a : O.ValueGroup) (hu : 1≤u) (huv : u≤v) (e : ℤ) :
    min a (v^e*a)≤u^e*a ∧ u^e*a≤max a (v^e*a) := by
  have hn : 0≤u := zero_le
  have hv : 0≤v := zero_le
  by_cases he : 0≤e
  · have h₁ : 1≤u^e := one_le_zpow₀ hu he
    have h₂ : u^e≤v^e := zpow_left_monoOn₀ he hn hv huv
    have h₁' : a≤u^e*a := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (show 0≤a from zero_le)
    have h₂' := mul_le_mul_of_nonneg_right h₂ (show 0≤a from zero_le)
    exact ⟨(min_le_left _ _).trans h₁',h₂'.trans (le_max_right _ _)⟩
  · have he' : e≤0 := (lt_of_not_ge he).le
    have hu' : u≠0 := (zero_lt_one.trans_le hu).ne'
    have hv' : v≠0 := (zero_lt_one.trans_le (hu.trans huv)).ne'
    have h₁ : u^e≤1 := by
      simpa only [zpow_zero] using zpow_le_zpow_right₀ hu he'
    have h₂ : v^e≤u^e := by
      have hh : 0≤-e := by omega
      have hpow := zpow_left_monoOn₀ hh hn hv huv
      change u^(-e)≤v^(-e) at hpow
      rw [zpow_neg,zpow_neg] at hpow
      have hu0 : 0<u^e := zpow_pos (pos_iff_ne_zero.mpr hu') _
      have hv0 : 0<v^e := zpow_pos (pos_iff_ne_zero.mpr hv') _
      exact (inv_le_inv₀ hu0 hv0).mp hpow
    have h₁' : u^e*a≤a := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (show 0≤a from zero_le)
    have h₂' := mul_le_mul_of_nonneg_right h₂ (show 0≤a from zero_le)
    exact ⟨(min_le_right _ _).trans h₂',h₁'.trans (le_max_left _ _)⟩

/-- Exact original rational Gauss values on a root-free annular
segment lie between their endpoint values. -/
theorem strictDisk_gaussRat_range (O : ValuationSubring K) (x : K)
    (r t s : O.ValueGroup) (hr : r≠0) (hrt : r≤t) (hts : t≤s)
    (P Q : K[X])
    (hP : ∀ a∈P.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hQ : ∀ a∈Q.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a) :
    min (strictDiskGaussRat O x r P Q) (strictDiskGaussRat O x s P Q)≤
      strictDiskGaussRat O x t P Q ∧
    strictDiskGaussRat O x t P Q≤
      max (strictDiskGaussRat O x r P Q) (strictDiskGaussRat O x s P Q) := by
  have h₁ : 1≤t/r := by rw [le_div_iff₀ (pos_iff_ne_zero.mpr hr),one_mul];exact hrt
  have h₂ : t/r≤s/r := by
    rw [div_le_iff₀ (pos_iff_ne_zero.mpr hr),div_mul_cancel₀ _ hr]
    exact hts
  rw [strictDisk_gaussRat_slope O x r t hr hrt P Q
    (fun a ha=>(hP a ha).imp_right (fun hs=>hts.trans hs))
    (fun a ha=>(hQ a ha).imp_right (fun hs=>hts.trans hs)),
    strictDisk_gaussRat_slope O x r s hr (hrt.trans hts) P Q hP hQ]
  exact strictDisk_zpow_segment O _ _ _ h₁ h₂ _

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_zpow_segment
#print axioms Conjectures.Erdos.P931.strictDisk_gaussRat_range
