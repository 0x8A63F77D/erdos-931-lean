module
public import Erdos931.Geometry.Disks.StrictDiskEdgeSlope
public import Erdos931.Geometry.Disks.StrictDiskValueThreshold

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

/-- On a genuine positive-slope annulus whose endpoint norms straddle
one, there is an actual affine coordinate with exact unit Gauss norm.
This inserts the boundary node without any real-log approximation. -/
theorem strictDisk_actual_positive_threshold (O : ValuationSubring K)
    (x : K) (r s : O.ValueGroup) (hr : r≠0) (hrs : r≤s)
    (P Q : K[X]) (hP : P≠0) (hQ : Q≠0)
    (hgP : ∀ a∈P.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hgQ : ∀ a∈Q.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (n : ℕ) (hn : 0<n)
    (hc : strictDiskInnerCount O x r P.roots=strictDiskInnerCount O x r Q.roots+n)
    (hsmall : strictDiskGaussRat O x r P Q≤1)
    (hbig : 1≤strictDiskGaussRat O x s P Q) :
    ∃ τ : K,τ≠0 ∧ r≤O.valuation τ ∧ O.valuation τ≤s ∧
      strictDiskGaussRat O x (O.valuation τ) P Q=1 := by
  let u := strictDiskGaussRat O x r P Q
  let w := s/r
  have hu : u≠0 := div_ne_zero (strictDisk_gaussPoly_ne_zero O x r hr P hP)
    (strictDisk_gaussPoly_ne_zero O x r hr Q hQ)
  have hw : 1≤w := by
    change 1≤s/r
    rw [le_div_iff₀ (pos_iff_ne_zero.mpr hr),one_mul]
    exact hrs
  have hd : (strictDiskInnerCount O x r P.roots:ℤ)-
      strictDiskInnerCount O x r Q.roots=(n:ℤ) := by omega
  have he := strictDisk_gaussRat_slope O x r s hr hrs P Q hgP hgQ
  rw [hd,zpow_natCast] at he
  have hcross : 1≤w^n*u := he ▸ hbig
  obtain ⟨t,ht,htw,hte⟩ := strictDisk_positive_threshold O u w hu hsmall hw n hn hcross
  have hrt : r≤r*t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (show 0≤r from zero_le)
  have hts : r*t≤s := by
    rw [mul_comm]
    exact (le_div_iff₀ (pos_iff_ne_zero.mpr hr)).mp htw
  obtain ⟨τ,hτ⟩ := O.valuation_surjective (r*t)
  have hτ' : τ≠0 := by
    intro hz
    rw [hz,map_zero] at hτ
    exact ((pos_iff_ne_zero.mpr hr).trans_le hrt).ne' hτ.symm
  refine ⟨τ,hτ',hτ ▸ hrt,hτ ▸ hts,?_⟩
  rw [hτ,strictDisk_gaussRat_slope O x r (r*t) hr hrt P Q
    (fun a ha=>(hgP a ha).imp_right (fun hs=>hts.trans hs))
    (fun a ha=>(hgQ a ha).imp_right (fun hs=>hts.trans hs)),hd,zpow_natCast,
    mul_comm r t,mul_div_cancel_right₀ _ hr]
  exact hte

/-- On a genuine negative-slope annulus whose endpoint norms straddle
one, there is an actual affine coordinate with exact unit Gauss norm.
This inserts the boundary node without any real-log approximation. -/
theorem strictDisk_actual_negative_threshold (O : ValuationSubring K)
    (x : K) (r s : O.ValueGroup) (hr : r≠0) (hrs : r≤s)
    (P Q : K[X]) (_hP : P≠0) (_hQ : Q≠0)
    (hgP : ∀ a∈P.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hgQ : ∀ a∈Q.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (n : ℕ) (hn : 0<n)
    (hc : strictDiskInnerCount O x r Q.roots=strictDiskInnerCount O x r P.roots+n)
    (hbig : 1≤strictDiskGaussRat O x r P Q)
    (hsmall : strictDiskGaussRat O x s P Q≤1) :
    ∃ τ : K,τ≠0 ∧ r≤O.valuation τ ∧ O.valuation τ≤s ∧
      strictDiskGaussRat O x (O.valuation τ) P Q=1 := by
  let u := strictDiskGaussRat O x r P Q
  let w := s/r
  have hw : 1≤w := by
    change 1≤s/r
    rw [le_div_iff₀ (pos_iff_ne_zero.mpr hr),one_mul]
    exact hrs
  have hd : (strictDiskInnerCount O x r P.roots:ℤ)-
      strictDiskInnerCount O x r Q.roots= -(n:ℤ) := by omega
  have he := strictDisk_gaussRat_slope O x r s hr hrs P Q hgP hgQ
  rw [hd,zpow_neg,zpow_natCast,inv_mul_eq_div] at he
  have hw0 : w≠0 := (zero_lt_one.trans_le hw).ne'
  have hcross : u≤w^n := by
    have hh : u/w^n≤1 := he ▸ hsmall
    exact (div_le_iff₀ (pow_pos (pos_iff_ne_zero.mpr hw0) _)).mp hh |>.trans_eq (one_mul _)
  obtain ⟨t,ht,htw,hte⟩ := strictDisk_negative_threshold O u w hbig hw n hn hcross
  have hrt : r≤r*t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (show 0≤r from zero_le)
  have hts : r*t≤s := by
    rw [mul_comm]
    exact (le_div_iff₀ (pos_iff_ne_zero.mpr hr)).mp htw
  obtain ⟨τ,hτ⟩ := O.valuation_surjective (r*t)
  have hτ' : τ≠0 := by
    intro hz
    rw [hz,map_zero] at hτ
    exact ((pos_iff_ne_zero.mpr hr).trans_le hrt).ne' hτ.symm
  refine ⟨τ,hτ',hτ ▸ hrt,hτ ▸ hts,?_⟩
  rw [hτ,strictDisk_gaussRat_slope O x r (r*t) hr hrt P Q
    (fun a ha=>(hgP a ha).imp_right (fun hs=>hts.trans hs))
    (fun a ha=>(hgQ a ha).imp_right (fun hs=>hts.trans hs)),hd,zpow_neg,zpow_natCast,
    mul_comm r t,mul_div_cancel_right₀ _ hr,inv_mul_eq_div]
  exact hte

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_actual_positive_threshold

#print axioms Conjectures.Erdos.P931.strictDisk_actual_negative_threshold
