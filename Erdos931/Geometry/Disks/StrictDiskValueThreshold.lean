module
public import Erdos931.Geometry.Disks.StrictDiskGaussNorm

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Every positive value in the actual valuation group of an
algebraically closed field has a positive nth root. -/
theorem strictDisk_value_root (O : ValuationSubring K) (a : O.ValueGroup)
    (ha : a≠0) (n : ℕ) (hn : 0<n) :
    ∃ t : O.ValueGroup,t≠0 ∧ t^n=a := by
  obtain ⟨x,hx⟩ := O.valuation_surjective a
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq x hn
  refine ⟨O.valuation y,?_,?_⟩
  · intro hz
    have he : (O.valuation y)^n=a := by rw [←map_pow,hy,hx]
    rw [hz,zero_pow hn.ne'] at he
    exact ha he.symm
  · rw [←map_pow,hy,hx]

/-- Threshold subdivision for a positive-slope edge: an actual
radius ratio giving Gauss value exactly one exists between the two
end values. No topological completeness or Archimedean property. -/
theorem strictDisk_positive_threshold (O : ValuationSubring K)
    (u w : O.ValueGroup) (hu : u≠0) (huw : u≤1)
    (_hw : 1≤w) (n : ℕ) (hn : 0<n)
    (hcross : 1≤w^n*u) :
    ∃ t : O.ValueGroup,1≤t ∧ t≤w ∧ t^n*u=1 := by
  obtain ⟨t,ht,hte⟩ := strictDisk_value_root O (u⁻¹) (inv_ne_zero hu) n hn
  have hval : 1≤u⁻¹ := by
    rw [←one_div,le_div_iff₀ (pos_iff_ne_zero.mpr hu),one_mul]
    exact huw
  have htop : u⁻¹≤w^n := by
    rw [←one_div,div_le_iff₀ (pos_iff_ne_zero.mpr hu)]
    exact hcross
  refine ⟨t,?_,?_,by rw [hte,inv_mul_cancel₀ hu]⟩
  · apply (pow_le_pow_iff_left₀ zero_le zero_le hn.ne').mp
    rwa [one_pow,hte]
  · apply (pow_le_pow_iff_left₀ zero_le zero_le hn.ne').mp
    rwa [hte]

/-- Negative-slope edges have the same exact subdivision, written
without signed exponents. -/
theorem strictDisk_negative_threshold (O : ValuationSubring K)
    (u w : O.ValueGroup) (hu : 1≤u) (_hw : 1≤w) (n : ℕ) (hn : 0<n)
    (hcross : u≤w^n) :
    ∃ t : O.ValueGroup,1≤t ∧ t≤w ∧ u/t^n=1 := by
  have hu' : u≠0 := (zero_lt_one.trans_le hu).ne'
  obtain ⟨t,ht,hte⟩ := strictDisk_value_root O u hu' n hn
  refine ⟨t,?_,?_,by rw [hte,div_self hu']⟩
  · apply (pow_le_pow_iff_left₀ zero_le zero_le hn.ne').mp
    rwa [one_pow,hte]
  · apply (pow_le_pow_iff_left₀ zero_le zero_le hn.ne').mp
    rwa [hte]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_value_root
#print axioms Conjectures.Erdos.P931.strictDisk_positive_threshold
#print axioms Conjectures.Erdos.P931.strictDisk_negative_threshold
