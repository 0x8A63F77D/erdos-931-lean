module
public import Conjectures.Erdos.P931.ComparableSinglePoleFourGrid

public section
noncomputable section
namespace Conjectures.Erdos.P931
open scoped BigOperators

/-- All five leading trace terms already exceed 3 whenever the
inverse leading ratio is at least 3/4. The rest are nonnegative. -/
theorem comparable_trace_mass_lower_five (k : ℕ) (s : ℝ)
    (hk : 5≤k) (hs : (3/4:ℝ)≤s) :
    3<∑ r∈Finset.range k,s^r := by
  have hs0 : 0≤s := by linarith
  calc
    (3:ℝ)<∑ r∈Finset.range 5,(3/4:ℝ)^r := by
      norm_num [Finset.sum_range_succ]
    _ ≤ ∑ r∈Finset.range 5,s^r := by
      apply Finset.sum_le_sum
      intro r _
      exact pow_le_pow_left₀ (by norm_num) hs _
    _ ≤ ∑ r∈Finset.range k,s^r :=
      Finset.sum_le_sum_of_subset_of_nonneg (by intro r hr; exact Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans_le hk))
        (fun r _ _=>pow_nonneg hs0 _)

/-- Combined trace for four labels when the reflected trace is also used. -/
theorem comparable_trace_four_sum (s : ℝ) :
    (∑ r∈Finset.range 4,s^r)+(∑ r∈Finset.range 4,(-s)^r)=2*(1+s^2) := by
  norm_num [Finset.sum_range_succ]
  ring

theorem comparable_trace_mass_lower_four (s : ℝ)
    (hs : (2/3:ℝ)≤s) :
    (26/9:ℝ)≤(∑ r∈Finset.range 4,s^r)+(∑ r∈Finset.range 4,(-s)^r) := by
  rw [comparable_trace_four_sum]
  have h := pow_le_pow_left₀ (show (0:ℝ)≤2/3 by norm_num) hs 2
  norm_num at h ⊢
  linarith

/-- The actual diagonal count <3m cannot equal the trace for k≥5. -/
theorem comparable_diag_trace_contradiction (k M A : ℕ) (s : ℝ)
    (hk : 5≤k) (hM : 0<M) (hs : (3/4:ℝ)≤s) (hA : A<3*M)
    (htrace : (A:ℝ)=(M:ℝ)*(∑ r∈Finset.range k,s^r)) : False := by
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have h1 := mul_lt_mul_of_pos_left (comparable_trace_mass_lower_five k s hk hs) hm
  have ha : (A:ℝ)<3*(M:ℝ) := by exact_mod_cast hA
  linarith

/-- The actual combined mass <8m/3 cannot equal the sum of traces for k=4. -/
theorem comparable_four_trace_contradiction (M A : ℕ) (s : ℝ)
    (hM : 0<M) (hs : (2/3:ℝ)≤s) (hA : 3*A<8*M)
    (htrace : (A:ℝ)=(M:ℝ)*((∑ r∈Finset.range 4,s^r)+(∑ r∈Finset.range 4,(-s)^r))) : False := by
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have h1 := mul_le_mul_of_nonneg_left (comparable_trace_mass_lower_four s hs) hm.le
  have ha : 3*(A:ℝ)<8*(M:ℝ) := by exact_mod_cast hA
  linarith

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparable_trace_mass_lower_five
#print axioms Conjectures.Erdos.P931.comparable_trace_four_sum
#print axioms Conjectures.Erdos.P931.comparable_trace_mass_lower_four
#print axioms Conjectures.Erdos.P931.comparable_diag_trace_contradiction
#print axioms Conjectures.Erdos.P931.comparable_four_trace_contradiction
