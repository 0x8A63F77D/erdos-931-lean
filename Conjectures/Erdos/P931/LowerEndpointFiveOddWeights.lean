module
public import Conjectures.Erdos.P931.LowerEndpointArithmetic

/-! Exact L5 layer weights, with arbitrary positive multiplicity. Index r
starts at zero, and the two outer late columns use identical weights. -/
@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators

def fiveOddWeights (j i : ℕ) : List ℕ :=
  if i = 1 then
    ([[2179,2179,2179],[10835],[3576],[6619],[3457,3457,3457,1785,520]] :
      List (List ℕ))[j]?.getD []
  else
    ([[4533,2198],[4582],[8212],[6691],[2648,1013]] :
      List (List ℕ))[j]?.getD []
def fiveOddP (j i r : ℕ) : ℕ := (fiveOddWeights j i)[r]?.getD 0
def fiveOddH (j : ℕ) : ℚ := ([2256,17488,11467,15554,3730] : List ℚ)[j]?.getD 0
def fiveOddA (j : ℕ) : ℚ := -1581-45*((j:ℚ)-2)+1359*((j:ℚ)-2)^2
def fiveOddB (j : ℕ) : ℚ := -9194-147*((j:ℚ)-2)
def fiveOddK (j : ℕ) : ℚ := 261*((j:ℚ)-1)
def fiveOddCoeff (j i : ℕ) : ℚ :=
  (-1:ℚ)^j*fiveOddB j*lateWeight 3 i/(binom 4 j:ℚ)
def fiveOddLinear (j i : ℕ) : ℚ :=
  fiveOddH j-(-1:ℚ)^j*(binom 4 j:ℚ)*fiveOddK j*(lateWeight 3 i-1)
def fiveOddPrefix (j i e : ℕ) : ℚ :=
  ∑ r ∈ Finset.range e, (fiveOddP j i r:ℚ)
def fiveOddGap (j i e : ℕ) : ℚ :=
  fiveOddPrefix j i e-19630-fiveOddA j*(lateWeight 3 i-2)
    -fiveOddCoeff j i/(e:ℚ)+(e:ℚ)*fiveOddLinear j i

theorem fiveOdd_small (j i e : ℕ) (hj : j≤4) (hi : i<3)
    (he : 0<e) (h6 : e≤6) : 0≤fiveOddGap j i e := by
  interval_cases j <;> interval_cases i <;> interval_cases e <;> decide +kernel

theorem fiveOdd_coeff_bound (j i : ℕ) (hj : j≤4) (hi : i<3) :
    -37952≤fiveOddCoeff j i ∧ 1381≤fiveOddLinear j i := by
  interval_cases j <;> interval_cases i <;> decide +kernel

theorem fiveOdd_step (j i e : ℕ) (hj : j≤4) (hi : i<3) (he : 6≤e) :
    fiveOddGap j i e≤fiveOddGap j i (e+1) := by
  have hp : (0:ℚ)<(e:ℚ) := by exact_mod_cast (show 0<e by omega)
  have hh : (6:ℚ)≤(e:ℚ) := by exact_mod_cast he
  have hp' : (0:ℚ)<(e:ℚ)+1 := by positivity
  have h42 : (42:ℚ)≤(e:ℚ)*((e:ℚ)+1) := by
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hh) (show (0:ℚ)≤(e:ℚ)+7 by linarith)]
  have hd : (0:ℚ)≤1/((e:ℚ)*((e:ℚ)+1)) := by positivity
  have hdu : (1:ℚ)/((e:ℚ)*((e:ℚ)+1))≤1/42 := by
    apply (div_le_iff₀ (mul_pos hp hp')).mpr
    linarith only [h42]
  obtain ⟨hc,hl⟩ := fiveOdd_coeff_bound j i hj hi
  have hmul := mul_le_mul_of_nonneg_right hc hd
  have hmul' := mul_le_mul_of_nonpos_left hdu (show (-37952:ℚ)≤0 by norm_num)
  have hbound : -(37952/42:ℚ)≤fiveOddCoeff j i/((e:ℚ)*((e:ℚ)+1)) := by
    simpa only [div_eq_mul_inv, one_mul, neg_mul] using hmul'.trans hmul
  have hdiff : fiveOddCoeff j i/(e:ℚ)-fiveOddCoeff j i/((e:ℚ)+1)
      = fiveOddCoeff j i/((e:ℚ)*((e:ℚ)+1)) := by
    field_simp [hp.ne',hp'.ne']; ring
  have hpn : (0:ℚ)≤(fiveOddP j i e:ℚ) := by positivity
  unfold fiveOddGap fiveOddPrefix
  rw [Finset.sum_range_succ]
  push_cast
  linarith only [hbound,hdiff,hl,hpn]

theorem fiveOddPoint_bound (j i e : ℕ) (hj : j≤4) (hi : i<3) (he : 0<e) :
    19630+fiveOddA j*(lateWeight 3 i-2)+fiveOddCoeff j i/(e:ℚ)
      +(e:ℚ)*((-1:ℚ)^j*(binom 4 j:ℚ)*fiveOddK j*(lateWeight 3 i-1))
      -(e:ℚ)*fiveOddH j ≤ fiveOddPrefix j i e := by
  have hgap : 0≤fiveOddGap j i e := by
    by_cases hs : e≤6
    · exact fiveOdd_small j i e hj hi he hs
    · have tail : ∀ n : ℕ, 6≤n → 0≤fiveOddGap j i n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact fiveOdd_small j i 6 hj hi (by decide) (by decide)
        | succ n hn ih => exact ih.trans (fiveOdd_step j i n hj hi hn)
      exact tail e (by omega)
  unfold fiveOddGap fiveOddLinear at hgap
  linarith only [hgap]

theorem fiveOddH_sum : ∑ j∈Finset.range 5, fiveOddH j = (50495 : ℚ) := by decide +kernel

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveOddPoint_bound
