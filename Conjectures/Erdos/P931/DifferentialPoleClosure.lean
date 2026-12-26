module
public import Conjectures.Erdos.P931.SeriesJetOrders

@[expose] public section

/-!
# Actual global pole closure for tensor differentials

The coefficient is a genuine rational function. Finite orders come directly
from the reduced RatFunc fraction; the reciprocal coordinate for an n-fold
differential subtracts 2n from the rational-function infinity order.
The following local-to-global statements consume actual orders, not an
abstract MarkBudget or an assumed contradiction.
-/
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators LaurentSeries
noncomputable section
variable {K : Type*} [Field K]

/-- Infinity order of the n-fold differential with coefficient f. -/
def tensorInfinityOrder (n : ℕ) (f : RatFunc K) : ℤ :=
  infinityOrder f - 2 * (n : ℤ)

theorem tensorDivisorSum [IsAlgClosed K] (n : ℕ) (f : RatFunc K) (hf : f ≠ 0)
    (S : Finset K) (hS : finiteSupport f ⊆ S) :
    (∑ a ∈ S, finiteOrder f a) + tensorInfinityOrder n f = -2 * (n : ℤ) := by
  have h := divisor_sum f hf S hS
  unfold tensorInfinityOrder
  omega

/-- Transfer an actual translated Laurent lower bound to the reduced
fraction's finite order. The nonzero hypothesis is essential. -/
theorem finiteOrder_of_localJetOrder (a : K) {f : RatFunc K} (hf : f ≠ 0)
    {m : ℤ} (h : jetOrder m (ratLocalSeries a f)) : m ≤ finiteOrder f a := by
  have hn := (Polynomial.comp_X_add_C_ne_zero_iff (t := a)).mpr (RatFunc.num_ne_zero hf)
  have hd := (Polynomial.comp_X_add_C_ne_zero_iff (t := a)).mpr f.denom_ne_zero
  rw [← ratLocalSeries_order a f hf]
  apply order_of_jetOrder h
  unfold ratLocalSeries
  exact div_ne_zero (polyAsLaurent_ne_zero hn) (polyAsLaurent_ne_zero hd)

/-- The third-order 21-fold auxiliary differential is identically zero in
the single-pole case: all finite places are regular except at most one
exclusive place of order at least -18; infinity has order at least -21.
These are the local hypotheses of eq:third-exclusive, not an assumed
global degree bound. -/
theorem thirdSinglePole_zero [IsAlgClosed K] (f : RatFunc K) (ex : Finset K)
    (hcard : ex.card ≤ 1)
    (hreg : ∀ a ∉ ex, 0 ≤ finiteOrder f a)
    (hex : ∀ a ∈ ex, -18 ≤ finiteOrder f a)
    (hinf : -21 ≤ tensorInfinityOrder 21 f) : f = 0 := by
  classical
  by_contra hf
  let S := finiteSupport f ∪ ex
  have hS : finiteSupport f ⊆ S := Finset.subset_union_left
  have hsub : ex ⊆ S := Finset.subset_union_right
  have hsplit : (∑ a ∈ S \ ex, finiteOrder f a) +
        (∑ a ∈ ex, finiteOrder f a) = ∑ a ∈ S, finiteOrder f a :=
    Finset.sum_sdiff hsub
  have hrest : 0 ≤ ∑ a ∈ S \ ex, finiteOrder f a := by
    apply Finset.sum_nonneg
    intro a ha
    exact hreg a (Finset.mem_sdiff.mp ha).2
  have hbudget : -18 * (ex.card : ℤ) ≤ ∑ a ∈ ex, finiteOrder f a := by
    calc
      _ = ∑ _a ∈ ex, (-18 : ℤ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hex
  have hcard' : (ex.card : ℤ) ≤ 1 := by exact_mod_cast hcard
  have htotal := tensorDivisorSum 21 f hf S hS
  norm_num at htotal
  omega

/-- Saturation of the genuine divisor identity at the two common poles
0 and infinity. No poles at other finite points are permitted. -/
theorem twoPole_tensor_orders [IsAlgClosed K] (n : ℕ) (f : RatFunc K) (hf : f ≠ 0)
    (hreg : ∀ a : K, a ≠ 0 → 0 ≤ finiteOrder f a)
    (hzero : -(n : ℤ) ≤ finiteOrder f 0)
    (hinf : -(n : ℤ) ≤ tensorInfinityOrder n f) :
    finiteOrder f 0 = -(n : ℤ) ∧ infinityOrder f = (n : ℤ) := by
  classical
  let S := finiteSupport f ∪ ({0} : Finset K)
  have hS : finiteSupport f ⊆ S := Finset.subset_union_left
  have hsub : ({0} : Finset K) ⊆ S := Finset.subset_union_right
  have hsplit : (∑ a ∈ S \ ({0} : Finset K), finiteOrder f a) +
        finiteOrder f 0 = ∑ a ∈ S, finiteOrder f a := by
    simpa using (Finset.sum_sdiff (f := finiteOrder f) hsub)
  have hrest : 0 ≤ ∑ a ∈ S \ ({0} : Finset K), finiteOrder f a := by
    apply Finset.sum_nonneg
    intro a ha
    apply hreg a
    intro hz
    exact (Finset.mem_sdiff.mp ha).2 (by simp [hz])
  have htotal := tensorDivisorSum n f hf S hS
  unfold tensorInfinityOrder at htotal hinf
  omega

/-- Coprimeness of the actual reduced fraction prevents simultaneously
vanishing numerator and denominator at any finite parameter. -/
private theorem reduced_not_both_eval_zero (f : RatFunc K) (a : K)
    (hp : f.num.eval a = 0) (hq : f.denom.eval a = 0) : False := by
  obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom f
  have h := congrArg (fun p : K[X] => p.eval a) huv
  simp [eval_add, eval_mul, hp, hq] at h

/-- Exact reduced numerator and denominator of the surviving
two-pole differential. -/
theorem twoPole_tensor_fraction [IsAlgClosed K] {n : ℕ} (hn : 0 < n)
    (f : RatFunc K) (hf : f ≠ 0)
    (hreg : ∀ a : K, a ≠ 0 → 0 ≤ finiteOrder f a)
    (hzero : -(n : ℤ) ≤ finiteOrder f 0)
    (hinf : -(n : ℤ) ≤ tensorInfinityOrder n f) :
    f.num = C f.num.leadingCoeff ∧ f.denom = (X : K[X]) ^ n := by
  classical
  have hord := twoPole_tensor_orders n f hf hreg hzero hinf
  have hroots : ∀ a ∈ f.denom.roots, a ∈ ({0} : Finset K) := by
    intro a ha
    by_contra hnmem
    have hnez : a ≠ 0 := by
      intro hz
      exact hnmem (by simp [hz])
    have hEval := (mem_roots f.denom_ne_zero).mp ha
    have hpos := (rootMultiplicity_pos f.denom_ne_zero).mpr hEval
    have hnum : rootMultiplicity a f.num = 0 :=
      rootMultiplicity_eq_zero (show ¬ f.num.IsRoot a from
        fun he => reduced_not_both_eval_zero f a he hEval)
    have h := hreg a hnez
    unfold finiteOrder at h
    rw [hnum] at h
    omega
  have hpos0 : 0 < rootMultiplicity 0 f.denom := by
    have h := hord.1
    unfold finiteOrder at h
    omega
  have hEval0 := (rootMultiplicity_pos f.denom_ne_zero).mp hpos0
  have hnummult0 : rootMultiplicity 0 f.num = 0 :=
    rootMultiplicity_eq_zero (show ¬ f.num.IsRoot 0 from
      fun he => reduced_not_both_eval_zero f 0 he hEval0)
  have hmult : rootMultiplicity 0 f.denom = n := by
    have h := hord.1
    unfold finiteOrder at h
    rw [hnummult0] at h
    omega
  have hdeg_den : f.denom.natDegree = n := by
    have h := rootMultiplicity_sum f.denom ({0} : Finset K) hroots
    simpa [hmult] using h.symm
  have hdeg_num : f.num.natDegree = 0 := by
    have h := hord.2
    simp only [infinityOrder, RatFunc.intDegree, hdeg_den] at h
    omega
  have hnum : f.num = C f.num.leadingCoeff := by
    have h := eq_C_of_natDegree_eq_zero hdeg_num
    rw [leadingCoeff, hdeg_num]
    exact h
  obtain ⟨q, hq, _⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    f.denom f.denom_ne_zero (0 : K)
  rw [hmult, C_0, sub_zero] at hq
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hq
    exact f.denom_ne_zero hq
  have hqdeg : q.natDegree = 0 := by
    have h := congrArg natDegree hq
    rw [natDegree_mul (pow_ne_zero n X_ne_zero) hq0, natDegree_X_pow, hdeg_den] at h
    omega
  have hqmonic : q.Monic := by
    have h := (RatFunc.monic_denom f).leadingCoeff
    rw [hq, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_X, one_pow, one_mul] at h
    exact h
  have hq1 : q = 1 := hqmonic.natDegree_eq_zero.mp hqdeg
  exact ⟨hnum, by simpa [hq1] using hq⟩

/-- The global survivor is a nonzero constant times t^(-n);
multiplying by the actual coordinate t^n gives that constant. -/
theorem twoPole_tensor_constant [IsAlgClosed K] {n : ℕ} (hn : 0 < n)
    (f : RatFunc K) (hf : f ≠ 0)
    (hreg : ∀ a : K, a ≠ 0 → 0 ≤ finiteOrder f a)
    (hzero : -(n : ℤ) ≤ finiteOrder f 0)
    (hinf : -(n : ℤ) ≤ tensorInfinityOrder n f) :
    f.num.leadingCoeff ≠ 0 ∧
    f * (algebraMap K[X] (RatFunc K) X)^n =
      algebraMap K[X] (RatFunc K) (C f.num.leadingCoeff) := by
  have h := twoPole_tensor_fraction hn f hf hreg hzero hinf
  refine ⟨leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hf), ?_⟩
  have hx : algebraMap K[X] (RatFunc K) (X : K[X]) ≠ 0 :=
    RatFunc.algebraMap_ne_zero X_ne_zero
  calc
    _ = (algebraMap K[X] (RatFunc K) (C f.num.leadingCoeff) /
          (algebraMap K[X] (RatFunc K) X)^n) *
            (algebraMap K[X] (RatFunc K) X)^n := by
          conv_lhs =>
            rw [← RatFunc.num_div_denom f]
          nth_rw 1 [h.1]
          rw [h.2, map_pow]
    _ = _ := div_mul_cancel₀ _ (pow_ne_zero n hx)

/-- Actual Laurent coefficient at zero equals the fraction's
nonzero leading ratio in the saturated two-pole case. -/
theorem twoPole_localCoeff_zero [IsAlgClosed K] {n : ℕ} (hn : 0 < n)
    (f : RatFunc K) (hf : f ≠ 0)
    (hreg : ∀ a : K, a ≠ 0 → 0 ≤ finiteOrder f a)
    (hzero : -(n : ℤ) ≤ finiteOrder f 0)
    (hinf : -(n : ℤ) ≤ tensorInfinityOrder n f) :
    (ratLocalSeries 0 f).coeff (-(n : ℤ)) =
      f.num.leadingCoeff / f.denom.leadingCoeff ∧
    (ratLocalSeries 0 f).coeff (-(n : ℤ)) ≠ 0 := by
  have hfrac := twoPole_tensor_fraction hn f hf hreg hzero hinf
  have hc : f.num.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hf)
  have hnum : jetOrder 0 (polyAsLaurent (C f.num.leadingCoeff)) := by
    intro j hj
    rw [polyAsLaurent, PowerSeries.coeff_coe, ite_eq_left hj]
  have hnumc : (polyAsLaurent (C f.num.leadingCoeff)).coeff 0 =
      f.num.leadingCoeff := by
    change (polyAsLaurent (C f.num.leadingCoeff)).coeff ((0 : ℕ) : ℤ) = _
    rw [polyAsLaurent_coeff]
    simp
  have hden : jetOrder (n : ℤ) (polyAsLaurent ((X : K[X]) ^ n)) := by
    intro j hj
    rw [polyAsLaurent, PowerSeries.coeff_coe]
    by_cases hz : j < 0
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz, Polynomial.coeff_coe]
      have hne : j.natAbs ≠ n := by omega
      simp [Polynomial.coeff_X_pow, hne]
  have hdenc : (polyAsLaurent ((X : K[X]) ^ n)).coeff (n : ℤ) = 1 := by
    rw [polyAsLaurent_coeff]
    simp
  have hnumne : (polyAsLaurent (C f.num.leadingCoeff)).coeff 0 ≠ 0 := by
    rw [hnumc]
    exact hc
  have hdenne : (polyAsLaurent ((X : K[X]) ^ n)).coeff (n : ℤ) ≠ 0 := by
    rw [hdenc]
    exact one_ne_zero
  have he := (coeff_div_at_bound hnum hden hnumne hdenne).2
  rw [zero_sub, hnumc, hdenc, div_one] at he
  have hloc : (ratLocalSeries 0 f).coeff (-(n : ℤ)) = f.num.leadingCoeff := by
    unfold ratLocalSeries
    nth_rw 1 [hfrac.1]
    rw [hfrac.2]
    simp only [C_0, add_zero, Polynomial.comp_X]
    exact he
  exact ⟨by rw [hloc, (RatFunc.monic_denom f).leadingCoeff, div_one],
    by rw [hloc]; exact hc⟩

/-- Full reciprocal-tensor shift: the coefficient at j is read
from the actual rational expansion at j+2n. -/
theorem reciprocalTensor_coeff_at (n : ℕ) (s : LS K) (j : ℤ) :
    ((HahnSeries.single (-2 : ℤ) (-1 : K))^n * s).coeff j =
      (-1 : K)^n * s.coeff (j + 2 * (n : ℤ)) := by
  rw [HahnSeries.single_pow, HahnSeries.coeff_single_mul]
  have hi : j - n • (-2 : ℤ) = j + 2 * (n : ℤ) := by
    simp only [nsmul_eq_mul]
    omega
  rw [hi]

/-- Exact lower order under the actual reciprocal differential factor. -/
theorem reciprocalTensor_order_iff (n : ℕ) (s : LS K) (m : ℤ) :
    jetOrder (m - 2 * (n : ℤ)) ((HahnSeries.single (-2 : ℤ) (-1 : K))^n * s) ↔
      jetOrder m s := by
  constructor
  · intro h j hj
    have he := h (j - 2 * (n : ℤ)) (by omega)
    rw [reciprocalTensor_coeff_at, show j - 2 * (n : ℤ) + 2 * (n : ℤ) = j by omega] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · intro h j hj
    rw [reciprocalTensor_coeff_at, h _ (by omega), mul_zero]

/-- Coefficient shift from the reciprocal differential factor
(dt/du)^n = (-u^(-2))^n. This uses the actual Hahn monomial product. -/
theorem reciprocalTensor_coeff (n : ℕ) (s : LS K) :
    ((HahnSeries.single (-2 : ℤ) (-1 : K))^n * s).coeff (-(n : ℤ)) =
      (-1 : K)^n * s.coeff (n : ℤ) := by
  rw [HahnSeries.single_pow, HahnSeries.coeff_single_mul]
  have hi : -(n : ℤ) - n • (-2 : ℤ) = (n : ℤ) := by
    simp only [nsmul_eq_mul]
    omega
  rw [hi]

/-- With odd tensor weight, the nonzero coefficient at 0 and the
reciprocal-tensor leading coefficient must be opposites. The last
hypothesis is exactly the proved infinity expansion interface
(coefficient at infinityOrder = reduced leading-coefficient ratio),
not a sign or pole assumption. -/
theorem twoPole_tensor_odd_sign [IsAlgClosed K] {n : ℕ} (hn : 0 < n) (ho : Odd n)
    (f : RatFunc K) (hf : f ≠ 0)
    (hreg : ∀ a : K, a ≠ 0 → 0 ≤ finiteOrder f a)
    (hzero : -(n : ℤ) ≤ finiteOrder f 0)
    (hinf : -(n : ℤ) ≤ tensorInfinityOrder n f)
    (sInfinity : LS K)
    (hlead : sInfinity.coeff (infinityOrder f) =
      f.num.leadingCoeff / f.denom.leadingCoeff) :
    ((HahnSeries.single (-2 : ℤ) (-1 : K))^n * sInfinity).coeff (-(n : ℤ)) =
      -(ratLocalSeries 0 f).coeff (-(n : ℤ)) ∧
    (ratLocalSeries 0 f).coeff (-(n : ℤ)) ≠ 0 := by
  have ho' := twoPole_tensor_orders n f hf hreg hzero hinf
  have hl := twoPole_localCoeff_zero hn f hf hreg hzero hinf
  refine ⟨?_, hl.2⟩
  have hlead' : sInfinity.coeff (n : ℤ) =
      f.num.leadingCoeff / f.denom.leadingCoeff := by
    simpa only [ho'.2] using hlead
  rw [reciprocalTensor_coeff, ho.neg_one_pow, neg_one_mul, hlead', hl.1]

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.finiteOrder_of_localJetOrder
#print axioms Conjectures.Erdos.P931.reciprocalTensor_coeff_at
#print axioms Conjectures.Erdos.P931.reciprocalTensor_order_iff
#print axioms Conjectures.Erdos.P931.tensorDivisorSum
#print axioms Conjectures.Erdos.P931.thirdSinglePole_zero
#print axioms Conjectures.Erdos.P931.twoPole_tensor_orders
#print axioms Conjectures.Erdos.P931.twoPole_tensor_fraction
#print axioms Conjectures.Erdos.P931.twoPole_tensor_constant
#print axioms Conjectures.Erdos.P931.twoPole_localCoeff_zero
#print axioms Conjectures.Erdos.P931.reciprocalTensor_coeff
#print axioms Conjectures.Erdos.P931.twoPole_tensor_odd_sign
