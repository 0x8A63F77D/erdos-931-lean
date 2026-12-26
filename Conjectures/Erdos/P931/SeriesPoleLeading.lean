module
public import Conjectures.Erdos.P931.SeriesLocalDerivative

@[expose] public section

/-!
# Genuine Laurent leading terms at a common pole

The input series are actual Laurent series. We first prove the pole
Euler rule without treating the leading term as a new independent
symbol. We then construct the rational-function expansion in the
coordinate t = τ⁻¹ by an algebra homomorphism and prove its Jacobian.
-/

namespace Conjectures.Erdos.P931
open Polynomial
open scoped LaurentSeries PowerSeries
noncomputable section
variable {K : Type*} [Field K]

/-- Powers preserve a certified least possible exponent and multiply
the coefficient there, including when the coefficient is zero. -/
theorem polePowLeading (f : LS K) {r : ℤ} (hf : jetOrder r f) (n : ℕ) :
    jetOrder ((n : ℤ) * r) (f ^ n) ∧
      (f ^ n).coeff ((n : ℤ) * r) = (f.coeff r) ^ n := by
  induction n with
  | zero =>
    constructor
    · intro j hj
      simp only [Nat.cast_zero, zero_mul] at hj
      simp [pow_zero, HahnSeries.coeff_one, ne_of_lt hj]
    · simp [HahnSeries.coeff_one]
  | succ n ih =>
    have he : ((n + 1 : ℕ) : ℤ) * r = (n : ℤ) * r + r := by
      push_cast
      ring
    simp only [pow_succ, he]
    constructor
    · exact jetOrder_mul ih.1 hf
    · rw [coeff_mul_at_bound ih.1 hf, ih.2]

/-- Actual logarithmic derivative quotient when the leading derivative
coefficient cannot vanish in characteristic zero. The denominator
need not have a simple pole. -/
theorem poleEulerLeading [CharZero K] {f h : LS K} {r s : ℤ}
    (hf : jetOrder r f) (hfc : f.coeff r ≠ 0)
    (hh : jetOrder s h) (hhc : h.coeff s ≠ 0) (hs : s ≠ 0) :
    jetOrder (s - 1 - r) (LaurentSeries.derivative K h / f) ∧
      (LaurentSeries.derivative K h / f).coeff (s - 1 - r) =
        (s : K) * h.coeff s / f.coeff r := by
  have hc : (LaurentSeries.derivative K h).coeff (s - 1) =
      (s : K) * h.coeff s := by
    rw [coeff_derivative_laurent, show s - 1 + 1 = s by omega]
  have hc' : (LaurentSeries.derivative K h).coeff (s - 1) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (by exact_mod_cast hs) hhc
  have hd := coeff_div_at_bound (jetOrder_derivative hh) hf hc' hfc
  rw [hc] at hd
  exact hd

/-- The actual logarithmic differential coefficient dF/(F³−F)
at a pole of order m>0. -/
theorem poleLogLeading [CharZero K] {F : LS K} {m : ℤ}
    (hm : 0 < m) (hF : jetOrder (-m) F) (ha : F.coeff (-m) ≠ 0) :
    let f := LaurentSeries.derivative K F / (F ^ 3 - F)
    jetOrder (2 * m - 1) f ∧
      f.coeff (2 * m - 1) = (-m : K) / (F.coeff (-m)) ^ 2 := by
  dsimp only
  have hp := polePowLeading F hF 3
  change jetOrder ((3 : ℤ) * (-m)) (F ^ 3) ∧
    (F ^ 3).coeff ((3 : ℤ) * (-m)) = (F.coeff (-m)) ^ 3 at hp
  have he : (3 : ℤ) * (-m) = -3 * m := by ring
  rw [he] at hp
  have hden : jetOrder (-3 * m) (F ^ 3 - F) :=
    jetOrder_sub hp.1 (fun j hj => hF j (by omega))
  have hdenC : (F ^ 3 - F).coeff (-3 * m) = (F.coeff (-m)) ^ 3 := by
    rw [HahnSeries.coeff_sub, hp.2, hF (-3 * m) (by omega), sub_zero]
  have hden0 : (F ^ 3 - F).coeff (-3 * m) ≠ 0 := by
    rw [hdenC]
    exact pow_ne_zero _ ha
  have h := poleEulerLeading hden hden0 hF ha (by omega : -m ≠ 0)
  rw [show -m - 1 - (-3 * m) = 2 * m - 1 by omega, hdenC] at h
  refine ⟨h.1, h.2.trans ?_⟩
  push_cast
  field_simp [ha]

/-- Polynomial evaluation in the actual inverse local coordinate. -/
def infPolyAlg : K[X] →ₐ[K] LS K :=
  Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : K))

theorem infPolyAlg_monomial (n : ℕ) (a : K) :
    infPolyAlg (monomial n a) = HahnSeries.single (-(n : ℤ)) a := by
  rw [infPolyAlg, Polynomial.aeval_monomial, HahnSeries.single_pow, LaurentSeries.algebraMap_apply]
  change HahnSeries.single (0 : ℤ) a * HahnSeries.single (n • (-1 : ℤ)) ((1 : K) ^ n) = _
  rw [HahnSeries.single_mul_single]
  simp

/-- Evaluation at the inverse coordinate literally reverses the
coefficient index, with no analytic convergence assumption. -/
theorem infPolyAlg_coeff (p : K[X]) (j : ℤ) :
    (infPolyAlg p).coeff j = if j ≤ 0 then p.coeff j.natAbs else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add', Pi.add_apply, hp, hq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    rw [infPolyAlg_monomial, HahnSeries.coeff_single]
    simp only [Polynomial.coeff_monomial_apply]
    by_cases hj : j ≤ 0
    · rw [ite_eq_left hj]
      have he : j = -(n : ℤ) ↔ n = j.natAbs := by omega
      simp only [he]
    · have hn : j ≠ -(n : ℤ) := by omega
      simp [hj, hn]

theorem infPolyAlg_exact (p : K[X]) (_hp : p ≠ 0) :
    jetOrder (-(p.natDegree : ℤ)) (infPolyAlg p) ∧
      (infPolyAlg p).coeff (-(p.natDegree : ℤ)) = p.leadingCoeff := by
  constructor
  · intro j hj
    rw [infPolyAlg_coeff, ite_eq_left (by omega)]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega
  · rw [infPolyAlg_coeff, ite_eq_left (by omega)]
    rw [show (-(p.natDegree : ℤ)).natAbs = p.natDegree by omega]
    rfl

theorem infPolyAlg_ne_zero {p : K[X]} (hp : p ≠ 0) : infPolyAlg p ≠ 0 := by
  have h := (infPolyAlg_exact p hp).2
  apply HahnSeries.ne_zero_of_coeff_ne_zero (g := -(p.natDegree : ℤ))
  rw [h]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp

theorem infPolyAlg_injective : Function.Injective (infPolyAlg (K := K)) := by
  intro p q he
  by_contra hn
  apply infPolyAlg_ne_zero (sub_ne_zero.mpr hn)
  rw [map_sub, he, sub_self]

/-- Fraction field extension of evaluation at τ⁻¹, i.e. the actual
Laurent expansion at infinity. -/
def infRatAlg : RatFunc K →ₐ[K] LS K :=
  RatFunc.liftAlgHom infPolyAlg
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ infPolyAlg_injective)

theorem infRatAlg_apply_fraction (p q : K[X]) :
    infRatAlg (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      infPolyAlg p / infPolyAlg q :=
  RatFunc.liftAlgHom_apply_div _ _ _ _

theorem infRatAlg_apply (f : RatFunc K) :
    infRatAlg f = infPolyAlg f.num / infPolyAlg f.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  exact infRatAlg_apply_fraction _ _

theorem infRatAlg_injective : Function.Injective (infRatAlg (K := K)) :=
  RatFunc.liftAlgHom_injective infPolyAlg infPolyAlg_injective

/-- No extra infinity-order hypothesis: the actual order and least
coefficient agree with the degree and leading coefficients of the
reduced rational fraction. -/
theorem infRatAlg_exact (f : RatFunc K) (hf : f ≠ 0) :
    jetOrder (infinityOrder f) (infRatAlg f) ∧
      (infRatAlg f).coeff (infinityOrder f) =
        f.num.leadingCoeff / f.denom.leadingCoeff := by
  have hp := infPolyAlg_exact f.num (RatFunc.num_ne_zero hf)
  have hq := infPolyAlg_exact f.denom f.denom_ne_zero
  have hp0 : (infPolyAlg f.num).coeff (-(f.num.natDegree : ℤ)) ≠ 0 := by
    rw [hp.2]
    exact Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hf)
  have hq0 : (infPolyAlg f.denom).coeff (-(f.denom.natDegree : ℤ)) ≠ 0 := by
    rw [hq.2]
    exact Polynomial.leadingCoeff_ne_zero.mpr f.denom_ne_zero
  have he := coeff_div_at_bound hp.1 hq.1 hp0 hq0
  rw [hp.2, hq.2, show -(f.num.natDegree : ℤ) - (-(f.denom.natDegree : ℤ)) =
      infinityOrder f by unfold infinityOrder RatFunc.intDegree; omega] at he
  rw [infRatAlg_apply]
  exact he

theorem infRatAlg_order (f : RatFunc K) (hf : f ≠ 0) :
    (infRatAlg f).order = infinityOrder f := by
  have h := infRatAlg_exact f hf
  apply exactOrder_of_coeff h.1
  rw [h.2]
  exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hf))
    (Polynomial.leadingCoeff_ne_zero.mpr f.denom_ne_zero)

/-- Jacobian of t = τ⁻¹, computed on polynomials by the actual
Laurent coefficient derivative formula. -/
theorem infPolyDerivative (p : K[X]) :
    LaurentSeries.derivative K (infPolyAlg p) =
      HahnSeries.single (-2 : ℤ) (-1 : K) * infPolyAlg p.derivative := by
  ext j
  rw [coeff_derivative_laurent, HahnSeries.coeff_single_mul,
    show j - (-2 : ℤ) = j + 2 by omega, infPolyAlg_coeff, infPolyAlg_coeff]
  by_cases hj : j + 2 ≤ 0
  · rw [ite_eq_left (by omega), ite_eq_left hj, Polynomial.coeff_derivative]
    have hn : (j + 1).natAbs = (j + 2).natAbs + 1 := by omega
    rw [hn]
    have hc : ((j + 1 : ℤ) : K) = -(((j + 2).natAbs : ℕ) : K) - 1 := by
      have h := congrArg (fun x : ℤ => (x : K))
        (show j + 1 = -(((j + 2).natAbs : ℕ) : ℤ) - 1 by omega)
      simpa only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] using h
    rw [hc]
    ring
  · rw [ite_eq_right hj, mul_zero]
    by_cases hj1 : j + 1 ≤ 0
    · rw [ite_eq_left hj1, show j + 1 = 0 by omega, Int.cast_zero, zero_mul]
    · rw [ite_eq_right hj1, mul_zero]

/-- Chain rule for the actual rational derivative after the inversion
of the parameter (as opposed to an unproved derivative compatibility). -/
theorem infRatDerivative_commutes (f : RatFunc K) :
    LaurentSeries.derivative K (infRatAlg f) =
      HahnSeries.single (-2 : ℤ) (-1 : K) * infRatAlg (rationalDerivative f) := by
  have hq : infPolyAlg f.denom ≠ 0 := infPolyAlg_ne_zero f.denom_ne_zero
  rw [infRatAlg_apply f, laurent_derivative_div _ _ hq,
    rationalDerivative, infRatAlg_apply_fraction, wronskian,
    map_sub, map_mul, map_mul, map_pow, infPolyDerivative, infPolyDerivative]
  ring

/-- Pullback coefficient of an ordinary differential under inversion. -/
def inverseJacobian : LS K := HahnSeries.single (-2 : ℤ) (-1 : K)

theorem inverseJacobian_ne_zero : (inverseJacobian (K := K)) ≠ 0 := by
  apply HahnSeries.ne_zero_of_coeff_ne_zero (g := (-2 : ℤ))
  simp [inverseJacobian]

/-- The local logarithmic differential of a genuine rational function
at infinity is obtained by multiplying its global coefficient by the
inverse Jacobian. -/
theorem infLogForm (F : RatFunc K) :
    inverseJacobian * infRatAlg (rationalDerivative F / (F ^ 3 - F)) =
      LaurentSeries.derivative K (infRatAlg F) /
        ((infRatAlg F) ^ 3 - infRatAlg F) := by
  rw [map_div₀, map_sub, map_pow, infRatDerivative_commutes]
  change inverseJacobian * (infRatAlg (rationalDerivative F) /
    ((infRatAlg F) ^ 3 - infRatAlg F)) =
    (inverseJacobian * infRatAlg (rationalDerivative F)) /
    ((infRatAlg F) ^ 3 - infRatAlg F)
  ring

/-- Ratios of two global differential coefficients are unchanged by
pullback, while both differential coefficients acquire a Jacobian. -/
theorem infRatio (w v : RatFunc K) :
    infRatAlg (v / w) = (inverseJacobian * infRatAlg v) / (inverseJacobian * infRatAlg w) := by
  rw [map_div₀, mul_div_mul_left _ _ inverseJacobian_ne_zero]

/-- The actual derivation relative to a rational differential commutes
with pullback: the Jacobian acquired by dh cancels that of ω. -/
theorem infJetD (w h : RatFunc K) :
    infRatAlg (rationalDerivative h / w) =
      LaurentSeries.derivative K (infRatAlg h) / (inverseJacobian * infRatAlg w) := by
  rw [map_div₀, infRatDerivative_commutes]
  change infRatAlg (rationalDerivative h) / infRatAlg w =
    (inverseJacobian * infRatAlg (rationalDerivative h)) /
    (inverseJacobian * infRatAlg w)
  rw [mul_div_mul_left _ _ inverseJacobian_ne_zero]

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.polePowLeading
#print axioms Conjectures.Erdos.P931.poleEulerLeading
#print axioms Conjectures.Erdos.P931.poleLogLeading
#print axioms Conjectures.Erdos.P931.infPolyAlg_coeff
#print axioms Conjectures.Erdos.P931.infRatAlg_injective
#print axioms Conjectures.Erdos.P931.infRatAlg_exact
#print axioms Conjectures.Erdos.P931.infRatAlg_order
#print axioms Conjectures.Erdos.P931.infRatDerivative_commutes

#print axioms Conjectures.Erdos.P931.infLogForm
#print axioms Conjectures.Erdos.P931.infRatio
#print axioms Conjectures.Erdos.P931.infJetD

