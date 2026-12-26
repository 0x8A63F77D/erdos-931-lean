module
public import Erdos931.Geometry.Projective.P931RealPoleReduction
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.Integral

/-! Rational poles and integral values, via the rational root theorem. -/
public section
noncomputable section
namespace P931.UpstreamCurve
open scoped Polynomial
open Polynomial IsFractionRing

theorem simultaneous_integer_normalization (p q : ℚ[X]) :
    ∃ P Q : ℤ[X], ∃ b : ℤ, b ≠ 0 ∧
      P.map (algebraMap ℤ ℚ) = C (b : ℚ) * p ∧
      Q.map (algebraMap ℤ ℚ) = C (b : ℚ) * q := by
  obtain ⟨a,ha,hpa⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  obtain ⟨b,hb,hqb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  refine ⟨C b * IsLocalization.integerNormalization (nonZeroDivisors ℤ) p,
    C a * IsLocalization.integerNormalization (nonZeroDivisors ℤ) q,
    a*b, mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp ha) (mem_nonZeroDivisors_iff_ne_zero.mp hb), ?_, ?_⟩
  · rw [Polynomial.map_mul, Polynomial.map_C, hpa, Algebra.smul_def]
    change C (b : ℚ) * (C (a : ℚ) * p) = C ((a*b : ℤ) : ℚ) * p
    push_cast
    rw [map_mul]
    ring
  · rw [Polynomial.map_mul, Polynomial.map_C, hqb, Algebra.smul_def]
    change C (a : ℚ) * (C (b : ℚ) * q) = C ((a*b : ℤ) : ℚ) * q
    push_cast
    rw [map_mul]
    ring

theorem integer_value_normalized_root (p q : ℚ[X]) (P Q : ℤ[X]) (b : ℤ)
    (hp : P.map (algebraMap ℤ ℚ) = C (b : ℚ) * p)
    (hq : Q.map (algebraMap ℤ ℚ) = C (b : ℚ) * q)
    (t : ℚ) (x : ℤ) (h : p.eval t = (x : ℚ) * q.eval t) :
    aeval t (P - C x * Q) = 0 := by
  rw [aeval_def, ← eval_map, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hp, hq]
  simp [h]
  ring

theorem integral_values_finite_pole_num_bound (p q : ℚ[X]) (c : ℚ)
    (hp : p.eval c ≠ 0) (hq : q.eval c = 0) :
    ∃ B : ℕ, ∀ t : ℚ, ∀ x : ℤ, p.eval t = (x : ℚ) * q.eval t →
      (num ℤ (t-c)).natAbs ≤ B := by
  let pp := p.comp (X + C c)
  let qq := q.comp (X + C c)
  obtain ⟨P,Q,b,hb,hP,hQ⟩ := simultaneous_integer_normalization pp qq
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hp0 : P.coeff 0 ≠ 0 := by
    have h := congrArg (fun r : ℚ[X] => r.eval 0) hP
    simp [pp, eval_comp] at h
    intro hz
    exact (mul_ne_zero hb' hp) (by simpa [← coeff_zero_eq_eval_zero, hz] using h.symm)
  have hq0 : Q.coeff 0 = 0 := by
    have h := congrArg (fun r : ℚ[X] => r.eval 0) hQ
    simp [qq, eval_comp, hq] at h
    simpa only [coeff_zero_eq_eval_zero] using h
  refine ⟨(P.coeff 0).natAbs, ?_⟩
  intro t x ht
  have ht' : pp.eval (t-c) = (x : ℚ) * qq.eval (t-c) := by
    simp [pp,qq, eval_comp, sub_add_cancel, ht]
  have hd := num_dvd_of_is_root (A := ℤ) (integer_value_normalized_root pp qq P Q b hP hQ (t-c) x ht')
  simp [hq0] at hd
  exact Int.natAbs_le_of_dvd_ne_zero hd hp0

theorem integral_values_infinity_den_bound (p q : ℚ[X])
    (hdeg : q.natDegree < p.natDegree) :
    ∃ B : ℕ, ∀ t : ℚ, ∀ x : ℤ, p.eval t = (x : ℚ) * q.eval t →
      ((den ℤ t : ℤ)).natAbs ≤ B := by
  obtain ⟨P,Q,b,hb,hP,hQ⟩ := simultaneous_integer_normalization p q
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hdP := congrArg natDegree hP
  have hdQ := congrArg natDegree hQ
  rw [natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ), natDegree_C_mul hb'] at hdP hdQ
  have hd : Q.natDegree < P.natDegree := by omega
  have hp : P ≠ 0 := by intro h; rw [h, natDegree_zero] at hd; omega
  refine ⟨P.leadingCoeff.natAbs, ?_⟩
  intro t x ht
  have hd' : (C x * Q).natDegree < P.natDegree := (natDegree_C_mul_le _ _).trans_lt hd
  have hl : (P-C x*Q).leadingCoeff = P.leadingCoeff := by
    rw [leadingCoeff, natDegree_sub_eq_left_of_natDegree_lt hd', coeff_sub,
      coeff_eq_zero_of_natDegree_lt hd', sub_zero, coeff_natDegree]
  have hv := den_dvd_of_is_root (A := ℤ) (integer_value_normalized_root p q P Q b hP hQ t x ht)
  rw [hl] at hv
  exact Int.natAbs_le_of_dvd_ne_zero hv (leadingCoeff_ne_zero.mpr hp)

theorem rat_abs_num_den (t : ℚ) :
    |t| = ((num ℤ t).natAbs : ℚ) / (((den ℤ t : ℤ)).natAbs : ℚ) := by
  conv_lhs => rw [← mk'_num_den' ℤ t, abs_div]
  change |((num ℤ t : ℤ) : ℚ)| / |((den ℤ t : ℤ) : ℚ)| = _
  rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  simp only [Int.cast_natCast]

theorem rat_den_abs_pos (t : ℚ) : 0 < ((den ℤ t : ℤ)).natAbs :=
  Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp (den ℤ t).2)

theorem finite_bounded_rational_num_den (B D : ℕ) :
    {t : ℚ | (num ℤ t).natAbs ≤ B ∧ ((den ℤ t : ℤ)).natAbs ≤ D}.Finite := by
  let A := Set.Icc (-(B : ℤ)) (B : ℤ)
  let E := Set.Icc (-(D : ℤ)) (D : ℤ)
  have hA : A.Finite := Set.finite_Icc _ _
  have hE : E.Finite := Set.finite_Icc _ _
  apply ((hA.prod hE).image (fun z : ℤ × ℤ => (z.1 : ℚ)/(z.2 : ℚ))).subset
  intro t ht
  refine ⟨(num ℤ t, den ℤ t), ⟨?_, ?_⟩, ?_⟩
  · change -(B : ℤ) ≤ num ℤ t ∧ num ℤ t ≤ (B : ℤ)
    apply abs_le.mp
    rw [Int.abs_eq_natAbs]
    exact_mod_cast ht.1
  · change -(D : ℤ) ≤ (den ℤ t : ℤ) ∧ (den ℤ t : ℤ) ≤ (D : ℤ)
    apply abs_le.mp
    rw [Int.abs_eq_natAbs]
    exact_mod_cast ht.2
  · exact mk'_num_den' ℤ t

theorem finite_shifted_rationals_away (c δ : ℚ) (hδ : 0 < δ) (B : ℕ) :
    {t : ℚ | (num ℤ (t-c)).natAbs ≤ B ∧ δ ≤ |t-c|}.Finite := by
  obtain ⟨D,hD⟩ := exists_nat_gt ((B : ℚ)/δ)
  apply ((finite_bounded_rational_num_den B D).image (fun u => u+c)).subset
  intro t ht
  refine ⟨t-c, ⟨ht.1, ?_⟩, sub_add_cancel _ _⟩
  have hp : 0 < (((den ℤ (t-c) : ℤ)).natAbs : ℚ) := by exact_mod_cast rat_den_abs_pos (t-c)
  have hd := ht.2
  rw [rat_abs_num_den] at hd
  have hn : ((num ℤ (t-c)).natAbs : ℚ) ≤ B := by exact_mod_cast ht.1
  have h := (le_div_iff₀ hp).mp hd
  have h' : (((den ℤ (t-c) : ℤ)).natAbs : ℚ) ≤ (B : ℚ)/δ :=
    (le_div_iff₀ hδ).mpr (by linarith [mul_comm δ (((den ℤ (t-c) : ℤ)).natAbs : ℚ)])
  exact_mod_cast (h'.trans hD.le)

theorem finite_integral_parameters_at_two_finite_poles
    (p q r s : ℚ[X]) (b c : ℚ) (hbc : b ≠ c)
    (hp : p.eval b ≠ 0) (hq : q.eval b = 0)
    (hr : r.eval c ≠ 0) (hs : s.eval c = 0) :
    {t : ℚ | ∃ x y : ℤ, p.eval t = (x : ℚ)*q.eval t ∧
      r.eval t = (y : ℚ)*s.eval t}.Finite := by
  obtain ⟨B,hB⟩ := integral_values_finite_pole_num_bound p q b hp hq
  obtain ⟨D,hD⟩ := integral_values_finite_pole_num_bound r s c hr hs
  let δ := |b-c|/2
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hbc)) (by norm_num)
  apply ((finite_shifted_rationals_away b δ hδ B).union
    (finite_shifted_rationals_away c δ hδ D)).subset
  rintro t ⟨x,y,hx,hy⟩
  by_cases h : δ ≤ |t-b|
  · exact Or.inl ⟨hB t x hx,h⟩
  · right
    refine ⟨hD t y hy,?_⟩
    have hh := abs_sub_le b t c
    rw [abs_sub_comm b t] at hh
    dsimp [δ] at h ⊢
    linarith

theorem finite_integral_parameters_at_finite_and_infinity_poles
    (p q r s : ℚ[X]) (b : ℚ)
    (hp : p.eval b ≠ 0) (hq : q.eval b = 0)
    (hdeg : s.natDegree < r.natDegree) :
    {t : ℚ | ∃ x y : ℤ, p.eval t = (x : ℚ)*q.eval t ∧
      r.eval t = (y : ℚ)*s.eval t}.Finite := by
  obtain ⟨B,hB⟩ := integral_values_finite_pole_num_bound p q b hp hq
  obtain ⟨D,hD⟩ := integral_values_infinity_den_bound r s hdeg
  obtain ⟨N,hN⟩ := exists_nat_gt (((B : ℚ) + |b|) * D)
  apply (finite_bounded_rational_num_den N D).subset
  rintro t ⟨x,y,hx,hy⟩
  refine ⟨?_,hD t y hy⟩
  have hb : ((num ℤ (t-b)).natAbs : ℚ) ≤ B := by exact_mod_cast hB t x hx
  have hd1 : (1 : ℚ) ≤ (((den ℤ (t-b) : ℤ)).natAbs : ℚ) := by
    exact_mod_cast (rat_den_abs_pos (t-b))
  have hat : |t-b| ≤ B := by
    rw [rat_abs_num_den]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have ht : |t| ≤ (B : ℚ) + |b| := by
    have hh := abs_add_le (t-b) b
    rw [sub_add_cancel] at hh
    linarith
  rw [rat_abs_num_den] at ht
  have hdpos : 0 < (((den ℤ t : ℤ)).natAbs : ℚ) := by exact_mod_cast rat_den_abs_pos t
  have hd : (((den ℤ t : ℤ)).natAbs : ℚ) ≤ D := by exact_mod_cast hD t y hy
  have hn := (div_le_iff₀ hdpos).mp ht
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ (B : ℚ) + |b| by positivity)
  exact_mod_cast (hn.trans (hmul.trans hN.le))

@[expose] def splitRationalPoleAt (p q : ℚ[X]) : Option ℚ → Prop
  | none => q.natDegree < p.natDegree
  | some b => q.eval b = 0

theorem coprime_eval_ne_zero_of_den_root (p q : ℚ[X])
    (hc : IsCoprime p q) (b : ℚ) (hb : q.eval b = 0) :
    p.eval b ≠ 0 := by
  obtain ⟨u,v,h⟩ := hc
  intro hp
  have hv := congrArg (fun f : ℚ[X] => f.eval b) h
  simp [hp,hb] at hv

theorem finite_parameter_set_contradicts_unbounded_values
    (p q : ℚ[X]) (a : ℕ → ℚ) (x : ℕ → ℤ)
    (hv : ∀ (n : ℕ), (n : ℤ) < x n ∧ q.eval (a n) ≠ 0 ∧
      p.eval (a n) = (x n : ℚ)*q.eval (a n))
    (T : Set ℚ) (hT : T.Finite) (hm : ∀ n, a n ∈ T) : False := by
  have hf := hT.image (fun t => p.eval t / q.eval t)
  obtain ⟨B,hB⟩ := hf.bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have hx : (x n : ℚ) ≤ B := by
    apply hB
    refine ⟨a n, hm n, ?_⟩
    exact (div_eq_iff (hv n).2.1).mpr (hv n).2.2
  have hn' : (n : ℚ) < (x n : ℚ) := by exact_mod_cast (hv n).1
  linarith

theorem no_two_distinct_split_rational_poles
    (p q : Fin 2 → ℚ[X]) (a : ℕ → ℚ) (x : ℕ → Fin 2 → ℤ)
    (hc : ∀ i, IsCoprime (p i) (q i))
    (hv : ∀ (n : ℕ) i, (n : ℤ) < x n i ∧ (q i).eval (a n) ≠ 0 ∧
      (p i).eval (a n) = (x n i : ℚ)*(q i).eval (a n)) :
    {z : Option ℚ | ∃ i, splitRationalPoleAt (p i) (q i) z}.Subsingleton := by
  rintro b ⟨i,hi⟩ c ⟨j,hj⟩
  by_contra hbc
  have elim (T : Set ℚ) (hT : T.Finite) (hm : ∀ n, a n ∈ T) : False :=
    finite_parameter_set_contradicts_unbounded_values (p 0) (q 0) a (fun n => x n 0)
      (fun n => hv n 0) T hT hm
  cases b with
  | none =>
    cases c with
    | none => exact hbc rfl
    | some c =>
      exact elim _ (finite_integral_parameters_at_finite_and_infinity_poles
        (p j) (q j) (p i) (q i) c
        (coprime_eval_ne_zero_of_den_root (p j) (q j) (hc j) c hj) hj hi)
        (fun n => ⟨x n j,x n i,(hv n j).2.2,(hv n i).2.2⟩)
  | some b =>
    cases c with
    | none =>
      exact elim _ (finite_integral_parameters_at_finite_and_infinity_poles
        (p i) (q i) (p j) (q j) b
        (coprime_eval_ne_zero_of_den_root (p i) (q i) (hc i) b hi) hi hj)
        (fun n => ⟨x n i,x n j,(hv n i).2.2,(hv n j).2.2⟩)
    | some c =>
      exact elim _ (finite_integral_parameters_at_two_finite_poles
        (p i) (q i) (p j) (q j) b c (fun h => hbc (congrArg some h))
        (coprime_eval_ne_zero_of_den_root (p i) (q i) (hc i) b hi) hi
        (coprime_eval_ne_zero_of_den_root (p j) (q j) (hc j) c hj) hj)
        (fun n => ⟨x n i,x n j,(hv n i).2.2,(hv n j).2.2⟩)

open OAI.NumberTheory.Vojta.Unbounded.Four in
theorem split_rational_pole_iff_actual (f : RatFunc K) (p q : ℚ[X])
    (hp : p.map (algebraMap ℚ K) = f.num)
    (hq : q.map (algebraMap ℚ K) = f.denom)
    (z : Option ℚ) :
    splitRationalPoleAt p q z ↔ rationalPoleAt f (z.map (algebraMap ℚ K)) := by
  cases z with
  | none =>
    simp only [splitRationalPoleAt, Option.map_none, rationalPoleAt, ← hp, ← hq, natDegree_map]
  | some b =>
    simp only [splitRationalPoleAt, Option.map_some, rationalPoleAt, ← hq, eval_map_apply,
      map_eq_zero_iff _ (algebraMap ℚ K).injective]

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.simultaneous_integer_normalization
#print axioms P931.UpstreamCurve.integer_value_normalized_root
#print axioms P931.UpstreamCurve.integral_values_finite_pole_num_bound
#print axioms P931.UpstreamCurve.integral_values_infinity_den_bound

#print axioms P931.UpstreamCurve.finite_integral_parameters_at_two_finite_poles
#print axioms P931.UpstreamCurve.finite_integral_parameters_at_finite_and_infinity_poles

#print axioms P931.UpstreamCurve.no_two_distinct_split_rational_poles

#print axioms P931.UpstreamCurve.finite_bounded_rational_num_den
#print axioms P931.UpstreamCurve.finite_shifted_rationals_away
#print axioms P931.UpstreamCurve.finite_parameter_set_contradicts_unbounded_values
#print axioms P931.UpstreamCurve.split_rational_pole_iff_actual
