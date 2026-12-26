module
public import Erdos931.Geometry.Projective.P931RationalDescent
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FunProp

/-! Bind the descended rational coefficients to the actual integer values
and select a sequence with both coordinates tending to positive infinity. -/
public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open P931.UpstreamRadical
open scoped Polynomial

theorem rational_coefficients_eval (f : RatFunc K) (p q : ℚ[X])
    (hp : p.map (algebraMap ℚ K) = f.num)
    (hq : q.map (algebraMap ℚ K) = f.denom)
    (a : ℚ) (x : ℤ) (hv : rationalValueAt f (some (algebraMap ℚ K a)) (integerK x)) :
    q.eval a ≠ 0 ∧ p.eval a = (x : ℚ) * q.eval a := by
  change f.denom.eval (algebraMap ℚ K a) ≠ 0 ∧
    f.num.eval (algebraMap ℚ K a) = integerK x * f.denom.eval (algebraMap ℚ K a) at hv
  rw [← hp, ← hq, Polynomial.eval_map_apply, Polynomial.eval_map_apply] at hv
  refine ⟨?_, ?_⟩
  · intro hz
    apply hv.1
    rw [hz, map_zero]
  · apply (algebraMap ℚ K).injective
    rw [map_mul]
    exact hv.2

theorem rational_coefficients_coprime (f : RatFunc K) (p q : ℚ[X])
    (hp : p.map (algebraMap ℚ K) = f.num)
    (hq : q.map (algebraMap ℚ K) = f.denom) :
    IsCoprime p q ∧ q.Monic := by
  constructor
  · apply (Polynomial.isCoprime_map (algebraMap ℚ K)).mp
    rw [hp,hq]
    exact RatFunc.isCoprime_num_denom f
  · apply (Polynomial.monic_map_iff (f := algebraMap ℚ K)).mp
    rw [hq]
    exact RatFunc.monic_denom f

theorem finite_small_coordinate (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (T : Set (Fin 2 → ℤ))
    (hgood : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x)
    (i : Fin 2) (N : ℤ) : {x ∈ T | x i ≤ N}.Finite := by
  classical
  let B := Finset.Icc (1 : ℤ) N
  have hj : i ≠ i+1 := by fin_cases i <;> decide
  have hfin (a : ℤ) := finite_fixed_coordinate k
    (fun j => (by decide : 2 ≤ 3).trans (hk j)) i (i+1) hj a
  have hB : (⋃ a ∈ (B : Set ℤ), {x : Fin 2 → ℤ | (∀ j, 1 ≤ x j) ∧
      SharedBlockSupport k x ∧ x i = a}).Finite := B.finite_toSet.biUnion fun a _ => hfin a
  apply hB.subset
  rintro x ⟨hx, hxN⟩
  refine Set.mem_iUnion.mpr ⟨x i, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_Icc.mpr ⟨(hgood x hx).1 i, hxN⟩
  · exact ⟨(hgood x hx).1,(hgood x hx).2,rfl⟩

theorem exists_both_coordinates_large (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (T : Set (Fin 2 → ℤ)) (hT : T.Infinite)
    (hgood : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x)
    (N : ℤ) : ∃ x ∈ T, ∀ i, N < x i := by
  let B := {x ∈ T | x 0 ≤ N} ∪ {x ∈ T | x 1 ≤ N}
  have hb : B.Finite :=
    (finite_small_coordinate k hk T hgood 0 N).union (finite_small_coordinate k hk T hgood 1 N)
  obtain ⟨x, hx, hB⟩ := (hT.sdiff hb).nonempty
  refine ⟨x,hx,?_⟩
  intro i
  by_contra! hi
  apply hB
  fin_cases i
  · exact Or.inl ⟨hx,hi⟩
  · exact Or.inr ⟨hx,hi⟩

theorem infinite_shared_block_rational_eval_sequence
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x) :
    ∃ f : Fin 2 → RatFunc K, ∃ p q : Fin 2 → ℚ[X],
      ∃ a : ℕ → ℚ, ∃ x : ℕ → Fin 2 → ℤ,
      (∀ i, Nonconstant (f i)) ∧
      IntermediateField.adjoin K (Set.range f) = ⊤ ∧
      {a : Option K | rationalPoleAt (f 0) a ∨ rationalPoleAt (f 1) a}.ncard ≤ 2 ∧
      (∀ i, (p i).map (algebraMap ℚ K) = (f i).num ∧
        (q i).map (algebraMap ℚ K) = (f i).denom ∧ IsCoprime (p i) (q i) ∧ (q i).Monic) ∧
      (∀ n, x n ∈ S) ∧
      ∀ (n : ℕ) (i : Fin 2), (n : ℤ) < x n i ∧ (q i).eval (a n) ≠ 0 ∧
        (p i).eval (a n) = (x n i : ℚ) * (q i).eval (a n) := by
  classical
  obtain ⟨f,T,param,hTS,hT,_,hn,hgen,hpoles,hcoeff,hval⟩ :=
    infinite_shared_block_rational_parameter_over_Q k hk S hS hgood
  choose p q hp hq using hcoeff
  have hlarge (n : ℕ) : ∃ x : T, ∀ i, (n : ℤ) < x.val i := by
    obtain ⟨x,hx,h⟩ := exists_both_coordinates_large k hk T hT
      (fun x hx => hgood x (hTS hx)) n
    exact ⟨⟨x,hx⟩,h⟩
  choose X hX using hlarge
  refine ⟨f,p,q,fun n => param (X n),fun n => (X n).val,hn,hgen,hpoles,?_,
    fun n => hTS (X n).property,?_⟩
  · intro i
    exact ⟨hp i,hq i,rational_coefficients_coprime (f i) (p i) (q i) (hp i) (hq i)⟩
  · intro n i
    refine ⟨hX n i,?_⟩
    exact rational_coefficients_eval (f i) (p i) (q i) (hp i) (hq i) _ _ (hval (X n) i)

open Filter Topology in
noncomputable def homogeneousEval (p : ℝ[X]) (d : ℕ) (z : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range (d+1), p.coeff i * z.1^i * z.2^(d-i)

theorem homogeneousEval_scaled (p : ℝ[X]) (d : ℕ) (hd : p.natDegree ≤ d)
    (t u : ℝ) :
    homogeneousEval p d (t*u,u) = p.eval t * u^d := by
  rw [homogeneousEval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hd), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc
    p.coeff i * (t*u)^i * u^(d-i) = p.coeff i * t^i * (u^i * u^(d-i)) := by
      rw [mul_pow]; ring
    _ = p.coeff i * t^i * u^d := by rw [← pow_add, Nat.add_sub_of_le hid]

theorem homogeneousEval_at_infty (p : ℝ[X]) (d : ℕ) (v : ℝ) :
    homogeneousEval p d (v,0) = p.coeff d * v^d := by
  classical
  unfold homogeneousEval
  rw [Finset.sum_eq_single d]
  · simp
  · intro i hi hne
    have hz : d-i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow hz]
  · simp

theorem homogeneousEval_continuous (p : ℝ[X]) (d : ℕ) :
    Continuous (homogeneousEval p d) := by
  unfold homogeneousEval
  fun_prop

noncomputable def compactParameter (t : ℝ) : ℝ × ℝ :=
  (t / (1+|t|), (1+|t|)⁻¹)

theorem compactParameter_second_pos (t : ℝ) : 0 < (compactParameter t).2 := by
  unfold compactParameter
  positivity

theorem compactParameter_norm (t : ℝ) : |(compactParameter t).1| + (compactParameter t).2 = 1 := by
  have hp : 0 < 1+|t| := by positivity
  change |t / (1+|t|)| + (1+|t|)⁻¹ = 1
  rw [abs_div, abs_of_pos hp]
  field_simp
  ring

theorem compactParameter_scaled (t : ℝ) :
    compactParameter t = (t * (compactParameter t).2,(compactParameter t).2) := by
  simp [compactParameter, div_eq_mul_inv]

open Filter Topology in
theorem homogeneous_denominator_limit_zero (p q : ℝ[X]) (d : ℕ)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (t x : ℕ → ℝ) (hvalue : ∀ n, p.eval (t n) = x n * q.eval (t n))
    (hne : ∀ n, q.eval (t n) ≠ 0) (hlarge : Tendsto x atTop atTop)
    (z : ℝ × ℝ) (hz : Tendsto (fun n => compactParameter (t n)) atTop (𝓝 z)) :
    homogeneousEval q d z = 0 := by
  have hpLim := (homogeneousEval_continuous p d).continuousAt.tendsto.comp hz
  have hqLim := (homogeneousEval_continuous q d).continuousAt.tendsto.comp hz
  by_contra hqz
  have hratio := hpLim.div hqLim hqz
  have heq (n : ℕ) :
      homogeneousEval p d (compactParameter (t n)) /
        homogeneousEval q d (compactParameter (t n)) = x n := by
    rw [compactParameter_scaled (t n)]
    rw [homogeneousEval_scaled p d hp, homogeneousEval_scaled q d hq, hvalue n]
    have hu : (compactParameter (t n)).2 ≠ 0 := (compactParameter_second_pos _).ne'
    exact (div_eq_iff (mul_ne_zero (hne n) (pow_ne_zero _ hu))).2 (by ring)
  have hxlim : Tendsto x atTop
      (𝓝 (homogeneousEval p d z / homogeneousEval q d z)) := by
    apply hratio.congr'
    exact Eventually.of_forall heq
  exact not_tendsto_atTop_of_tendsto_nhds hxlim hlarge

open Filter Topology in
theorem two_rational_functions_common_real_pole (p q : Fin 2 → ℝ[X])
    (a : ℕ → ℝ) (x : ℕ → Fin 2 → ℝ)
    (hvalue : ∀ n i, (p i).eval (a n) = x n i * (q i).eval (a n))
    (hne : ∀ n i, (q i).eval (a n) ≠ 0)
    (hlarge : ∀ i, Tendsto (fun n => x n i) atTop atTop) :
    (∃ b : ℝ, ∀ i, (q i).eval b = 0) ∨
      (∀ i, (q i).natDegree < (p i).natDegree) := by
  let z := fun n => compactParameter (a n)
  let B := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hB : IsCompact B := (isCompact_Icc).prod isCompact_Icc
  have hm (n : ℕ) : z n ∈ B := by
    have h := compactParameter_norm (a n)
    have hp := compactParameter_second_pos (a n)
    have hb := abs_nonneg (compactParameter (a n)).1
    have h1 : |(z n).1| ≤ 1 := by dsimp [z]; linarith
    have h2 : (z n).2 ≤ 1 := by dsimp [z]; linarith
    exact ⟨abs_le.mp h1, hp.le, h2⟩
  obtain ⟨b, hb, φ, hφ, hlim⟩ := hB.tendsto_subseq hm
  have hnorm : |b.1| + b.2 = 1 := by
    have hv : Tendsto (fun n => |(z (φ n)).1| + (z (φ n)).2) atTop (𝓝 (|b.1| + b.2)) := by
      exact (continuous_fst.continuousAt.tendsto.comp hlim).abs.add (continuous_snd.continuousAt.tendsto.comp hlim)
    have hc : Tendsto (fun n => |(z (φ n)).1| + (z (φ n)).2) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => (compactParameter_norm (a (φ n))).symm)
    exact tendsto_nhds_unique hv hc
  let d := fun i : Fin 2 => max (p i).natDegree (q i).natDegree
  have hzq (i : Fin 2) : homogeneousEval (q i) (d i) b = 0 :=
    homogeneous_denominator_limit_zero (p i) (q i) (d i) (le_max_left _ _) (le_max_right _ _)
      (a ∘ φ) (fun n => x (φ n) i)
      (fun n => hvalue (φ n) i) (fun n => hne (φ n) i)
      ((hlarge i).comp hφ.tendsto_atTop) b hlim
  by_cases hu : b.2 = 0
  · right
    intro i
    have hb1 : b.1 ≠ 0 := by intro h; rw [h, abs_zero, hu, add_zero] at hnorm; norm_num at hnorm
    have he : b = (b.1, 0) := Prod.ext rfl hu
    have h := hzq i
    rw [he, homogeneousEval_at_infty] at h
    have hc := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hb1)
    by_contra! hn
    have hd : d i = (q i).natDegree := max_eq_right hn
    rw [hd, Polynomial.coeff_natDegree] at hc
    exact (Polynomial.leadingCoeff_ne_zero.mpr (fun heq => hne 0 i (by simp [heq]))) hc
  · left
    refine ⟨b.1/b.2, ?_⟩
    intro i
    have he : b = ((b.1/b.2)*b.2, b.2) := Prod.ext (by field_simp) rfl
    have h := hzq i
    rw [he, homogeneousEval_scaled (q i) (d i) (le_max_right _ _)] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hu)

open Filter Topology in
theorem infinite_shared_block_common_real_pole
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x) :
    ∃ f : Fin 2 → RatFunc K, ∃ p q : Fin 2 → ℚ[X], ∃ a : ℕ → ℚ,
      ∃ x : ℕ → Fin 2 → ℤ,
      (∀ i, Nonconstant (f i)) ∧
      IntermediateField.adjoin K (Set.range f) = ⊤ ∧
      {a : Option K | rationalPoleAt (f 0) a ∨ rationalPoleAt (f 1) a}.ncard ≤ 2 ∧
      (∀ i, (p i).map (algebraMap ℚ K) = (f i).num ∧
        (q i).map (algebraMap ℚ K) = (f i).denom ∧ IsCoprime (p i) (q i) ∧ (q i).Monic) ∧
      (∀ n, x n ∈ S) ∧
      (∀ (n : ℕ) (i : Fin 2), (n : ℤ) < x n i ∧ (q i).eval (a n) ≠ 0 ∧
        (p i).eval (a n) = (x n i : ℚ) * (q i).eval (a n)) ∧
      ((∃ b : ℝ, ∀ i, ((q i).map (algebraMap ℚ ℝ)).eval b = 0) ∨
        (∀ i, (q i).natDegree < (p i).natDegree)) := by
  obtain ⟨f,p,q,a,x,hn,hgen,hpol,hcoeff,hx,hval⟩ :=
    infinite_shared_block_rational_eval_sequence k hk S hS hgood
  refine ⟨f,p,q,a,x,hn,hgen,hpol,hcoeff,hx,hval,?_⟩
  let pR := fun i : Fin 2 => (p i).map (algebraMap ℚ ℝ)
  let qR := fun i : Fin 2 => (q i).map (algebraMap ℚ ℝ)
  let aR := fun n : ℕ => algebraMap ℚ ℝ (a n)
  let xR := fun (n : ℕ) (i : Fin 2) => (x n i : ℝ)
  have huv (n : ℕ) (i : Fin 2) : (pR i).eval (aR n) = xR n i * (qR i).eval (aR n) := by
    simp only [pR,qR,aR,xR,Polynomial.eval_map_apply]
    rw [(hval n i).2.2, map_mul]
    simp
  have hne (n : ℕ) (i : Fin 2) : (qR i).eval (aR n) ≠ 0 := by
    simp only [qR,aR, Polynomial.eval_map_apply, map_ne_zero_iff _ (algebraMap ℚ ℝ).injective]
    exact (hval n i).2.1
  have hlarge (i : Fin 2) : Tendsto (fun n => xR n i) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    dsimp [xR]
    exact_mod_cast (hval n i).1.le
  rcases two_rational_functions_common_real_pole pR qR aR xR huv hne hlarge with h|h
  · exact Or.inl h
  · right
    intro i
    simpa [pR,qR] using h i

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.rational_coefficients_eval
#print axioms P931.UpstreamCurve.rational_coefficients_coprime
#print axioms P931.UpstreamCurve.finite_small_coordinate
#print axioms P931.UpstreamCurve.exists_both_coordinates_large
#print axioms P931.UpstreamCurve.infinite_shared_block_rational_eval_sequence
#print axioms P931.UpstreamCurve.homogeneousEval_scaled
#print axioms P931.UpstreamCurve.homogeneousEval_at_infty
#print axioms P931.UpstreamCurve.homogeneous_denominator_limit_zero
#print axioms P931.UpstreamCurve.two_rational_functions_common_real_pole
#print axioms P931.UpstreamCurve.infinite_shared_block_common_real_pole
