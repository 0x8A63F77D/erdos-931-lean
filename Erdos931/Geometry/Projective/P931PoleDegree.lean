module
public import Erdos931.Foundations.P931BoundaryGlobal

/-! Pole degree equals pole count times the actual common local order. -/
public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open scoped Polynomial
open Polynomial
local notation "Xr" => (RatFunc.X : RatFunc K)

theorem actual_pole_support_card (f : RatFunc K) :
    (poles f).support.card = {a : Option K | rationalPoleAt f a}.ncard := by
  have h := rationalPoleUnion_ncard f f
  simpa [poleUnion, Finset.union_idempotent] using h.symm

theorem actual_finite_pole_order (f : RatFunc K) (hf : Nonconstant f)
    (P : Place (RatFunc K)) (b : K) (hP : P.value Xr = some b)
    (hp : rationalPoleAt f (some b)) : P.ord f = -(f.denom.rootMultiplicity b : ℤ) := by
  have h : f.num.eval b ≠ 0 := (chart_num_or_den_nonzero f (some b)).resolve_right (not_not_intro hp)
  have hz : f.num.rootMultiplicity b = 0 := rootMultiplicity_eq_zero h
  rw [ratFunc_ord_finite P b hP f hf.ne_zero,hz,Nat.cast_zero,zero_sub]

theorem actual_poles_uniform (f : RatFunc K) (hf : Nonconstant f)
    (hshape : (∃ z : Option K, {v : Option K | rationalPoleAt f v} = {z}) ∨
      (∃ b c : K, b ≠ c ∧ {v : Option K | rationalPoleAt f v} = {some b,some c} ∧
      f.denom.rootMultiplicity b = f.denom.rootMultiplicity c)) :
    ∀ P Q : Place (RatFunc K), P.ord f < 0 → Q.ord f < 0 → P.ord f = Q.ord f := by
  intro P Q hP hQ
  have hPm := (rationalPoleAt_iff_ord_neg P f).mpr hP
  have hQm := (rationalPoleAt_iff_ord_neg Q f).mpr hQ
  rcases hshape with ⟨z,hz⟩|⟨b,c,hbc,hz,hm⟩
  · have hPz : P.value Xr = z := by
      change P.value Xr ∈ {v : Option K | rationalPoleAt f v} at hPm
      simpa [hz] using hPm
    have hQz : Q.value Xr = z := by
      change Q.value Xr ∈ {v : Option K | rationalPoleAt f v} at hQm
      simpa [hz] using hQm
    exact congrArg (fun R : Place (RatFunc K) => R.ord f)
      (ratFunc_projective_place_bijective.1 (hPz.trans hQz.symm))
  · have hPz : P.value Xr = some b ∨ P.value Xr = some c := by
      change P.value Xr ∈ {v : Option K | rationalPoleAt f v} at hPm
      simpa [hz] using hPm
    have hQz : Q.value Xr = some b ∨ Q.value Xr = some c := by
      change Q.value Xr ∈ {v : Option K | rationalPoleAt f v} at hQm
      simpa [hz] using hQm
    have hPb : P.ord f = -(f.denom.rootMultiplicity b : ℤ) := by
      rcases hPz with h|h
      · exact actual_finite_pole_order f hf P b h (h ▸ hPm)
      · rw [hm]
        exact actual_finite_pole_order f hf P c h (h ▸ hPm)
    have hQb : Q.ord f = -(f.denom.rootMultiplicity b : ℤ) := by
      rcases hQz with h|h
      · exact actual_finite_pole_order f hf Q b h (h ▸ hQm)
      · rw [hm]
        exact actual_finite_pole_order f hf Q c h (h ▸ hQm)
    exact hPb.trans hQb.symm

theorem actual_uniform_pole_degree (f : RatFunc K)
    (huni : ∀ P Q : Place (RatFunc K), P.ord f < 0 → Q.ord f < 0 → P.ord f = Q.ord f)
    (P : Place (RatFunc K)) (hP : P.ord f < 0) :
    (fdeg f : ℤ) =
      ({a : Option K | rationalPoleAt f a}.ncard : ℤ)*(-P.ord f) := by
  let : FunctionFieldTheory := functionFieldTheory
  rw [← deg_poles, deg_apply, ← actual_pole_support_card]
  have hsum : ∀ Q ∈ (poles f).support, poles f Q = -P.ord f := by
    intro Q hQ
    have hQ' : Q.ord f < 0 := by
      have hne := Finsupp.mem_support_iff.mp hQ
      exact not_le.mp (fun h => hne (poles_apply_eq_zero.mpr h))
    rw [poles_apply_of_neg hQ',huni Q P hQ' hP]
  rw [Finset.sum_congr rfl hsum]
  simp

theorem normalized_fraction_num_denom {L : Type} [Field L] (f : RatFunc L)
    (p q : L[X]) (hq : q.Monic) (hc : IsCoprime p q)
    (he : f = algebraMap L[X] (RatFunc L) p / algebraMap L[X] (RatFunc L) q) :
    f.num = p ∧ f.denom = q := by
  have h := (RatFunc.num_mul_eq_mul_denom_iff hq.ne_zero).mpr he
  have h1 : f.denom ∣ q := (RatFunc.isCoprime_num_denom f).symm.dvd_of_dvd_mul_left
    (h ▸ dvd_mul_left f.denom p)
  have h2 : q ∣ f.denom := hc.symm.dvd_of_dvd_mul_left
    (h.symm ▸ dvd_mul_left q f.num)
  have hdeg := natDegree_le_of_dvd h2 f.denom_ne_zero
  have hdeg' := natDegree_le_of_dvd h1 hq.ne_zero
  have hqeq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (RatFunc.monic_denom f) hq h1 hdeg
  rw [hqeq] at h
  exact ⟨mul_right_cancel₀ f.denom_ne_zero h,hqeq.symm⟩

theorem rational_fraction_mapped_presentation (r : RatFunc ℚ) (p q : ℚ[X]) (hq : q ≠ 0)
    (h : r = algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) :
    algebraMap K[X] (RatFunc K) (r.num.map (algebraMap ℚ K)) /
        algebraMap K[X] (RatFunc K) (r.denom.map (algebraMap ℚ K)) =
    algebraMap K[X] (RatFunc K) (p.map (algebraMap ℚ K)) /
        algebraMap K[X] (RatFunc K) (q.map (algebraMap ℚ K)) := by
  have he := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr h
  apply (div_eq_div_iff (RatFunc.algebraMap_ne_zero (Polynomial.map_ne_zero r.denom_ne_zero))
    (RatFunc.algebraMap_ne_zero (Polynomial.map_ne_zero hq))).mpr
  rw [← map_mul,← map_mul,← Polynomial.map_mul,← Polynomial.map_mul,he]

theorem actual_ratio_rational_coefficients (f : Fin 2 → RatFunc K)
    (p q : Fin 2 → ℚ[X]) (hf : ∀ i, Nonconstant (f i))
    (hp : ∀ i, (p i).map (algebraMap ℚ K) = (f i).num)
    (hq : ∀ i, (q i).map (algebraMap ℚ K) = (f i).denom) :
    ∃ r s : ℚ[X], (r.map (algebraMap ℚ K) = (f 0/f 1).num) ∧
      (s.map (algebraMap ℚ K) = (f 0/f 1).denom) ∧ IsCoprime r s ∧
      (∀ t : ℚ, ∀ x y : ℤ, (q 0).eval t ≠ 0 → (q 1).eval t ≠ 0 →
        (p 0).eval t = (x : ℚ)*(q 0).eval t →
        (p 1).eval t = (y : ℚ)*(q 1).eval t → y ≠ 0 →
        s.eval t ≠ 0 ∧ r.eval t = ((x : ℚ)/(y : ℚ))*s.eval t) := by
  let R := p 0*q 1
  let S := q 0*p 1
  have hS : S ≠ 0 := by
    apply mul_ne_zero
    · intro h
      exact (f 0).denom_ne_zero (by rw [← hq 0,h,Polynomial.map_zero])
    · intro h
      exact (RatFunc.num_ne_zero (hf 1).ne_zero) (by rw [← hp 1,h,Polynomial.map_zero])
  let g : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) R / algebraMap ℚ[X] (RatFunc ℚ) S
  have he : f 0/f 1 = algebraMap K[X] (RatFunc K) (R.map (algebraMap ℚ K)) /
      algebraMap K[X] (RatFunc K) (S.map (algebraMap ℚ K)) := by
    conv_lhs =>
      rw [← RatFunc.num_div_denom (f 0), ← RatFunc.num_div_denom (f 1)]
    dsimp [R,S]
    rw [Polynomial.map_mul,Polynomial.map_mul,hp 0,hp 1,hq 0,hq 1,map_mul,map_mul]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have h : f 0/f 1 = algebraMap K[X] (RatFunc K) (g.num.map (algebraMap ℚ K)) /
      algebraMap K[X] (RatFunc K) (g.denom.map (algebraMap ℚ K)) :=
    he.trans (rational_fraction_mapped_presentation g R S hS rfl).symm
  obtain ⟨hr,hs⟩ := normalized_fraction_num_denom _ _ _ ((RatFunc.monic_denom g).map _)
    ((RatFunc.isCoprime_num_denom g).map (Polynomial.mapRingHom (algebraMap ℚ K))) h
  refine ⟨g.num,g.denom,hr.symm,hs.symm,RatFunc.isCoprime_num_denom g,?_⟩
  intro t x y hq0 hq1 hx hy hyne
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff hS).mpr (show g =
    algebraMap ℚ[X] (RatFunc ℚ) R / algebraMap ℚ[X] (RatFunc ℚ) S from rfl)
  have hEval := congrArg (fun p : ℚ[X] => p.eval t) hcross
  simp only [R,S,eval_mul,hx,hy] at hEval
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hyne
  have hcancel : g.num.eval t * (y : ℚ) = (x : ℚ) * g.denom.eval t := by
    apply mul_right_cancel₀ (mul_ne_zero hq0 hq1)
    linear_combination hEval
  have hden : g.denom.eval t ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hcancel
    have hn := (mul_eq_zero.mp hcancel).resolve_right hy'
    exact (coprime_eval_ne_zero_of_den_root g.num g.denom (RatFunc.isCoprime_num_denom g) t hz) hn
  refine ⟨hden,?_⟩
  field_simp
  linear_combination hcancel

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.actual_pole_support_card
#print axioms P931.UpstreamCurve.actual_finite_pole_order
#print axioms P931.UpstreamCurve.actual_poles_uniform
#print axioms P931.UpstreamCurve.actual_uniform_pole_degree

#print axioms P931.UpstreamCurve.normalized_fraction_num_denom
#print axioms P931.UpstreamCurve.rational_fraction_mapped_presentation

#print axioms P931.UpstreamCurve.actual_ratio_rational_coefficients
