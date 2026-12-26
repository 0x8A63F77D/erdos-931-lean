module
public import Erdos931.Arithmetic.P931FiniteUnitEquation
import Mathlib.Algebra.Polynomial.Reverse

/-! Local nonarchimedean estimates needed to verify the actual deleted
boundary, including the reciprocal chart at infinity. -/
public section
noncomputable section
namespace P931.UpstreamCurve
open NumberField Polynomial
open OAI.NumberTheory.Transcendence.Arith
open scoped Polynomial

variable {L : Type} [Field L] [NumberField L]

theorem finite_place_int_unit_iff (v : FinPlace L) (x : ℤ) :
    v.abv (x : L) = 1 ↔ ¬ (v.resPrime.val : ℤ) ∣ x := by
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_intCast, v.intCast_mem]
    using v.abv_eq_one_iff (x : 𝓞 L)

theorem finite_place_int_le_one (v : FinPlace L) (x : ℤ) :
    v.abv (x : L) ≤ 1 := by
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_intCast]
    using v.abv_le_one (x : 𝓞 L)

theorem finite_place_sub_le_max (v : FinPlace L) (x y : L) :
    v.abv (x-y) ≤ max (v.abv x) (v.abv y) := by
  simpa only [sub_eq_add_neg, v.abv.map_neg] using v.isNonarchimedean x (-y)

theorem finite_place_sub_eq_max_of_ne (v : FinPlace L) (x y : L)
    (h : v.abv x ≠ v.abv y) :
    v.abv (x-y) = max (v.abv x) (v.abv y) := by
  rw [sub_eq_add_neg, v.isNonarchimedean.add_eq_max_of_ne v.abv.map_neg
    (by simpa only [v.abv.map_neg] using h), v.abv.map_neg]

theorem finite_place_eval_le_one (v : FinPlace L) (p : L[X]) (t : L)
    (hc : ∀ i, v.abv (p.coeff i) ≤ 1) (ht : v.abv t ≤ 1) :
    v.abv (p.eval t) ≤ 1 := by
  rw [eval_eq_sum_range]
  obtain ⟨i,hi,hle⟩ := v.isNonarchimedean.finset_image_add
    (fun i => p.coeff i * t^i) (Finset.range (p.natDegree+1))
    (fun x => by simp [v.abv.nonneg])
  exact hle.trans (by rw [map_mul,map_pow]; exact (mul_le_of_le_one_right (v.abv.nonneg _) (pow_le_one₀ (v.abv.nonneg _) ht)).trans (hc i))

theorem finite_place_pow_sub_lt_one (v : FinPlace L) (t b : L)
    (ht : v.abv t ≤ 1) (hb : v.abv b ≤ 1) (h : v.abv (t-b) < 1) (n : ℕ) :
    v.abv (t^n-b^n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : t^(n+1)-b^(n+1) = (t-b)*t^n + b*(t^n-b^n) := by ring
    rw [he]
    apply (v.isNonarchimedean _ _).trans_lt
    apply max_lt
    · rw [map_mul,map_pow]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) (pow_le_one₀ (v.abv.nonneg _) ht)).trans_lt h
    · rw [map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) hb).trans_lt ih

theorem finite_place_eval_sub_lt_one (v : FinPlace L) (p : L[X]) (t b : L)
    (hc : ∀ i, v.abv (p.coeff i) ≤ 1)
    (ht : v.abv t ≤ 1) (hb : v.abv b ≤ 1) (h : v.abv (t-b) < 1) :
    v.abv (p.eval t-p.eval b) < 1 := by
  rw [eval_eq_sum_range,eval_eq_sum_range,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  obtain ⟨i,hi,hle⟩ := v.isNonarchimedean.finset_image_add
    (fun i => p.coeff i * (t^i-b^i)) (Finset.range (p.natDegree+1))
    (fun x => by simp [v.abv.nonneg])
  apply hle.trans_lt
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.abv.nonneg _) (hc i)).trans_lt
    (finite_place_pow_sub_lt_one v t b ht hb h i)

theorem finite_place_preserve_unit (v : FinPlace L) (x y : L)
    (h : v.abv (x-y) < 1) (hy : v.abv y = 1) : v.abv x = 1 := by
  have he : x = (x-y)+y := by ring
  conv_lhs => rw [he]
  rw [v.isNonarchimedean.add_eq_max_of_ne v.abv.map_neg (by rw [hy]; exact h.ne),
    hy,max_eq_right h.le]

theorem finite_place_finite_mark_chart (v : FinPlace L) (t b : L)
    (hb : v.abv b ≤ 1)
    (h : v.abv (t-b) < max 1 (v.abv t)) :
    v.abv t ≤ 1 ∧ v.abv (t-b) < 1 := by
  by_cases ht : v.abv t ≤ 1
  · exact ⟨ht,by simpa only [max_eq_left ht] using h⟩
  · have H := finite_place_sub_eq_max_of_ne v t b (by linarith)
    rw [H,max_eq_left (by linarith),max_eq_right (by linarith)] at h
    exact (lt_irrefl _ h).elim

omit [NumberField L] in
theorem finite_place_reflect_eval (p : L[X]) (d : ℕ) (hd : p.natDegree ≤ d)
    (t : L) (ht : t ≠ 0) :
    (p.reflect d).eval t⁻¹ * t^d = p.eval t := by
  let _ := invertibleOfNonzero ht
  simpa only [eval₂_id, invOf_eq_inv] using eval₂_reflect_mul_pow (RingHom.id L) t d p hd

omit [NumberField L] in
theorem finite_place_reflect_const (p : L[X]) (d : ℕ) :
    (p.reflect d).eval 0 = p.coeff d := by
  rw [← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero]

theorem finite_place_reflect_coeff_le_one (v : FinPlace L) (p : L[X]) (d : ℕ)
    (h : ∀ i, v.abv (p.coeff i) ≤ 1) :
    ∀ i, v.abv ((p.reflect d).coeff i) ≤ 1 := by
  intro i
  rw [coeff_reflect]
  exact h _

open P931.UpstreamRadical in
theorem finite_place_no_exclusive_integer_factor (v : FinPlace L)
    (k : Fin 2 → ℕ) (x : Fin 2 → ℤ) (hs : SharedBlockSupport k x)
    (i j : Fin 2) (a : ℕ) (ha : a < k i)
    (hi : v.abv ((x i + (a : ℤ) : ℤ) : L) < 1)
    (hj : ∀ b < k j, v.abv ((x j + (b : ℤ) : ℤ) : L) = 1) : False := by
  let r := v.resPrime.val
  have hdiv : (r : ℤ) ∣ x i + (a : ℤ) := by
    by_contra hn
    exact hi.ne ((finite_place_int_unit_iff v _).mpr hn)
  have hdiv' : (r : ℤ) ∣ consecutiveBlock (k i) (x i) := by
    rw [consecutiveBlock_eq]
    exact hdiv.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr ha))
  have hother := (hs i j r v.resPrime.property).mp hdiv'
  have hunit : v.abv ((consecutiveBlock (k j) (x j) : ℤ) : L) = 1 := by
    rw [consecutiveBlock_eq,Int.cast_prod,map_prod]
    exact Finset.prod_eq_one (fun b hb => hj b (Finset.mem_range.mp hb))
  exact ((finite_place_int_unit_iff v _).mp hunit) hother

theorem finite_place_eval_linear_label_le (v : FinPlace L) (p q : L[X]) (a : ℕ)
    (hp : ∀ i, v.abv (p.coeff i) ≤ 1)
    (hq : ∀ i, v.abv (q.coeff i) ≤ 1) :
    ∀ i, v.abv ((p + C (a : L)*q).coeff i) ≤ 1 := by
  intro i
  rw [coeff_add,coeff_C_mul]
  apply (v.isNonarchimedean _ _).trans
  apply max_le (hp i)
  rw [map_mul]
  have hnat : v.abv (a : L) ≤ 1 := by
    exact_mod_cast finite_place_int_le_one v (a : ℤ)
  exact (mul_le_of_le_one_left (v.abv.nonneg _) hnat).trans (hq i)

theorem finite_place_bad_pole_contradiction (v : FinPlace L) (p q : L[X]) (t b : L)
    (ht : v.abv t ≤ 1) (hb : v.abv b ≤ 1) (hclose : v.abv (t-b) < 1)
    (hp : ∀ i, v.abv (p.coeff i) ≤ 1) (hq : ∀ i, v.abv (q.coeff i) ≤ 1)
    (hpole : q.eval b = 0) (hnum : v.abv (p.eval b) = 1)
    (x : ℤ) (hvalue : p.eval t = (x : L)*q.eval t) : False := by
  have hqu := finite_place_eval_sub_lt_one v q t b hq ht hb hclose
  rw [hpole,sub_zero] at hqu
  have hpu := finite_place_preserve_unit v (p.eval t) (p.eval b)
    (finite_place_eval_sub_lt_one v p t b hp ht hb hclose) hnum
  rw [hvalue,map_mul] at hpu
  have h := (mul_le_of_le_one_left (v.abv.nonneg _) (finite_place_int_le_one v x)).trans_lt hqu
  linarith

open P931.UpstreamRadical in
theorem finite_place_bad_exclusive_mark_contradiction (v : FinPlace L)
    (p q : Fin 2 → L[X]) (k : Fin 2 → ℕ) (x : Fin 2 → ℤ) (hs : SharedBlockSupport k x)
    (t b : L) (ht : v.abv t ≤ 1) (hb : v.abv b ≤ 1) (hclose : v.abv (t-b) < 1)
    (hp : ∀ i n, v.abv ((p i).coeff n) ≤ 1) (hq : ∀ i n, v.abv ((q i).coeff n) ≤ 1)
    (hvalue : ∀ i, (p i).eval t = (x i : L)*(q i).eval t)
    (i j : Fin 2) (a : ℕ) (ha : a < k i)
    (hmark : (p i + C (a : L)*q i).eval b = 0)
    (hden : ∀ l, v.abv ((q l).eval b) = 1)
    (hother : ∀ c < k j, v.abv ((p j + C (c : L)*q j).eval b) = 1) : False := by
  have hd (l : Fin 2) : v.abv ((q l).eval t) = 1 :=
    finite_place_preserve_unit v _ _
      (finite_place_eval_sub_lt_one v (q l) t b (hq l) ht hb hclose) (hden l)
  have hlabel (l : Fin 2) (c : ℕ) :
      v.abv ((p l+C (c : L)*q l).eval t) = v.abv ((x l+(c : ℤ) : ℤ) : L) := by
    rw [eval_add,eval_mul,eval_C,hvalue,← add_mul,map_mul,hd,mul_one,Int.cast_add,Int.cast_natCast]
  have hi := finite_place_eval_sub_lt_one v (p i + C (a : L)*q i) t b
    (finite_place_eval_linear_label_le v (p i) (q i) a (hp i) (hq i)) ht hb hclose
  rw [hmark,sub_zero,hlabel] at hi
  apply finite_place_no_exclusive_integer_factor v k x hs i j a ha hi
  intro c hc
  rw [← hlabel]
  exact finite_place_preserve_unit v _ _
    (finite_place_eval_sub_lt_one v (p j + C (c : L)*q j) t b
      (finite_place_eval_linear_label_le v (p j) (q j) c (hp j) (hq j)) ht hb hclose)
    (hother c hc)

omit [NumberField L] in
@[expose] def boundaryChart (p : L[X]) (d : ℕ) (z : Option L) : L[X] :=
  match z with
  | some _ => p
  | none => p.reflect d

omit [NumberField L] in
@[expose] def boundaryCenter (z : Option L) : L := z.getD 0

omit [NumberField L] in
@[expose] def boundaryBad (p q : Fin 2 → L[X]) (k : Fin 2 → ℕ) (z : Option L) : Prop :=
  let d := fun i => max (p i).natDegree (q i).natDegree
  let P := fun i => boundaryChart (p i) (d i) z
  let Q := fun i => boundaryChart (q i) (d i) z
  let b := boundaryCenter z
  (∃ i, (Q i).eval b = 0 ∧ (P i).eval b ≠ 0) ∨
  (∃ i j : Fin 2, ∃ a : ℕ, a < k i ∧
    (P i + C (a : L)*Q i).eval b = 0 ∧
    (∀ l, (Q l).eval b ≠ 0) ∧
    (∀ c < k j, (P j + C (c : L)*Q j).eval b ≠ 0))

theorem finite_place_boundary_bracket_le (v : FinPlace L) (t : L) (z : Option L)
    (hb : v.abv (boundaryCenter z) ≤ 1) :
    v.abv (projectiveBracket L (t,1) (projectiveRep L z)) ≤ max 1 (v.abv t) := by
  cases z with
  | none => simp [projectiveBracket,projectiveRep]
  | some b =>
    change v.abv (t*1-1*b) ≤ _
    rw [mul_one,one_mul]
    exact (finite_place_sub_le_max v t b).trans (max_le (le_max_right _ _) (hb.trans (le_max_left _ _)))

open P931.UpstreamRadical in
theorem finite_place_boundary_avoids (v : FinPlace L) (p q : Fin 2 → L[X])
    (k : Fin 2 → ℕ) (z : Option L) (hz : boundaryBad p q k z)
    (t : L) (x : Fin 2 → ℤ) (hs : SharedBlockSupport k x)
    (hvalue : ∀ i, (p i).eval t = (x i : L)*(q i).eval t)
    (hcenter : v.abv (boundaryCenter z) ≤ 1)
    (hp : ∀ i n, v.abv ((p i).coeff n) ≤ 1)
    (hq : ∀ i n, v.abv ((q i).coeff n) ≤ 1)
    (hP : ∀ i, let P := boundaryChart (p i) (max (p i).natDegree (q i).natDegree) z
      P.eval (boundaryCenter z) ≠ 0 → v.abv (P.eval (boundaryCenter z)) = 1)
    (hQ : ∀ i, let Q := boundaryChart (q i) (max (p i).natDegree (q i).natDegree) z
      Q.eval (boundaryCenter z) ≠ 0 → v.abv (Q.eval (boundaryCenter z)) = 1)
    (hLabels : ∀ i c, c < k i →
      let d := max (p i).natDegree (q i).natDegree
      let T := boundaryChart (p i) d z + C (c : L)*boundaryChart (q i) d z
      T.eval (boundaryCenter z) ≠ 0 → v.abv (T.eval (boundaryCenter z)) = 1) :
    v.abv (projectiveBracket L (t,1) (projectiveRep L z)) = max 1 (v.abv t) := by
  apply le_antisymm (finite_place_boundary_bracket_le v t z hcenter)
  by_contra! hclose
  let b := boundaryCenter z
  let d := fun i => max (p i).natDegree (q i).natDegree
  let P := fun i => boundaryChart (p i) (d i) z
  let Q := fun i => boundaryChart (q i) (d i) z
  obtain ⟨u,hu,hclose',hvalue'⟩ : ∃ u : L, v.abv u ≤ 1 ∧ v.abv (u-b) < 1 ∧
      (∀ i, (P i).eval u = (x i : L)*(Q i).eval u) := by
    cases z with
    | some r =>
      have hc : v.abv (t-r) < max 1 (v.abv t) := by
        simpa [projectiveBracket,projectiveRep] using hclose
      obtain ⟨ht,hr⟩ := finite_place_finite_mark_chart v t r hcenter hc
      exact ⟨t,ht,hr,hvalue⟩
    | none =>
      have ht : 1 < v.abv t := by simpa [projectiveBracket,projectiveRep] using hclose
      have ht0 : t ≠ 0 := by intro h; rw [h,map_zero] at ht; norm_num at ht
      have hsmall : v.abv t⁻¹ < 1 := by rw [map_inv₀,inv_lt_one₀]; all_goals linarith
      refine ⟨t⁻¹,hsmall.le,by simpa [b,boundaryCenter] using hsmall,?_⟩
      intro i
      have hpi := finite_place_reflect_eval (p i) (d i) (le_max_left _ _) t ht0
      have hqi := finite_place_reflect_eval (q i) (d i) (le_max_right _ _) t ht0
      change ((p i).reflect (d i)).eval t⁻¹ = (x i : L)*((q i).reflect (d i)).eval t⁻¹
      apply mul_right_cancel₀ (pow_ne_zero (d i) ht0)
      rw [hpi,mul_assoc,hqi]
      exact hvalue i
  have hPc (i : Fin 2) : ∀ n, v.abv ((P i).coeff n) ≤ 1 := by
    cases z
    · exact finite_place_reflect_coeff_le_one v (p i) (d i) (hp i)
    · exact hp i
  have hQc (i : Fin 2) : ∀ n, v.abv ((Q i).coeff n) ≤ 1 := by
    cases z
    · exact finite_place_reflect_coeff_le_one v (q i) (d i) (hq i)
    · exact hq i
  rcases hz with ⟨i,hi,hn⟩ | ⟨i,j,a,ha,hm,hd,ho⟩
  · exact finite_place_bad_pole_contradiction v (P i) (Q i) u b hu hcenter hclose'
      (hPc i) (hQc i) hi (hP i hn) (x i) (hvalue' i)
  · exact finite_place_bad_exclusive_mark_contradiction v P Q k x hs u b hu hcenter hclose'
      hPc hQc hvalue' i j a ha hm (fun l => hQ l (hd l)) (fun c hc => hLabels j c hc (ho c hc))

open Filter in
theorem eventually_polynomial_coeff_le_one (p : L[X]) :
    ∀ᶠ v : Place L in cofinite, ∀ n, v.abv (p.coeff n) ≤ 1 := by
  have h : ∀ᶠ v : Place L in cofinite, ∀ n ∈ p.support, v.abv (p.coeff n) ≤ 1 :=
    (eventually_all_finset p.support).mpr (fun n _ => Place.eventually_le_one (p.coeff n))
  filter_upwards [h] with v hv n
  by_cases hn : n ∈ p.support
  · exact hv n hn
  · simp [notMem_support_iff.mp hn]

open Filter in
theorem eventually_unit_if_nonzero (y : L) :
    ∀ᶠ v : Place L in cofinite, y ≠ 0 → v.abv y = 1 := by
  by_cases h : y = 0
  · simp [h]
  · exact (Place.eventually_one h).mono (fun _ hv _ => hv)

open P931.UpstreamRadical Filter in
theorem boundary_avoids_outside_finite_set (p q : Fin 2 → L[X])
    (k : Fin 2 → ℕ) (z : Option L) (hz : boundaryBad p q k z) :
    ∃ S : Finset (Place L), ∀ v : FinPlace L, Place.fin v ∉ S →
      ∀ (t : L) (x : Fin 2 → ℤ), SharedBlockSupport k x →
      (∀ i, (p i).eval t = (x i : L)*(q i).eval t) →
      v.abv (projectiveBracket L (t,1) (projectiveRep L z)) = max 1 (v.abv t) := by
  classical
  let d := fun i => max (p i).natDegree (q i).natDegree
  let P := fun i => boundaryChart (p i) (d i) z
  let Q := fun i => boundaryChart (q i) (d i) z
  let b := boundaryCenter z
  have hc := Place.eventually_le_one b
  have hp : ∀ᶠ v : Place L in cofinite, ∀ i n, v.abv ((p i).coeff n) ≤ 1 :=
    eventually_all.mpr (fun i => eventually_polynomial_coeff_le_one (p i))
  have hq : ∀ᶠ v : Place L in cofinite, ∀ i n, v.abv ((q i).coeff n) ≤ 1 :=
    eventually_all.mpr (fun i => eventually_polynomial_coeff_le_one (q i))
  have hP : ∀ᶠ v : Place L in cofinite, ∀ i,
      (P i).eval b ≠ 0 → v.abv ((P i).eval b) = 1 :=
    eventually_all.mpr (fun i => eventually_unit_if_nonzero ((P i).eval b))
  have hQ : ∀ᶠ v : Place L in cofinite, ∀ i,
      (Q i).eval b ≠ 0 → v.abv ((Q i).eval b) = 1 :=
    eventually_all.mpr (fun i => eventually_unit_if_nonzero ((Q i).eval b))
  have hL : ∀ᶠ v : Place L in cofinite, ∀ i c, c < k i →
      (P i+C (c : L)*Q i).eval b ≠ 0 → v.abv ((P i+C (c : L)*Q i).eval b) = 1 := by
    apply eventually_all.mpr
    intro i
    have H := (eventually_all_finset (Finset.range (k i))).mpr
      (fun c _ => eventually_unit_if_nonzero ((P i+C (c : L)*Q i).eval b))
    exact H.mono (fun _ hv c hc => hv c (Finset.mem_range.mpr hc))
  let good := fun v : Place L => v.abv b ≤ 1 ∧
    (∀ i n, v.abv ((p i).coeff n) ≤ 1) ∧ (∀ i n, v.abv ((q i).coeff n) ≤ 1) ∧
    (∀ i, (P i).eval b ≠ 0 → v.abv ((P i).eval b) = 1) ∧
    (∀ i, (Q i).eval b ≠ 0 → v.abv ((Q i).eval b) = 1) ∧
    (∀ i c, c < k i → (P i+C (c : L)*Q i).eval b ≠ 0 →
      v.abv ((P i+C (c : L)*Q i).eval b) = 1)
  have hg : ∀ᶠ v : Place L in cofinite, good v := by
    filter_upwards [hc,hp,hq,hP,hQ,hL] with v hv hpp hqq hPP hQQ hLL
    exact ⟨hv,hpp,hqq,hPP,hQQ,hLL⟩
  have hfinite : {v : Place L | ¬ good v}.Finite := eventually_cofinite.mp hg
  refine ⟨hfinite.toFinset,fun v hv t x hs hvaluealue => ?_⟩
  have hv' : good (Place.fin v) := by
    by_contra hn
    exact hv (hfinite.mem_toFinset.mpr hn)
  exact finite_place_boundary_avoids v p q k z hz t x hs hvaluealue
    hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2.1 hv'.2.2.2.2.1 hv'.2.2.2.2.2

theorem integral_positive_parameter_not_boundary (p q : Fin 2 → L[X])
    (k : Fin 2 → ℕ) (z : Option L) (hz : boundaryBad p q k z)
    (t : L) (x : Fin 2 → ℤ) (hpositive : ∀ i, 1 ≤ x i)
    (hvalue : ∀ i, (p i).eval t = (x i : L)*(q i).eval t)
    (hne : ∀ i, (q i).eval t ≠ 0) :
    some t ≠ z := by
  rintro rfl
  rcases hz with ⟨i,hi,_⟩ | ⟨i,j,a,ha,hm,hd,ho⟩
  · exact hne i hi
  · change (p i+C (a : L)*q i).eval t = 0 at hm
    rw [eval_add,eval_mul,eval_C,hvalue,← add_mul] at hm
    have h : x i + (a : ℤ) ≠ 0 := by have := hpositive i; omega
    have hL : (x i : L)+(a : L) ≠ 0 := by
      have : ((x i + (a : ℤ) : ℤ) : L) ≠ 0 := by exact_mod_cast h
      simpa using this
    exact (mul_ne_zero hL (hne i)) hm

open P931.UpstreamRadical in
theorem finite_parameters_with_three_actual_bad_points
    (p q : Fin 2 → L[X]) (k : Fin 2 → ℕ)
    (a b c : Option L) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : boundaryBad p q k a) (hb : boundaryBad p q k b) (hc : boundaryBad p q k c) :
    {t : L | ∃ x : Fin 2 → ℤ, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x ∧
      (∀ i, (p i).eval t = (x i : L)*(q i).eval t) ∧ (∀ i, (q i).eval t ≠ 0)}.Finite := by
  classical
  obtain ⟨A,hA⟩ := boundary_avoids_outside_finite_set p q k a ha
  obtain ⟨B,hB⟩ := boundary_avoids_outside_finite_set p q k b hb
  obtain ⟨C,hC⟩ := boundary_avoids_outside_finite_set p q k c hc
  apply (finite_projective_parameters_avoiding_three L a b c hab hac hbc (A ∪ B ∪ C)).subset
  rintro t ⟨x,hx,hs,hvalue,hn⟩
  refine ⟨integral_positive_parameter_not_boundary p q k a ha t x hx hvalue hn,
    integral_positive_parameter_not_boundary p q k b hb t x hx hvalue hn,
    integral_positive_parameter_not_boundary p q k c hc t x hx hvalue hn,?_⟩
  intro v hv z hz
  have H : Place.fin v ∉ A ∧ Place.fin v ∉ B ∧ Place.fin v ∉ C := by simpa [or_assoc] using hv
  rcases (show z = a ∨ z = b ∨ z = c from hz) with rfl|rfl|rfl
  · exact hA v H.1 t x hs hvalue
  · exact hB v H.2.1 t x hs hvalue
  · exact hC v H.2.2 t x hs hvalue

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.finite_place_int_unit_iff
#print axioms P931.UpstreamCurve.finite_place_int_le_one
#print axioms P931.UpstreamCurve.finite_place_eval_le_one
#print axioms P931.UpstreamCurve.finite_place_eval_sub_lt_one
#print axioms P931.UpstreamCurve.finite_place_preserve_unit
#print axioms P931.UpstreamCurve.finite_place_finite_mark_chart
#print axioms P931.UpstreamCurve.finite_place_reflect_eval
#print axioms P931.UpstreamCurve.finite_place_reflect_const
#print axioms P931.UpstreamCurve.finite_place_reflect_coeff_le_one

#print axioms P931.UpstreamCurve.finite_place_no_exclusive_integer_factor
#print axioms P931.UpstreamCurve.finite_place_bad_pole_contradiction
#print axioms P931.UpstreamCurve.finite_place_bad_exclusive_mark_contradiction

#print axioms P931.UpstreamCurve.finite_place_boundary_bracket_le
#print axioms P931.UpstreamCurve.finite_place_boundary_avoids

#print axioms P931.UpstreamCurve.boundary_avoids_outside_finite_set
#print axioms P931.UpstreamCurve.integral_positive_parameter_not_boundary
#print axioms P931.UpstreamCurve.finite_parameters_with_three_actual_bad_points
