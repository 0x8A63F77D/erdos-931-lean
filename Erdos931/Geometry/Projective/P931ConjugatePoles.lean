module
public import Erdos931.Geometry.Projective.P931RationalPoleExclusion

/-! Actual pole union is Galois invariant; with at most two poles and a
common pole, excluding two split rational poles forces common conjugate poles. -/
public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence (qbar)
open scoped Polynomial
open Polynomial

theorem rational_polynomial_galois_invariant (p : ℚ[X]) (σ : K ≃ₐ[ℚ] K) :
    (p.map (algebraMap ℚ K)).map σ.toRingEquiv.toRingHom = p.map (algebraMap ℚ K) := by
  rw [Polynomial.map_map]
  congr 1
  ext a
  exact σ.commutes a

theorem rational_polynomial_root_galois (p : ℚ[X]) (σ : K ≃ₐ[ℚ] K) (b : K) :
    (p.map (algebraMap ℚ K)).eval (σ b) = σ ((p.map (algebraMap ℚ K)).eval b) := by
  conv_lhs => rw [← rational_polynomial_galois_invariant p σ]
  exact eval_map_apply (p := p.map (algebraMap ℚ K)) σ.toRingEquiv.toRingHom b

theorem rational_polynomial_multiplicity_galois (p : ℚ[X]) (σ : K ≃ₐ[ℚ] K) (b : K) :
    (p.map (algebraMap ℚ K)).rootMultiplicity (σ b) = (p.map (algebraMap ℚ K)).rootMultiplicity b := by
  conv_lhs => rw [← rational_polynomial_galois_invariant p σ]
  exact (eq_rootMultiplicity_map σ.injective b).symm

theorem actual_pole_galois (f : RatFunc K) (p q : ℚ[X])
    (_hp : p.map (algebraMap ℚ K) = f.num)
    (hq : q.map (algebraMap ℚ K) = f.denom)
    (σ : K ≃ₐ[ℚ] K) (z : Option K) :
    rationalPoleAt f (z.map σ) ↔ rationalPoleAt f z := by
  cases z with
  | none => rfl
  | some b =>
    simp only [Option.map_some, rationalPoleAt, ← hq, rational_polynomial_root_galois,
      map_eq_zero_iff _ σ.injective]

theorem actual_pole_finite (f : RatFunc K) : {z : Option K | rationalPoleAt f z}.Finite := by
  classical
  apply ((Set.finite_singleton (none : Option K)).union
    (f.denom.roots.toFinset.finite_toSet.image some)).subset
  intro z hz
  cases z with
  | none => exact Or.inl rfl
  | some b =>
    right
    refine ⟨b, ?_, rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots (RatFunc.denom_ne_zero f)).mpr hz)

theorem option_galois_fixed_is_rational (z : Option K)
    (h : ∀ σ : K ≃ₐ[ℚ] K, z.map σ = z) :
    ∃ t : Option ℚ, t.map (algebraMap ℚ K) = z := by
  cases z with
  | none => exact ⟨none,rfl⟩
  | some b =>
    have hb : b ∈ Set.range (algebraMap ℚ K) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      exact fun σ => Option.some.inj (h σ)
    obtain ⟨t,ht⟩ := hb
    exact ⟨some t,congrArg some ht⟩

theorem option_rational_galois_fixed (t : Option ℚ) (σ : K ≃ₐ[ℚ] K) :
    (t.map (algebraMap ℚ K)).map σ = t.map (algebraMap ℚ K) := by
  cases t <;> simp

theorem option_galois_injective (σ : K ≃ₐ[ℚ] K) : Function.Injective (Option.map σ) := by
  intro a b h
  cases a <;> cases b <;> simp_all [σ.injective.eq_iff]

theorem stable_pair_fixed_other (U : Set (Option K)) (a b : Option K) (hab : a ≠ b)
    (hU : U = {a,b})
    (hstable : ∀ σ : K ≃ₐ[ℚ] K, ∀ z ∈ U, z.map σ ∈ U)
    (σ : K ≃ₐ[ℚ] K) (ha : a.map σ = a) : b.map σ = b := by
  have hb : b.map σ ∈ U := hstable σ b (by simp [hU])
  rw [hU] at hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
  rcases hb with hb|hb
  · exact (hab (option_galois_injective σ (ha.trans hb.symm))).elim
  · exact hb

theorem actual_pole_union_classification (f : Fin 2 → RatFunc K) (p q : Fin 2 → ℚ[X])
    (hp : ∀ i, (p i).map (algebraMap ℚ K) = (f i).num)
    (hq : ∀ i, (q i).map (algebraMap ℚ K) = (f i).denom)
    (hn : {z : Option K | rationalPoleAt (f 0) z ∨ rationalPoleAt (f 1) z}.ncard ≤ 2)
    (hs : {z : Option ℚ | ∃ i, splitRationalPoleAt (p i) (q i) z}.Subsingleton)
    (a : Option K) (ha : ∀ i, rationalPoleAt (f i) a) :
    (∀ i, {z : Option K | rationalPoleAt (f i) z} = {a}) ∨
    ∃ b : K, ∃ c : K, b ≠ c ∧ a = some b ∧
      (∀ i, {z : Option K | rationalPoleAt (f i) z} = {some b,some c}) ∧
      (∀ i, ((f i).denom).rootMultiplicity b = ((f i).denom).rootMultiplicity c) := by
  classical
  let U := {z : Option K | rationalPoleAt (f 0) z ∨ rationalPoleAt (f 1) z}
  have hfin : U.Finite := (actual_pole_finite (f 0)).union (actual_pole_finite (f 1))
  have haU : a ∈ U := Or.inl (ha 0)
  have hstable (σ : K ≃ₐ[ℚ] K) (z : Option K) (hz : z ∈ U) : z.map σ ∈ U := by
    rcases hz with h|h
    · exact Or.inl ((actual_pole_galois (f 0) (p 0) (q 0) (hp 0) (hq 0) σ z).mpr h)
    · exact Or.inr ((actual_pole_galois (f 1) (p 1) (q 1) (hp 1) (hq 1) σ z).mpr h)
  by_cases hsmall : U.ncard ≤ 1
  · left
    have hsub : U.Subsingleton := by
      intro z hz w hw
      exact (Set.ncard_le_one_iff hfin).mp hsmall hz hw
    intro i
    ext z
    constructor
    · intro hz
      have hzU : z ∈ U := by fin_cases i <;> [exact Or.inl hz; exact Or.inr hz]
      exact hsub hzU haU
    · rintro rfl
      exact ha i
  · right
    have htwo : U.ncard = 2 := by change U.ncard ≤ 2 at hn; omega
    obtain ⟨u,v,huv,hU⟩ := Set.ncard_eq_two.mp htwo
    have hauv : a = u ∨ a = v := by simpa [hU] using haU
    obtain ⟨d,had,hU⟩ : ∃ d, a ≠ d ∧ U = {a,d} := by
      rcases hauv with rfl|rfl
      · exact ⟨v,huv,hU⟩
      · exact ⟨u,huv.symm,by simpa [Set.pair_comm] using hU⟩
    have hdU : d ∈ U := by simp [hU]
    have hmove : ∃ σ : K ≃ₐ[ℚ] K, a.map σ = d := by
      by_contra! h
      have hfix (σ : K ≃ₐ[ℚ] K) : a.map σ = a := by
        have H := hstable σ a haU
        rw [hU] at H
        exact (show a.map σ = a ∨ a.map σ = d from H).resolve_right (h σ)
      obtain ⟨s,hs'⟩ := option_galois_fixed_is_rational a hfix
      obtain ⟨t,ht'⟩ := option_galois_fixed_is_rational d
        (fun σ => stable_pair_fixed_other U a d had hU hstable σ (hfix σ))
      have hr (z : Option ℚ) (hz : z.map (algebraMap ℚ K) ∈ U) :
          z ∈ {z : Option ℚ | ∃ i, splitRationalPoleAt (p i) (q i) z} := by
        rcases hz with h|h
        · exact ⟨0,(split_rational_pole_iff_actual (f 0) (p 0) (q 0) (hp 0) (hq 0) z).mpr h⟩
        · exact ⟨1,(split_rational_pole_iff_actual (f 1) (p 1) (q 1) (hp 1) (hq 1) z).mpr h⟩
      have he := hs (hr s (hs' ▸ haU)) (hr t (ht' ▸ hdU))
      exact had (hs'.symm.trans ((congrArg (Option.map (algebraMap ℚ K)) he).trans ht'))
    obtain ⟨σ,hσ⟩ := hmove
    have hd (i : Fin 2) : rationalPoleAt (f i) d := hσ ▸
      ((actual_pole_galois (f i) (p i) (q i) (hp i) (hq i) σ a).mpr (ha i))
    cases a with
    | none => exact (had hσ).elim
    | some b =>
      refine ⟨b,σ b,?_,rfl,?_,?_⟩
      · exact fun h => had (hσ.symm ▸ congrArg some h)
      · intro i
        ext z
        have hzU (h : rationalPoleAt (f i) z) : z ∈ U := by fin_cases i <;> [exact Or.inl h; exact Or.inr h]
        constructor
        · intro h
          have H := hzU h
          simpa [hU, ← hσ] using H
        · intro h
          rcases (show z = some b ∨ z = some (σ b) from h) with rfl | rfl
          · exact ha i
          · change rationalPoleAt (f i) (some (σ b))
            simpa only [← hσ, Option.map_some] using hd i
      · intro i
        rw [← hq i]
        exact (rational_polynomial_multiplicity_galois (q i) σ b).symm

@[expose] def poleEmbedding : K →ₐ[ℚ] ℂ :=
  qbar.val.comp toQbar.toAlgHom

@[expose] def poleConjugation : K ≃ₐ[ℚ] K :=
  (toQbar.trans ((Complex.conjAe.restrictScalars ℚ).restrictNormal qbar)).trans toQbar.symm

theorem poleConjugation_complex (b : K) :
    poleEmbedding (poleConjugation b) = Complex.conjAe (poleEmbedding b) := by
  change ((toQbar (poleConjugation b) : qbar) : ℂ) = _
  simp only [poleConjugation, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  exact AlgEquiv.restrictNormal_apply qbar _ (toQbar b)

theorem common_real_denominator_root_in_K (q : Fin 2 → ℚ[X])
    (hq : ∀ i, (q i).Monic) (r : ℝ)
    (hr : ∀ i, ((q i).map (algebraMap ℚ ℝ)).eval r = 0) :
    ∃ b : K, poleEmbedding b = (r : ℂ) ∧
      ∀ i, ((q i).map (algebraMap ℚ K)).eval b = 0 := by
  have hh (i : Fin 2) : ((q i).map (algebraMap ℚ ℂ)).eval (r : ℂ) = 0 := by
    have he := eval_map_apply (p := (q i).map (algebraMap ℚ ℝ)) Complex.ofRealHom r
    rw [Polynomial.map_map, hr i, map_zero] at he
    have hmap : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := by
      ext z
      simp
    rw [hmap] at he
    exact he
  have hAlg : IsAlgebraic ℚ (r : ℂ) := by
    refine ⟨q 0, (hq 0).ne_zero, ?_⟩
    rw [aeval_def, ← eval_map]
    exact hh 0
  let b := toQbar.symm ⟨(r : ℂ), mem_algebraicClosure_iff.mpr hAlg⟩
  have hb : poleEmbedding b = (r : ℂ) := by
    change ((toQbar (toQbar.symm _)) : ℂ) = _
    simp
  refine ⟨b,hb,fun i => ?_⟩
  apply poleEmbedding.injective
  rw [map_zero, ← eval_map_apply, Polynomial.map_map]
  have he : poleEmbedding.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by
    ext z
    exact poleEmbedding.commutes z
  rw [he]
  change ((q i).map (algebraMap ℚ ℂ)).eval (poleEmbedding b) = 0
  rw [hb]
  exact hh i

theorem actual_pole_real_pair (f : Fin 2 → RatFunc K) (p q : Fin 2 → ℚ[X])
    (hp : ∀ i, (p i).map (algebraMap ℚ K) = (f i).num)
    (hq : ∀ i, (q i).map (algebraMap ℚ K) = (f i).denom)
    (b c : K) (hbc : b ≠ c)
    (hb : Complex.conjAe (poleEmbedding b) = poleEmbedding b)
    (hpair : ∀ i, {z : Option K | rationalPoleAt (f i) z} = {some b,some c}) :
    Complex.conjAe (poleEmbedding c) = poleEmbedding c := by
  have hfix : poleConjugation b = b := poleEmbedding.injective (by
    change poleEmbedding (poleConjugation b) = poleEmbedding b
    rw [poleConjugation_complex,hb])
  let U := {z : Option K | rationalPoleAt (f 0) z}
  have hstable (σ : K ≃ₐ[ℚ] K) (z : Option K) (hz : z ∈ U) : z.map σ ∈ U :=
    (actual_pole_galois (f 0) (p 0) (q 0) (hp 0) (hq 0) σ z).mpr hz
  have hc := stable_pair_fixed_other U (some b) (some c)
    (fun h => hbc (Option.some.inj h)) (hpair 0) hstable poleConjugation
    (by simp [hfix])
  rw [← poleConjugation_complex]
  exact congrArg poleEmbedding (Option.some.inj hc)

open P931.UpstreamRadical in
theorem infinite_shared_block_actual_common_poles
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x) :
    ∃ f : Fin 2 → RatFunc K, ∃ p q : Fin 2 → ℚ[X], ∃ a : ℕ → ℚ,
      ∃ x : ℕ → Fin 2 → ℤ,
      (∀ i, Nonconstant (f i)) ∧
      IntermediateField.adjoin K (Set.range f) = ⊤ ∧
      (∀ i, (p i).map (algebraMap ℚ K) = (f i).num ∧
        (q i).map (algebraMap ℚ K) = (f i).denom ∧ IsCoprime (p i) (q i) ∧ (q i).Monic) ∧
      (∀ n, x n ∈ S) ∧
      (∀ (n : ℕ) (i : Fin 2), (n : ℤ) < x n i ∧ (q i).eval (a n) ≠ 0 ∧
        (p i).eval (a n) = (x n i : ℚ) * (q i).eval (a n)) ∧
      ((∃ z : Option K, (∀ i, {v : Option K | rationalPoleAt (f i) v} = {z}) ∧
        (∀ b : K, z = some b → Complex.conjAe (poleEmbedding b) = poleEmbedding b)) ∨
      (∃ b c : K, b ≠ c ∧
        Complex.conjAe (poleEmbedding b) = poleEmbedding b ∧
        Complex.conjAe (poleEmbedding c) = poleEmbedding c ∧
        (∀ i, {v : Option K | rationalPoleAt (f i) v} = {some b,some c}) ∧
        (∀ i, 0 < ((f i).denom).rootMultiplicity b ∧
          ((f i).denom).rootMultiplicity b = ((f i).denom).rootMultiplicity c))) := by
  obtain ⟨f,p,q,a,x,hn,hgen,hsize,hcoef,hx,hval,hreal⟩ :=
    infinite_shared_block_common_real_pole k hk S hS hgood
  refine ⟨f,p,q,a,x,hn,hgen,hcoef,hx,hval,?_⟩
  have hp (i : Fin 2) := (hcoef i).1
  have hq (i : Fin 2) := (hcoef i).2.1
  have hs := no_two_distinct_split_rational_poles p q a x (fun i => (hcoef i).2.2.1) hval
  rcases hreal with ⟨r,hr⟩ | hr
  · obtain ⟨b,hb,hzero⟩ := common_real_denominator_root_in_K q (fun i => (hcoef i).2.2.2) r hr
    have hcommon (i : Fin 2) : rationalPoleAt (f i) (some b) := by
      change (f i).denom.eval b = 0
      rw [← hq i]
      exact hzero i
    have hbr : Complex.conjAe (poleEmbedding b) = poleEmbedding b := by rw [hb]; simp
    rcases actual_pole_union_classification f p q hp hq hsize hs (some b) hcommon with h | ⟨u,v,huv,he,hpair,hm⟩
    · exact Or.inl ⟨some b,h,fun z hz => Option.some.inj hz ▸ hbr⟩
    · have hu : u = b := (Option.some.inj he).symm
      subst u
      refine Or.inr ⟨b,v,huv,hbr,actual_pole_real_pair f p q hp hq b v huv hbr hpair,hpair,?_⟩
      intro i
      refine ⟨?_,hm i⟩
      exact (rootMultiplicity_pos (RatFunc.denom_ne_zero (f i))).mpr (hcommon i)
  · have hcommon (i : Fin 2) : rationalPoleAt (f i) none := by
      change (f i).denom.natDegree < (f i).num.natDegree
      rw [← hq i, ← hp i, natDegree_map, natDegree_map]
      exact hr i
    rcases actual_pole_union_classification f p q hp hq hsize hs none hcommon with h | ⟨u,v,huv,he,_,_⟩
    · exact Or.inl ⟨none,h,fun b hb => by contradiction⟩
    · contradiction

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.rational_polynomial_galois_invariant
#print axioms P931.UpstreamCurve.rational_polynomial_root_galois
#print axioms P931.UpstreamCurve.rational_polynomial_multiplicity_galois
#print axioms P931.UpstreamCurve.actual_pole_galois
#print axioms P931.UpstreamCurve.actual_pole_finite
#print axioms P931.UpstreamCurve.option_galois_fixed_is_rational
#print axioms P931.UpstreamCurve.option_rational_galois_fixed
#print axioms P931.UpstreamCurve.stable_pair_fixed_other
#print axioms P931.UpstreamCurve.actual_pole_union_classification

#print axioms P931.UpstreamCurve.poleConjugation_complex
#print axioms P931.UpstreamCurve.common_real_denominator_root_in_K
#print axioms P931.UpstreamCurve.actual_pole_real_pair

#print axioms P931.UpstreamCurve.infinite_shared_block_actual_common_poles
