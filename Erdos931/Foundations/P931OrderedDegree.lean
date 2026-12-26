module
public import Erdos931.Geometry.Projective.P931PoleDegree

/-! Ordered integral coordinates force the ordered map degrees.  A bounded
actual quotient cannot have a pole at a simultaneous divergent limit. -/
public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open scoped Polynomial
open Polynomial Filter Topology
local notation "Xr" => (RatFunc.X : RatFunc K)

theorem bounded_quotient_common_pole_impossible
    (p q : Fin 2 → ℝ[X]) (r s : ℝ[X]) (hc : IsCoprime r s)
    (a : ℕ → ℝ) (x : ℕ → Fin 2 → ℝ)
    (hvalue : ∀ n i, (p i).eval (a n) = x n i*(q i).eval (a n))
    (hne : ∀ n i, (q i).eval (a n) ≠ 0)
    (hlarge : ∀ i, Tendsto (fun n => x n i) atTop atTop)
    (hbound : ∀ n, |r.eval (a n)| ≤ |s.eval (a n)|)
    (hfinite : ∀ b : ℝ, (∀ i, (q i).eval b = 0) → s.eval b = 0)
    (hinfty : (∀ i, (q i).natDegree < (p i).natDegree) → s.natDegree < r.natDegree) :
    False := by
  let z := fun n => compactParameter (a n)
  let B := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hm (n : ℕ) : z n ∈ B := by
    have h := compactParameter_norm (a n)
    have hp := compactParameter_second_pos (a n)
    have hb := abs_nonneg (compactParameter (a n)).1
    have h1 : |(z n).1| ≤ 1 := by dsimp [z]; linarith
    have h2 : (z n).2 ≤ 1 := by dsimp [z]; linarith
    exact ⟨abs_le.mp h1,hp.le,h2⟩
  obtain ⟨b,hb,φ,hφ,hlim⟩ := hB.tendsto_subseq hm
  have hnorm : |b.1|+b.2 = 1 := by
    have hv : Tendsto (fun n => |(z (φ n)).1|+(z (φ n)).2) atTop (𝓝 (|b.1|+b.2)) :=
      (continuous_fst.continuousAt.tendsto.comp hlim).abs.add
        (continuous_snd.continuousAt.tendsto.comp hlim)
    have hh : Tendsto (fun n => |(z (φ n)).1|+(z (φ n)).2) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => (compactParameter_norm (a (φ n))).symm)
    exact tendsto_nhds_unique hv hh
  let d := fun i : Fin 2 => max (p i).natDegree (q i).natDegree
  let D := max r.natDegree s.natDegree
  have hzq (i : Fin 2) : homogeneousEval (q i) (d i) b = 0 :=
    homogeneous_denominator_limit_zero (p i) (q i) (d i) (le_max_left _ _) (le_max_right _ _)
      (a ∘ φ) (fun n => x (φ n) i) (fun n => hvalue (φ n) i)
      (fun n => hne (φ n) i) ((hlarge i).comp hφ.tendsto_atTop) b hlim
  have hineq (n : ℕ) : |homogeneousEval r D (z (φ n))| ≤ |homogeneousEval s D (z (φ n))| := by
    change |homogeneousEval r D (compactParameter (a (φ n)))| ≤ |homogeneousEval s D (compactParameter (a (φ n)))|
    rw [compactParameter_scaled (a (φ n)),homogeneousEval_scaled _ _ (le_max_left _ _),
      homogeneousEval_scaled _ _ (le_max_right _ _),abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound (φ n)) (abs_nonneg _)
  have hlimR := (homogeneousEval_continuous r D).continuousAt.tendsto.comp hlim
  have hlimS := (homogeneousEval_continuous s D).continuousAt.tendsto.comp hlim
  have hlimle : |homogeneousEval r D b| ≤ |homogeneousEval s D b| :=
    le_of_tendsto_of_tendsto hlimR.abs hlimS.abs (Eventually.of_forall hineq)
  by_cases hu : b.2 = 0
  · have hb1 : b.1 ≠ 0 := by intro h; rw [h,abs_zero,hu,add_zero] at hnorm; norm_num at hnorm
    have he : b = (b.1,0) := Prod.ext rfl hu
    have hdeg (i : Fin 2) : (q i).natDegree < (p i).natDegree := by
      have h := hzq i
      rw [he,homogeneousEval_at_infty] at h
      have hco := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hb1)
      by_contra! hn
      have hd : d i = (q i).natDegree := max_eq_right hn
      rw [hd,coeff_natDegree] at hco
      exact (leadingCoeff_ne_zero.mpr (fun h => hne 0 i (by simp [h]))) hco
    have hdeg' := hinfty hdeg
    have hD : D = r.natDegree := max_eq_left hdeg'.le
    rw [he,homogeneousEval_at_infty,homogeneousEval_at_infty,hD,
      coeff_eq_zero_of_natDegree_lt hdeg',zero_mul,abs_zero,coeff_natDegree] at hlimle
    have hnonzero : r ≠ 0 := by intro h; rw [h,natDegree_zero] at hdeg'; omega
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hnonzero) (pow_ne_zero _ hb1))
      (abs_eq_zero.mp (le_antisymm hlimle (abs_nonneg _)))
  · let t := b.1/b.2
    have he : b = (t*b.2,b.2) := Prod.ext (by dsimp [t]; field_simp) rfl
    have hroot (i : Fin 2) : (q i).eval t = 0 := by
      have h := hzq i
      rw [he,homogeneousEval_scaled (q i) (d i) (le_max_right _ _)] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hu)
    have hsr := hfinite t hroot
    rw [he,homogeneousEval_scaled r D (le_max_left _ _),
      homogeneousEval_scaled s D (le_max_right _ _),hsr,zero_mul,abs_zero] at hlimle
    have hr := (mul_eq_zero.mp (abs_eq_zero.mp (le_antisymm hlimle (abs_nonneg _)))).resolve_right
      (pow_ne_zero _ hu)
    obtain ⟨u,v,h⟩ := hc
    have H := congrArg (fun p : ℝ[X] => p.eval t) h
    simp [hr,hsr] at H

theorem rational_poly_real_root_of_embedded_root (s : ℚ[X]) (b : K) (t : ℝ)
    (hb : poleEmbedding b = (t : ℂ))
    (hs : (s.map (algebraMap ℚ K)).eval b = 0) :
    (s.map (algebraMap ℚ ℝ)).eval t = 0 := by
  have H := congrArg poleEmbedding.toRingHom hs
  rw [map_zero, ← eval_map_apply, Polynomial.map_map] at H
  have he : poleEmbedding.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by
    ext z
    exact poleEmbedding.commutes z
  rw [he] at H
  change (s.map (algebraMap ℚ ℂ)).eval (poleEmbedding b) = 0 at H
  rw [hb] at H
  have hmap : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := by
    ext z
    simp
  have h := eval_map_apply (p := s.map (algebraMap ℚ ℝ)) Complex.ofRealHom t
  rw [Polynomial.map_map,hmap] at h
  change (s.map (algebraMap ℚ ℂ)).eval (t : ℂ) = _ at h
  rw [H] at h
  exact Complex.ofRealHom.injective (by simpa using h.symm)

theorem actual_ordered_map_degree (f : Fin 2 → RatFunc K)
    (p q : Fin 2 → ℚ[X]) (hf : ∀ i, Nonconstant (f i))
    (hp : ∀ i, (p i).map (algebraMap ℚ K) = (f i).num)
    (hq : ∀ i, (q i).map (algebraMap ℚ K) = (f i).denom)
    (hmonic : ∀ i, (q i).Monic)
    (hcommon : {z : Option K | rationalPoleAt (f 0) z} =
      {z : Option K | rationalPoleAt (f 1) z})
    (huni : ∀ i, ∀ P Q : Place (RatFunc K), P.ord (f i) < 0 →
      Q.ord (f i) < 0 → P.ord (f i) = Q.ord (f i))
    (a : ℕ → ℚ) (x : ℕ → Fin 2 → ℤ)
    (hval : ∀ (n : ℕ) i, (n : ℤ) < x n i ∧ (q i).eval (a n) ≠ 0 ∧
      (p i).eval (a n) = (x n i : ℚ)*(q i).eval (a n))
    (horder : ∀ n, x n 0 ≤ x n 1) : fdeg (f 0) ≤ fdeg (f 1) := by
  let : FunctionFieldTheory := functionFieldTheory
  by_contra! hdeg
  have hpole (z : Option K) (hz : ∀ i, rationalPoleAt (f i) z) :
      rationalPoleAt (f 0/f 1) z := by
    obtain ⟨P,hP⟩ := ratFunc_projective_place_bijective.2 z
    change P.value Xr = z at hP
    have hord (i : Fin 2) : P.ord (f i) < 0 :=
      (rationalPoleAt_iff_ord_neg P (f i)).mp (hP.symm ▸ hz i)
    have h0 := actual_uniform_pole_degree (f 0) (huni 0) P (hord 0)
    have h1 := actual_uniform_pole_degree (f 1) (huni 1) P (hord 1)
    rw [← hcommon] at h1
    have hc : (0 : ℤ) ≤ ({z : Option K | rationalPoleAt (f 0) z}.ncard : ℤ) := by positivity
    have hlt : P.ord (f 0) < P.ord (f 1) := by
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_left (neg_le_neg hn) hc
      rw [← h0, ← h1] at hm
      exact (not_le.mpr hdeg) (by exact_mod_cast hm)
    rw [← hP,rationalPoleAt_iff_ord_neg,P.ord_div (hf 0).ne_zero (hf 1).ne_zero]
    omega
  obtain ⟨r,s,hr,hs,hc,heval⟩ := actual_ratio_rational_coefficients f p q hf hp hq
  let pR := fun i => (p i).map (algebraMap ℚ ℝ)
  let qR := fun i => (q i).map (algebraMap ℚ ℝ)
  let rR := r.map (algebraMap ℚ ℝ)
  let sR := s.map (algebraMap ℚ ℝ)
  let aR := fun n : ℕ => algebraMap ℚ ℝ (a n)
  let xR := fun (n : ℕ) (i : Fin 2) => (x n i : ℝ)
  apply bounded_quotient_common_pole_impossible pR qR rR sR
    (hc.map (Polynomial.mapRingHom (algebraMap ℚ ℝ))) aR xR
  · intro n i
    simp only [pR,qR,aR,xR,eval_map_apply]
    rw [(hval n i).2.2,map_mul,map_intCast]
  · intro n i
    simp only [qR,aR,eval_map_apply]
    exact fun h => (hval n i).2.1 ((algebraMap ℚ ℝ).injective (by simpa using h))
  · intro i
    apply tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    dsimp [xR]
    exact_mod_cast (hval n i).1.le
  · intro n
    have hy : x n 1 ≠ 0 := by have H := (hval n 1).1; omega
    have h := heval (a n) (x n 0) (x n 1) (hval n 0).2.1 (hval n 1).2.1
      (hval n 0).2.2 (hval n 1).2.2 hy
    simp only [rR,sR,aR,eval_map_apply,h.2,map_mul,map_div₀,map_intCast,abs_mul]
    have h0 : 0 ≤ (x n 0 : ℝ) := by exact_mod_cast (show 0 ≤ x n 0 by have H := (hval n 0).1; omega)
    have h1 : 0 < (x n 1 : ℝ) := by exact_mod_cast (show 0 < x n 1 by have H := (hval n 1).1; omega)
    have H : |(x n 0 : ℝ)/(x n 1 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg h0 h1.le)]
      apply (div_le_one h1).mpr
      exact_mod_cast horder n
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H (abs_nonneg ((algebraMap ℚ ℝ) (s.eval (a n))))
  · intro t ht
    obtain ⟨b,hb,hroot⟩ := common_real_denominator_root_in_K q hmonic t ht
    have H := hpole (some b) (fun i => by
      change (f i).denom.eval b = 0
      rw [← hq i]
      exact hroot i)
    change (f 0/f 1).denom.eval b = 0 at H
    rw [← hs] at H
    exact rational_poly_real_root_of_embedded_root s b t hb H
  · intro ht
    have H := hpole none (fun i => by
      change (f i).denom.natDegree < (f i).num.natDegree
      rw [← hp i,← hq i,natDegree_map,natDegree_map]
      simpa [pR,qR] using ht i)
    change (f 0/f 1).denom.natDegree < (f 0/f 1).num.natDegree at H
    rw [← hr,← hs,natDegree_map,natDegree_map] at H
    simpa [rR,sR] using H

open P931.UpstreamRadical in
theorem infinite_ordered_shared_block_actual_normalization
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x ∧ x 0 ≤ x 1) :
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
          ((f i).denom).rootMultiplicity b = ((f i).denom).rootMultiplicity c))) ∧
      (let U := {z : Option K | rationalPoleAt (f 0) z}
       let M := fun i => actualMarkedSet (f i) (k i)
       let E := (M 0 \ M 1) ∪ (M 1 \ M 0)
       E.Finite ∧ U.ncard + E.ncard ≤ 2) ∧ fdeg (f 0) ≤ fdeg (f 1) := by
  obtain ⟨f,p,q,a,x,hf,hgen,hcoef,hx,hvalue,hpoles,hmark⟩ :=
    infinite_shared_block_actual_mark_budget k hk S hS (fun x hx => ⟨(hgood x hx).1,(hgood x hx).2.1⟩)
  refine ⟨f,p,q,a,x,hf,hgen,hcoef,hx,hvalue,hpoles,hmark,?_⟩
  apply actual_ordered_map_degree f p q hf (fun i => (hcoef i).1)
    (fun i => (hcoef i).2.1) (fun i => (hcoef i).2.2.2)
  · rcases hpoles with ⟨_,h,_⟩|⟨_,_,_,_,_,h,_⟩
    · exact (h 0).trans (h 1).symm
    · exact (h 0).trans (h 1).symm
  · intro i
    apply actual_poles_uniform (f i) (hf i)
    rcases hpoles with ⟨z,h,_⟩|⟨b,c,hbc,_,_,h,hm⟩
    · exact Or.inl ⟨z,h i⟩
    · exact Or.inr ⟨b,c,hbc,h i,(hm i).2⟩
  · exact hvalue
  · exact fun n => (hgood _ (hx n)).2.2

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.bounded_quotient_common_pole_impossible

#print axioms P931.UpstreamCurve.rational_poly_real_root_of_embedded_root
#print axioms P931.UpstreamCurve.actual_ordered_map_degree

#print axioms P931.UpstreamCurve.infinite_ordered_shared_block_actual_normalization
