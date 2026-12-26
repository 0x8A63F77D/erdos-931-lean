module
public import Erdos931.Assembly.P931ComplexInterface
public import Erdos931.Geometry.Comparable.ComparableDoublePoleEscape

public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.LowerEndpoint
open scoped Polynomial

open P931.UpstreamRadical in
theorem infinite_integer_pairs_complex_projective_ordered_escape [DecidableEq K]
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x ∧ x 0 + (k 0 : ℤ) ≤ x 1) :
    ∃ g : Fin 2 → RatFunc ℂ,
      (∀ i c, g i ≠ RatFunc.C c) ∧
      (∀ i, ∃ p q : ℚ[X], (g i).num = p.map (algebraMap ℚ ℂ) ∧
        (g i).denom = q.map (algebraMap ℚ ℂ)) ∧
      pPoles (g 0) = pPoles (g 1) ∧
      (∃ P ∈ pPoles (g 0), ∀ c : ℂ, P = some c → Complex.conjAe c = c) ∧
      (∀ i P, P ∈ pPoles (g i) → ∀ Q ∈ pPoles (g i), polePart P (g i) = polePart Q (g i)) ∧
      ((pPoles (g 0)).card +
        ((pMarks (g 0) ((Finset.range (k 0)).image (fun a : ℕ => -(a:ℂ))) \
          pMarks (g 1) ((Finset.range (k 1)).image (fun a : ℕ => -(a:ℂ)))) ∪
         (pMarks (g 1) ((Finset.range (k 1)).image (fun a : ℕ => -(a:ℂ))) \
          pMarks (g 0) ((Finset.range (k 0)).image (fun a : ℕ => -(a:ℂ))))).card ≤ 2) ∧
      0 < pDegree (g 0) ∧ pDegree (g 0) ≤ pDegree (g 1) ∧
      (∀ P ∈ pPoles (g 0), (polePart P (g 1) : ℚ)/(polePart P (g 0) : ℚ) =
        (pDegree (g 1) : ℚ)/(pDegree (g 0) : ℚ)) ∧
      IntermediateField.adjoin ℂ (Set.range g) = ⊤ ∧
      comparableProjectiveEscape (g 0) (g 1) (k 0) := by
  classical
  obtain ⟨f,p,q,a,x,hf,hgen,hcoef,hx,hvalue,hpoles,hmark,hdegree⟩ :=
    infinite_ordered_shared_block_actual_normalization k hk S hS (fun x hx =>
      ⟨(hgood x hx).1,(hgood x hx).2.1,by
        have H := (hgood x hx).2.2
        have hk': (0:ℤ)≤k 0 := by positivity
        omega⟩)
  let g : Fin 2 → RatFunc ℂ := fun i => complexRat (f i)
  have hcommon : pPoles (f 0) = pPoles (f 1) := by
    apply Finset.coe_injective
    rw [downstream_poles_eq_actual _ (hf 0),downstream_poles_eq_actual _ (hf 1)]
    rcases hpoles with ⟨_,h,_⟩|⟨_,_,_,_,_,h,_⟩
    · exact (h 0).trans (h 1).symm
    · exact (h 0).trans (h 1).symm
  have huni (i : Fin 2) : ∀ P Q : Place (RatFunc K), P.ord (f i) < 0 →
      Q.ord (f i) < 0 → P.ord (f i) = Q.ord (f i) := by
    apply actual_poles_uniform (f i) (hf i)
    rcases hpoles with ⟨z,h,_⟩|⟨b,c,hbc,_,_,h,hm⟩
    · exact Or.inl ⟨z,h i⟩
    · exact Or.inr ⟨b,c,hbc,h i,(hm i).2⟩
  have hp (i : Fin 2) : pPoles (g i) = (pPoles (f i)).map complexPoint :=
    complexRat_poles _ (hf i).ne_zero
  have hm (i : Fin 2) : pMarks (g i) ((Finset.range (k i)).image (fun a : ℕ => -(a:ℂ))) =
      (pMarks (f i) (originalBlockLabels (k i))).map complexPoint := by
    rw [← complexBlockLabels,complexRat_marks _ (hf i).ne]
  have hdeg (i : Fin 2) : pDegree (g i) = pDegree (f i) := complexRat_degree _
  refine ⟨g,fun i => complexRat_nonconstant _ (hf i).ne,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact ⟨p i,q i,complexRat_rational_coefficients _ _ _ (hcoef i).1 (hcoef i).2.1⟩
  · rw [hp 0,hp 1,hcommon]
  · have hreal : ∀ P ∈ pPoles (f 0), ∀ b : K, P = some b →
        Complex.conjAe (poleEmbedding b) = poleEmbedding b := by
      intro P hP b rfl
      have hP' : rationalPoleAt (f 0) (some b) := by
        have H := downstream_poles_eq_actual _ (hf 0)
        change some b ∈ {z | rationalPoleAt (f 0) z}
        rw [← H]
        exact hP
      rcases hpoles with ⟨z,h,hz⟩|⟨u,v,_,hu,hv,h,_⟩
      · apply hz b
        have H : some b ∈ ({z} : Set (Option K)) := by
          rw [← h 0]
          exact hP'
        exact (Set.mem_singleton_iff.mp H).symm
      · have H : some b ∈ ({some u,some v} : Set (Option K)) := by
          rw [← h 0]
          exact hP'
        rcases H with H|H
        · exact Option.some.inj H ▸ hu
        · exact Option.some.inj H ▸ hv
    obtain ⟨z,hz⟩ := pPoles_nonempty _ (hf 0).ne
    refine ⟨complexPoint z,by rw [hp]; exact Finset.mem_map.mpr ⟨z,hz,rfl⟩,?_⟩
    intro c hc
    cases z with
    | none => cases hc
    | some b =>
      have he : poleEmbedding b = c := Option.some.inj hc
      rw [← he]
      exact hreal _ hz b rfl
  · intro i P hP Q hQ
    rw [hp] at hP hQ
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hP
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hQ
    change polePart (complexPoint u) (complexRat (f i)) = polePart (complexPoint v) (complexRat (f i))
    rw [complexRat_polePart,complexRat_polePart]
    obtain ⟨U,hU⟩ := ratFunc_projective_place_bijective.2 u
    obtain ⟨V,hV⟩ := ratFunc_projective_place_bijective.2 v
    change U.value (RatFunc.X : RatFunc K) = u at hU
    change V.value (RatFunc.X : RatFunc K) = v at hV
    have hu' := (mem_pPoles _ (hf i).ne_zero _).mp hu
    have hv' := (mem_pPoles _ (hf i).ne_zero _).mp hv
    rw [← hU,pOrder_eq_actual_order _ _ (hf i).ne_zero] at hu'
    rw [← hV,pOrder_eq_actual_order _ _ (hf i).ne_zero] at hv'
    rw [polePart,polePart,← hU,← hV,pOrder_eq_actual_order _ _ (hf i).ne_zero,
      pOrder_eq_actual_order _ _ (hf i).ne_zero,huni i U V hu' hv']
  · rw [hp,hm,hm,← Finset.map_sdiff,← Finset.map_sdiff,← Finset.map_union,
      Finset.card_map,Finset.card_map]
    dsimp only at hmark
    have H := hmark.2
    rw [← downstream_poles_eq_actual _ (hf 0),Set.ncard_coe_finset,
      ← downstream_marks_eq_actual _ (hf 0),← downstream_marks_eq_actual _ (hf 1),
      ← Finset.coe_sdiff,← Finset.coe_sdiff,← Finset.coe_union,Set.ncard_coe_finset] at H
    exact H
  · rw [hdeg]
    exact pDegree_pos _ (hf 0).ne
  · rw [hdeg,hdeg,downstream_degree_eq_actual _ (hf 0),downstream_degree_eq_actual _ (hf 1)]
    exact_mod_cast hdegree
  · intro P hP
    rw [hp] at hP
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hP
    change (polePart (complexPoint z) (complexRat (f 1)) : ℚ) /
      (polePart (complexPoint z) (complexRat (f 0)) : ℚ) = _
    rw [complexRat_polePart,complexRat_polePart,hdeg,hdeg]
    exact downstream_common_pole_ratio f hf hcommon huni z hz
  · refine ⟨complexRat_generates f hgen,?_⟩
    intro R
    obtain ⟨n,hn⟩ := exists_nat_gt R
    let z : ℂ := (a n:ℂ)
    have hcoefC (i : Fin 2) :=
      complexRat_rational_coefficients (f i) (p i) (q i) (hcoef i).1 (hcoef i).2.1
    have hd (i : Fin 2) : (g i).denom.eval z≠0 := by
      change (complexRat (f i)).denom.eval z≠0
      rw [(hcoefC i).2]
      change ((q i).map (algebraMap ℚ ℂ)).eval ((algebraMap ℚ ℂ) (a n))≠0
      rw [Polynomial.eval_map_apply]
      simpa only [map_zero] using (algebraMap ℚ ℂ).injective.ne (hvalue n i).2.1
    have hv (i : Fin 2) : normalizedMapAt (g i) z=(x n i:ℂ) := by
      unfold normalizedMapAt
      change (complexRat (f i)).num.eval z/(complexRat (f i)).denom.eval z=_
      rw [(hcoefC i).1,(hcoefC i).2]
      change ((p i).map (algebraMap ℚ ℂ)).eval ((algebraMap ℚ ℂ) (a n))/
        ((q i).map (algebraMap ℚ ℂ)).eval ((algebraMap ℚ ℂ) (a n))=_
      rw [Polynomial.eval_map_apply,Polynomial.eval_map_apply,(hvalue n i).2.2,map_mul,map_intCast]
      apply mul_div_cancel_right₀
      simpa only [map_zero] using (algebraMap ℚ ℂ).injective.ne (hvalue n i).2.1
    have hu : (0:ℝ)<x n 0 := by exact_mod_cast (show (0:ℤ)<x n 0 by have := (hvalue n 0).1; omega)
    have huv : (x n 0:ℝ)+k 0≤x n 1 := by exact_mod_cast (hgood _ (hx n)).2.2
    have hnu : (n:ℝ)<x n 0 := by exact_mod_cast (hvalue n 0).1
    refine ⟨some z,(x n 0:ℝ),(x n 1:ℝ),hu,hn.trans hnu,huv,?_,?_⟩
    · apply (comparableFiniteValue_order (g 0) z _ (complexRat_nonconstant _ (hf 0).ne)).mpr
      exact ⟨hd 0,by simpa using hv 0⟩
    · apply (comparableFiniteValue_order (g 1) z _ (complexRat_nonconstant _ (hf 1).ne)).mpr
      exact ⟨hd 1,by simpa using hv 1⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.infinite_integer_pairs_complex_projective_ordered_escape
