module
public import Conjectures.Erdos.P931.SeriesTaylorSemanticBridge
public import Conjectures.Erdos.P931.SeriesSharedJets
public import Conjectures.Erdos.P931.SeriesExclusiveOrders

@[expose] public section

/-!
# Grouped source polynomial at ordinary and exclusive points

The local bounds in SeriesExclusiveOrders are applied to each
actual grouped term, with its true derivative-weight budget.
List induction preserves the same exact global polynomial; there is
no alternate column enumeration or assumption about its local order.
-/
namespace Conjectures.Erdos.P931
open SeriesTaylorSemanticBridge
open scoped LaurentSeries
noncomputable section
variable {K : Type*} [Field K]

theorem seriesR_exclusive (f g : LS K) : seriesR f g = Exclusive.R f g := rfl

theorem seriesS_exclusive (f g : LS K) : seriesS f g = Exclusive.S f g := by
  unfold seriesS seriesD seriesR Exclusive.S Exclusive.R
  rw [div_eq_mul_inv, one_div]
  ring

theorem seriesT_exclusive (f g : LS K) : seriesT f g = Exclusive.T f g := by
  unfold seriesT seriesD Exclusive.T
  rw [seriesS_exclusive, div_eq_mul_inv, one_div]
  ring

theorem seriesU_exclusive (f g : LS K) : seriesU f g = Exclusive.U f g := by
  rw [seriesU, seriesR_exclusive, seriesS_exclusive, seriesT_exclusive, Exclusive.U]

/-- Weight bound for an arbitrary grouped source list. -/
def tripleWeightsOK (gs : List JetThirdCore.JetGroup) : Prop :=
  ∀ g ∈ gs, g.exponent.k + 3*g.exponent.ell + 5*g.exponent.m + 5*g.exponent.u ≤ 19

variable [CharZero K]

theorem groupedTerm_exclusive (F G f g : LS K) (e : JetThirdCore.JetExp)
    (t : JetThirdCore.XYTerm) (h : e.k + 3*e.ell + 5*e.m + 5*e.u ≤ 19) :
    actualTerm (rationalTaylorCoeffHom K) e t (F ^ 2) (G ^ 2)
        (seriesR f g) (seriesS f g) (seriesT f g) (seriesU f g) =
      rationalTaylorCoeffHom K t.coefficient *
        Exclusive.term F G f g ⟨t.a, t.b, e.k, e.ell, e.m, e.u, h⟩ := by
  simp only [actualTerm, actualJetMonomial, Exclusive.term, seriesR_exclusive,
    seriesS_exclusive, seriesT_exclusive, seriesU_exclusive, pow_mul]
  ring

theorem groupedSingleOrder {F G f g : LS K} {d : ℤ}
    (hx : jetOrder 0 F) (hy : jetOrder 0 G)
    (hf : jetOrder d f) (hg : jetOrder d g)
    (hv : jetOrder (3*d) (Exclusive.V f g))
    (ht : jetOrder (5*d) (Exclusive.B f (Exclusive.V f g)))
    (hu : jetOrder (5*d) (Exclusive.B g (Exclusive.V f g)))
    (e : JetThirdCore.JetExp) (ts : List JetThirdCore.XYTerm)
    (h : e.k + 3*e.ell + 5*e.m + 5*e.u ≤ 19) :
    jetOrder (19*d) (f ^ 19 * actualGroup (rationalTaylorCoeffHom K) e ts
      (F ^ 2) (G ^ 2) (seriesR f g) (seriesS f g) (seriesT f g) (seriesU f g)) := by
  induction ts with
  | nil =>
    simp only [actualGroup, List.map_nil, List.sum_nil, mul_zero]
    exact jetOrder_zero _
  | cons t ts ih =>
    change jetOrder (19*d) (f ^ 19 *
      (actualTerm (rationalTaylorCoeffHom K) e t (F ^ 2) (G ^ 2)
        (seriesR f g) (seriesS f g) (seriesT f g) (seriesU f g) +
        actualGroup (rationalTaylorCoeffHom K) e ts (F ^ 2) (G ^ 2)
          (seriesR f g) (seriesS f g) (seriesT f g) (seriesU f g)))
    rw [mul_add]
    apply tripleJetOrder_add _ ih
    rw [groupedTerm_exclusive F G f g e t h, mul_left_comm]
    simpa only [zero_add] using jetOrder_mul (rationalTaylorCoeff_order t.coefficient)
      (Exclusive.termOrder hx hy hf hg hv ht hu
        ⟨t.a, t.b, e.k, e.ell, e.m, e.u, h⟩)

theorem groupedWeightedOrder {F G f g : LS K} {d : ℤ}
    (hx : jetOrder 0 F) (hy : jetOrder 0 G)
    (hf : jetOrder d f) (hg : jetOrder d g)
    (hv : jetOrder (3*d) (Exclusive.V f g))
    (ht : jetOrder (5*d) (Exclusive.B f (Exclusive.V f g)))
    (hu : jetOrder (5*d) (Exclusive.B g (Exclusive.V f g)))
    (gs : List JetThirdCore.JetGroup) (hWeight : tripleWeightsOK gs) :
    jetOrder (19*d) (f ^ 19 * actualGroupedEvaluation (rationalTaylorCoeffHom K) gs
      (F ^ 2) (G ^ 2) (seriesR f g) (seriesS f g) (seriesT f g) (seriesU f g)) := by
  induction gs with
  | nil =>
    simp only [actualGroupedEvaluation, List.map_nil, List.sum_nil, mul_zero]
    exact jetOrder_zero _
  | cons Gs gs ih =>
    change jetOrder (19*d) (f ^ 19 *
      (actualGroup (rationalTaylorCoeffHom K) Gs.exponent Gs.terms (F ^ 2) (G ^ 2)
        (seriesR f g) (seriesS f g) (seriesT f g) (seriesU f g) +
        actualGroupedEvaluation (rationalTaylorCoeffHom K) gs (F ^ 2) (G ^ 2)
          (seriesR f g) (seriesS f g) (seriesT f g) (seriesU f g)))
    rw [mul_add]
    exact tripleJetOrder_add
      (groupedSingleOrder hx hy hf hg hv ht hu Gs.exponent Gs.terms (hWeight Gs (by simp)))
      (ih (fun j hj => hWeight j (by simp [hj])))

/-- The actual grouped polynomial at an ordinary point. -/
theorem groupedPsiOrdinary (gs : List JetThirdCore.JetGroup) (hWeight : tripleWeightsOK gs)
    (F G f g : LS K) (hF : jetOrder 0 F) (hG : jetOrder 0 G)
    (hf : jetOrder 0 f) (hg : jetOrder 0 g) :
    jetOrder 0 (tripleSharedPsi F G f g
      (actualGroupedEvaluation (rationalTaylorCoeffHom K) gs (F ^ 2) (G ^ 2)
        (seriesR f g) (seriesS f g) (seriesT f g) (seriesU f g))) := by
  have hv : jetOrder 0 (Exclusive.V f g) :=
    jetOrder_sub (jetOrder_mul hf (Exclusive.regularD hg))
      (jetOrder_mul hg (Exclusive.regularD hf))
  have hBf := Exclusive.bracketBound hf (Exclusive.regularD hf) hv (Exclusive.regularD hv)
      (show (0 : ℤ) ≤ 0+0 by decide) (show (0 : ℤ) ≤ 0+0 by decide)
  have hBg := Exclusive.bracketBound hg (Exclusive.regularD hg) hv (Exclusive.regularD hv)
      (show (0 : ℤ) ≤ 0+0 by decide) (show (0 : ℤ) ≤ 0+0 by decide)
  have hp := groupedWeightedOrder hF hG hf hg (by simpa using hv)
    (by simpa using hBf) (by simpa using hBg) gs hWeight
  have hdiff := jetOrder_pow_mul (jetOrder_sub hg hf) 2
  have hFp := jetOrder_pow_mul hF 6
  have hGq := jetOrder_pow_mul hG 4
  have hFs : jetOrder 0 (F ^ 2 - 1) := jetOrder_sub
    (by simpa using jetOrder_pow_mul hF 2) tripleJetOrder_one
  have hGs : jetOrder 0 (G ^ 2 - 1) := jetOrder_sub
    (by simpa using jetOrder_pow_mul hG 2) tripleJetOrder_one
  let P := actualGroupedEvaluation (rationalTaylorCoeffHom K) gs (F ^ 2) (G ^ 2)
        (seriesR f g) (seriesS f g) (seriesT f g) (seriesU f g)
  change jetOrder 0 (tripleSharedPsi F G f g P)
  unfold tripleSharedPsi
  rw [show f^19 * (g-f)^2 * F^6 * (F^2-1)^5 * G^4 * (G^2-1)^3 * P =
    f^19 * P * (g-f)^2 * F^6 * (F^2-1)^5 * G^4 * (G^2-1)^3 by ring]
  simpa using jetOrder_mul (jetOrder_mul (jetOrder_mul (jetOrder_mul (jetOrder_mul hp hdiff) hFp)
    (jetOrder_pow_mul hFs 5)) hGq) (jetOrder_pow_mul hGs 3)

/-- Actual grouped polynomial at an exclusive point. Existing
Wronskian bounds are applied to the terms and then the genuine
finite root product adds at least three orders. -/
theorem groupedPsiExclusive (gs : List JetThirdCore.JetGroup) (hWeight : tripleWeightsOK gs)
    (F G f g : LS K) (hF : jetOrder 0 F) (hG : jetOrder 0 G)
    (h : Exclusive.Mark f g) (hroot : Exclusive.Root F G) :
    jetOrder (-18) (tripleSharedPsi F G f g
      (actualGroupedEvaluation (rationalTaylorCoeffHom K) gs (F ^ 2) (G ^ 2)
        (seriesR f g) (seriesS f g) (seriesT f g) (seriesU f g))) := by
  obtain ⟨hf, hg, hv, _, ht, hu, hdiff⟩ := Exclusive.markBounds h
  have hp := groupedWeightedOrder hF hG hf hg
    (Exclusive.lower hv (by decide)) (Exclusive.lower ht (by decide))
    (Exclusive.lower hu (by decide)) gs hWeight
  let P := actualGroupedEvaluation (rationalTaylorCoeffHom K) gs (F ^ 2) (G ^ 2)
        (seriesR f g) (seriesS f g) (seriesT f g) (seriesU f g)
  change jetOrder (-18) (tripleSharedPsi F G f g P)
  unfold tripleSharedPsi
  rw [show f^19 * (g-f)^2 * F^6 * (F^2-1)^5 * G^4 * (G^2-1)^3 * P =
    f^19 * P * (g-f)^2 * Exclusive.roots F G by unfold Exclusive.roots; ring]
  exact jetOrder_mul (jetOrder_mul hp hdiff) (Exclusive.rootOrder hF hG hroot)

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.groupedWeightedOrder
#print axioms Conjectures.Erdos.P931.groupedPsiOrdinary
#print axioms Conjectures.Erdos.P931.groupedPsiExclusive
