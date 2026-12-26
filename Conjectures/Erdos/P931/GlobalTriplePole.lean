module
public import Conjectures.Erdos.P931.GlobalTriplePsi
public import Conjectures.Erdos.P931.SeriesThirdPoleWeights

@[expose] public section

/-! The genuine reciprocal coordinate and actual pole leading terms of
the same global auxiliary differential. No independent Laurent
variables or independent coefficient lists are introduced. -/
namespace Conjectures.Erdos.P931
open SeriesTaylorSemanticBridge
open scoped LaurentSeries
noncomputable section
variable {K : Type*} [Field K]

theorem infTripleCoeff [CharZero K] :
    (infRatAlg (K := K)).toRingHom.comp (globalTripleCoeff K) = rationalTaylorCoeffHom K := by
  apply RingHom.ext
  intro q
  change infRatAlg (algebraMap K (RatFunc K) (algebraMap ℚ K q)) =
    HahnSeries.C (algebraMap ℚ K q)
  rw [AlgHom.commutes, LaurentSeries.algebraMap_apply]

theorem inf_jetD (w h : RatFunc K) :
    infRatAlg (jetD w h) = seriesD (inverseJacobian * infRatAlg w) (infRatAlg h) :=
  infJetD w h

theorem inf_jetR (w z : RatFunc K) :
    infRatAlg (jetR w z) = seriesR (inverseJacobian * infRatAlg w) (inverseJacobian * infRatAlg z) :=
  infRatio w z

theorem inf_jetS (w z : RatFunc K) :
    infRatAlg (jetS w z) = seriesS (inverseJacobian * infRatAlg w) (inverseJacobian * infRatAlg z) := by
  rw [jetS, inf_jetD, inf_jetR, seriesS]

theorem inf_jetT (w z : RatFunc K) :
    infRatAlg (jetT w z) = seriesT (inverseJacobian * infRatAlg w) (inverseJacobian * infRatAlg z) := by
  rw [jetT, inf_jetD, inf_jetS, seriesT]

theorem inf_jetU (w z : RatFunc K) :
    infRatAlg (jetU w z) = seriesU (inverseJacobian * infRatAlg w) (inverseJacobian * infRatAlg z) := by
  simp only [jetU, map_sub, map_mul, map_pow, map_ofNat, inf_jetR, inf_jetS, inf_jetT, seriesU]

variable [CharZero K]

theorem infTripleP (gs : List JetThirdCore.JetGroup) (F G w z : RatFunc K) :
    infRatAlg (globalTripleP gs F G w z) =
      actualGroupedEvaluation (rationalTaylorCoeffHom K) gs
        ((infRatAlg F)^2) ((infRatAlg G)^2)
        (seriesR (inverseJacobian * infRatAlg w) (inverseJacobian * infRatAlg z))
        (seriesS (inverseJacobian * infRatAlg w) (inverseJacobian * infRatAlg z))
        (seriesT (inverseJacobian * infRatAlg w) (inverseJacobian * infRatAlg z))
        (seriesU (inverseJacobian * infRatAlg w) (inverseJacobian * infRatAlg z)) := by
  unfold globalTripleP
  rw [show infRatAlg (actualGroupedEvaluation (globalTripleCoeff K) gs
      (F ^ 2) (G ^ 2) (jetR w z) (jetS w z) (jetT w z) (jetU w z)) =
      actualGroupedEvaluation (infRatAlg.toRingHom.comp (globalTripleCoeff K))
        gs (infRatAlg (F ^ 2)) (infRatAlg (G ^ 2))
        (infRatAlg (jetR w z)) (infRatAlg (jetS w z))
        (infRatAlg (jetT w z)) (infRatAlg (jetU w z)) from
      map_actualGroupedEvaluation infRatAlg.toRingHom _ _ _ _ _ _ _ _]
  rw [infTripleCoeff, map_pow, map_pow, inf_jetR, inf_jetS, inf_jetT, inf_jetU]

/-- Genuine 21-fold tensor transformation of the one global expression. -/
theorem infTriplePsi (gs : List JetThirdCore.JetGroup) (F G w z : RatFunc K) :
    inverseJacobian^21 * infRatAlg (globalTriplePsi gs F G w z) =
      tripleSharedPsi (infRatAlg F) (infRatAlg G) (inverseJacobian * infRatAlg w)
        (inverseJacobian * infRatAlg z)
        (actualGroupedEvaluation (rationalTaylorCoeffHom K) gs
          ((infRatAlg F)^2) ((infRatAlg G)^2)
          (seriesR (inverseJacobian * infRatAlg w) (inverseJacobian * infRatAlg z))
          (seriesS (inverseJacobian * infRatAlg w) (inverseJacobian * infRatAlg z))
          (seriesT (inverseJacobian * infRatAlg w) (inverseJacobian * infRatAlg z))
          (seriesU (inverseJacobian * infRatAlg w) (inverseJacobian * infRatAlg z))) := by
  simp only [globalTriplePsi, map_mul, map_pow, map_sub, map_one, infTripleP, tripleSharedPsi]
  ring

theorem inverseMarkedLog [DecidableEq K] (F : RatFunc K) :
    inverseJacobian * infRatAlg (markedLogForm (tripleLabels K) F) =
      LaurentSeries.derivative K (infRatAlg F) / ((infRatAlg F)^3 - infRatAlg F) := by
  rw [tripleMarkedLogForm, infLogForm]

theorem localMarkedLog [DecidableEq K] (t : K) (F : RatFunc K) :
    localRatAlg t (markedLogForm (tripleLabels K) F) =
      LaurentSeries.derivative K (localRatAlg t F) / ((localRatAlg t F)^3 - localRatAlg t F) := by
  rw [tripleMarkedLogForm, map_div₀, map_sub, map_pow, localRatDerivative_commutes]

omit [CharZero K] in
/-- Actual pole of the shifted coordinate, with positive denominator
multiplicity. -/
theorem actualFinitePole [DecidableEq K] (F : InfinityPoleMap K) (t : K) (ht : t ∈ F.poles) :
    let m := (Polynomial.rootMultiplicity t F.map.denom : ℤ)
    0 < m ∧
      PoleLead (-m) ((localRatAlg t F.map).coeff (-m)) (localRatAlg t F.map) ∧
      (localRatAlg t F.map).coeff (-m) ≠ 0 := by
  dsimp only
  have hd := (Polynomial.mem_roots F.map.denom_ne_zero).mp (Multiset.mem_toFinset.mp ht)
  have hm := (Polynomial.rootMultiplicity_pos F.map.denom_ne_zero).mpr hd
  have hn := F.not_both_eval_zero t
  have hnum : Polynomial.rootMultiplicity t F.map.num = 0 := by
    by_contra hh
    have he := (Polynomial.rootMultiplicity_pos (RatFunc.num_ne_zero F.map_ne_zero)).mp (Nat.pos_of_ne_zero hh)
    exact hn he hd
  have ho : (localRatAlg t F.map).order = -(Polynomial.rootMultiplicity t F.map.denom : ℤ) := by
    rw [localRatAlg_eq, ratLocalSeries_order t F.map F.map_ne_zero, finiteOrder, hnum]
    norm_num
  refine ⟨by exact_mod_cast hm, ⟨jetOrder_of_order ho.ge, rfl⟩, ?_⟩
  rw [← ho]
  intro h
  have h0 := HahnSeries.coeff_order_eq_zero.mp h
  exact F.map_ne_zero ((localRatAlg t).injective (h0.trans (map_zero _).symm))

omit [CharZero K] in
/-- Actual infinity leading term, with positive pole order from the
normalized degrees. -/
theorem actualInfinityPole (F : InfinityPoleMap K) :
    let m := (F.map.num.natDegree : ℤ) - F.map.denom.natDegree
    0 < m ∧ PoleLead (-m) ((infRatAlg F.map).coeff (-m)) (infRatAlg F.map) ∧
      (infRatAlg F.map).coeff (-m) ≠ 0 := by
  dsimp only
  have hm := F.degree_lt
  have ho := infRatAlg_order F.map F.map_ne_zero
  unfold infinityOrder RatFunc.intDegree at ho
  have he : (infRatAlg F.map).order =
      -((F.map.num.natDegree : ℤ) - F.map.denom.natDegree) := by omega
  refine ⟨sub_pos.mpr (by exact_mod_cast hm), ⟨jetOrder_of_order he.ge,rfl⟩, ?_⟩
  rw [← he]
  intro h
  exact F.map_ne_zero (infRatAlg_injective ((HahnSeries.coeff_order_eq_zero.mp h).trans (map_zero _).symm))

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.infTriplePsi
#print axioms Conjectures.Erdos.P931.actualFinitePole
#print axioms Conjectures.Erdos.P931.actualInfinityPole
