module
public import Conjectures.Erdos.P931.SeriesMarkedResidue
public import Conjectures.Erdos.P931.SeriesSharedPsiOrder
public import Conjectures.Erdos.P931.SeriesExclusiveOrders

@[expose] public section

/-!
# Actual finite point classification for the integrated map proof

These lemmas convert the actual finite pole and fiber sets of a
normalized RatFunc into the local regularity/residue inputs used
by the shared- and exclusive-point estimates. They are not
additional pointwise hypotheses.
-/
namespace Conjectures.Erdos.P931
open Polynomial
open scoped LaurentSeries BigOperators
noncomputable section
variable {K : Type*} [Field K]

namespace InfinityPoleMap
variable (F : InfinityPoleMap K)

theorem map_ne_zero : F.map ≠ 0 := by
  intro h
  have he := F.degree_lt
  rw [h, RatFunc.num_zero, natDegree_zero] at he
  omega

theorem finitePoleAbsent [DecidableEq K] (a : K) (ha : a ∉ F.poles) :
    rootMultiplicity a F.map.denom = 0 := by
  rw [← count_roots]
  exact Multiset.count_eq_zero_of_notMem (fun h => ha (Multiset.mem_toFinset.mpr h))

theorem actualMapRegular [DecidableEq K] (a : K) (ha : a ∉ F.poles) :
    jetOrder 0 (localRatAlg a F.map) := by
  rw [localRatAlg_eq]
  apply jetOrder_ratLocalSeries_of_finiteOrder a _ F.map_ne_zero
  rw [finiteOrder, F.finitePoleAbsent a ha, Nat.cast_zero, sub_zero]
  exact Int.natCast_nonneg _

theorem subLabel_fraction (c : K) :
    F.map - algebraMap K (RatFunc K) c =
      algebraMap K[X] (RatFunc K) (F.fiberPoly c) /
        algebraMap K[X] (RatFunc K) F.map.denom := by
  have hq := RatFunc.algebraMap_ne_zero F.map.denom_ne_zero
  conv_lhs => rw [← RatFunc.num_div_denom F.map]
  rw [InfinityPoleMap.fiberPoly, map_sub, map_mul, sub_div,
    mul_div_cancel_right₀ _ hq, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]

theorem subLabel_ne_zero (c : K) : F.map - algebraMap K (RatFunc K) c ≠ 0 := by
  rw [F.subLabel_fraction]
  exact div_ne_zero (RatFunc.algebraMap_ne_zero (F.fiberPoly_ne_zero c))
    (RatFunc.algebraMap_ne_zero F.map.denom_ne_zero)

theorem subLabel_order_off_poles [DecidableEq K] (a c : K) (ha : a ∉ F.poles) :
    finiteOrder (F.map - algebraMap K (RatFunc K) c) a =
      (rootMultiplicity a (F.fiberPoly c) : ℤ) := by
  rw [finiteOrder_of_fraction a _ (F.fiberPoly_ne_zero c) F.map.denom_ne_zero
    (F.subLabel_ne_zero c) (F.subLabel_fraction c), F.finitePoleAbsent a ha, Nat.cast_zero, sub_zero]

theorem localLabel_shift (a c : K) :
    localRatAlg a (F.map - algebraMap K (RatFunc K) c) =
      localRatAlg a F.map - seriesConstant c := by
  rw [map_sub, localRatAlg_constant]

/-- A point of the actual finite fiber gives the exact normalized
root order, and hence a Laurent bound on the actual shifted map. -/
theorem localRootOrder [DecidableEq K] (a c : K) (ha : a ∈ F.fiberSet c) :
    0 < rootMultiplicity a (F.fiberPoly c) ∧
      jetOrder (rootMultiplicity a (F.fiberPoly c) : ℤ)
        (localRatAlg a F.map - seriesConstant c) := by
  have h := fiber_finiteOrder F a c ha
  have hp := (rootMultiplicity_pos (F.fiberPoly_ne_zero c)).mpr
    ((mem_roots (F.fiberPoly_ne_zero c)).mp (Multiset.mem_toFinset.mp ha))
  refine ⟨hp, ?_⟩
  rw [← F.localLabel_shift a c, localRatAlg_eq]
  exact jetOrder_ratLocalSeries_of_finiteOrder a _ h.1 h.2.ge

/-- Off a finite fiber and off the poles, the shifted map is a
regular unit in the actual Laurent coordinate. -/
theorem localLabel_unit [DecidableEq K] (a c : K) (hp : a ∉ F.poles) (hc : a ∉ F.fiberSet c) :
    jetOrder 0 (localRatAlg a (F.map - algebraMap K (RatFunc K) c)) ∧
      (localRatAlg a (F.map - algebraMap K (RatFunc K) c)).coeff 0 ≠ 0 := by
  have hmult : rootMultiplicity a (F.fiberPoly c) = 0 := by
    rw [← count_roots]
    exact Multiset.count_eq_zero_of_notMem (fun h => hc (Multiset.mem_toFinset.mpr h))
  have he := F.subLabel_order_off_poles a c hp
  rw [hmult, Nat.cast_zero] at he
  have hne : localRatAlg a (F.map - algebraMap K (RatFunc K) c) ≠ 0 := by
    intro h
    apply F.subLabel_ne_zero c
    apply localRatAlg_injective a
    rw [map_zero]
    exact h
  have horder : (localRatAlg a (F.map - algebraMap K (RatFunc K) c)).order = 0 := by
    rw [localRatAlg_eq, ratLocalSeries_order _ _ (F.subLabel_ne_zero c), he]
  exact ⟨jetOrder_of_order horder.ge, by
    rw [← horder]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hne⟩

theorem localMarkedLogRegular [DecidableEq K] (S : Finset K) (a : K)
    (hp : a ∉ F.poles) (hm : a ∉ F.marks S) :
    jetOrder 0 (localRatAlg a (markedLogForm S F.map)) := by
  let w (c : K) := localRatAlg a (F.map - algebraMap K (RatFunc K) c)
  let V := ∏ c ∈ S, w c
  have hunit (c : K) (hc : c ∈ S) : jetOrder 0 (w c) ∧ (w c).coeff 0 ≠ 0 :=
    F.localLabel_unit a c hp (fun h => hm (Finset.mem_biUnion.mpr ⟨c, hc, h⟩))
  have hprod := jetOrder_prod_zero S w (fun c hc => (hunit c hc).1)
  have hv : jetOrder 0 V := hprod.1
  have hVcoeff : V.coeff 0 ≠ 0 := by
    change (∏ c ∈ S, w c).coeff 0 ≠ 0
    rw [hprod.2]
    exact Finset.prod_ne_zero_iff.mpr (fun c hc => (hunit c hc).2)
  have hV0 := HahnSeries.ne_zero_of_coeff_ne_zero hVcoeff
  have hVord := exactOrder_of_coeff hv hVcoeff
  have hd := Exclusive.regularD (F.actualMapRegular a hp)
  rw [markedLogForm, map_div₀ (localRatAlg a), localRatDerivative_commutes, map_prod (localRatAlg a)]
  change jetOrder 0 (LaurentSeries.derivative K (localRatAlg a F.map) / V)
  by_cases hD : LaurentSeries.derivative K (localRatAlg a F.map) = 0
  · rw [hD, zero_div]
    exact jetOrder_zero _
  · apply jetOrder_of_order
    rw [order_div_exact hD hV0, hVord, sub_zero]
    exact order_of_jetOrder hd hD

variable [CharZero K]

/-- The residue in the coefficient field used by actual shared jets. -/
def labelResidue [DecidableEq K] (S : Finset K) (a c : K) : K :=
  (rootMultiplicity a (F.fiberPoly c) : K) / ∏ d ∈ S.erase c, (c - d)

theorem localMarkedLogPole [DecidableEq K] (S : Finset K) (a c : K) (hc : c ∈ S)
    (ha : a ∈ F.fiberSet c) :
    jetOrder (-1) (localRatAlg a (markedLogForm S F.map)) ∧
      (localRatAlg a (markedLogForm S F.map)).coeff (-1) = F.labelResidue S a c ∧
      F.labelResidue S a c ≠ 0 := by
  have h := markedLogForm_residue_of_fiber S F a c hc ha
  rw [← localRatAlg_eq] at h
  refine ⟨h.1, h.2, ?_⟩
  unfold labelResidue
  have hm := (F.localRootOrder a c ha).1
  apply div_ne_zero
  · exact_mod_cast (ne_of_gt hm)
  · exact Finset.prod_ne_zero_iff.mpr (fun d hd =>
      sub_ne_zero.mpr (Finset.mem_erase.mp hd).1.symm)

end InfinityPoleMap
end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.InfinityPoleMap.actualMapRegular
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.localRootOrder
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.localMarkedLogRegular
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.localMarkedLogPole
