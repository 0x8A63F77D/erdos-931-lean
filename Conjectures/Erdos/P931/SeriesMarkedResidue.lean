module
public import Conjectures.Erdos.P931.SeriesLocalDerivative

@[expose] public section

/-!
# Residue at an actual marked point, for any finite label set

Distinct labels are represented by a Finset. The root order is
the finiteOrder of the actual rational function minus the label.
The cofactor contributed by every other label is an order-zero unit.
Thus the residue is the multiplicity divided by the product of all
label differences, with no assumed logarithmic residue identities.
-/
namespace Conjectures.Erdos.P931
open Polynomial
open scoped LaurentSeries BigOperators
noncomputable section
variable {K : Type*} [Field K]

private theorem residue_jetOrder_mono {m n : ℤ} {f : LS K} (h : m ≤ n) (hf : jetOrder n f) :
    jetOrder m f := fun j hj => hf j (hj.trans_le h)

private theorem residue_jetOrder_add {n : ℤ} {f g : LS K} (hf : jetOrder n f) (hg : jetOrder n g) :
    jetOrder n (f + g) := by
  intro j hj
  simp only [HahnSeries.coeff_add', Pi.add_apply, hf j hj, hg j hj, add_zero]

private theorem residue_jetOrder_one : jetOrder 0 (1 : LS K) := by
  intro j hj
  simp [HahnSeries.coeff_one, ne_of_lt hj]

/-- Finite products of regular local factors. The constant term is
the product of the individual constant terms, even when some vanish. -/
theorem jetOrder_prod_zero {ι : Type*} (S : Finset ι) (f : ι → LS K)
    (h : ∀ i ∈ S, jetOrder 0 (f i)) :
    jetOrder 0 (∏ i ∈ S, f i) ∧
      (∏ i ∈ S, f i).coeff 0 = ∏ i ∈ S, (f i).coeff 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨residue_jetOrder_one, by simp [HahnSeries.coeff_one]⟩
  | @insert i S hi ih =>
    have hFi := h i (Finset.mem_insert_self _ _)
    have hS := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    refine ⟨?_, ?_⟩
    · simpa only [add_zero] using jetOrder_mul hFi hS.1
    · simpa only [add_zero, hS.2] using coeff_mul_at_bound hFi hS.1

theorem laurent_derivative_constant (a : K) :
    LaurentSeries.derivative K (seriesConstant a) = 0 := by
  ext j
  rw [coeff_derivative_laurent]
  by_cases h : j + 1 = 0
  · simp [h]
  · simp [seriesConstant, h]

/-- The expansion homomorphism takes actual rational constants to
constant Laurent series. -/
theorem localRatAlg_constant (a c : K) :
    localRatAlg a (algebraMap K (RatFunc K) c) = seriesConstant c := by
  rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  rfl

/-- The coefficient of the global marked differential dF/H(F). -/
def markedLogForm (S : Finset K) (F : RatFunc K) : RatFunc K :=
  rationalDerivative F / ∏ d ∈ S, (F - algebraMap K (RatFunc K) d)

/-- At an actual marked point in an arbitrary finite set of distinct
labels, dF/H(F) has simple pole and residue m/∏_{d≠c}(c−d).
Here m is the positive order of the actual F−c, not a guessed
multiplicity. The theorem applies to all block lengths. -/
theorem markedLogForm_residue [CharZero K] [DecidableEq K]
    (S : Finset K) (F : RatFunc K) (a c : K) (hc : c ∈ S)
    (hne : F - algebraMap K (RatFunc K) c ≠ 0)
    (hm : 0 < finiteOrder (F - algebraMap K (RatFunc K) c) a) :
    jetOrder (-1) (ratLocalSeries a (markedLogForm S F)) ∧
      (ratLocalSeries a (markedLogForm S F)).coeff (-1) =
        (finiteOrder (F - algebraMap K (RatFunc K) c) a : K) /
          ∏ d ∈ S.erase c, (c - d) := by
  let n := finiteOrder (F - algebraMap K (RatFunc K) c) a
  let U := localRatAlg a (F - algebraMap K (RatFunc K) c)
  let other (d : K) := localRatAlg a (F - algebraMap K (RatFunc K) d)
  let V := ∏ d ∈ S.erase c, other d
  have hn : 0 < n := hm
  have hU0 : U ≠ 0 := by
    intro h
    apply hne
    apply localRatAlg_injective a
    rw [map_zero]
    exact h
  have hUord : U.order = n := by
    change (localRatAlg a (F - algebraMap K (RatFunc K) c)).order = n
    rw [localRatAlg_eq]
    exact ratLocalSeries_order a _ hne
  have hU : jetOrder n U := jetOrder_of_order hUord.ge
  have hUn : U.coeff n ≠ 0 := by
    rw [← hUord]
    exact (HahnSeries.coeff_order_eq_zero.not).2 hU0
  have hUzero : U.coeff 0 = 0 := hU _ hn
  have hUregular : jetOrder 0 U := residue_jetOrder_mono hn.le hU
  have hother (d : K) : other d = U + seriesConstant (c - d) := by
    have he : F - algebraMap K (RatFunc K) d =
        (F - algebraMap K (RatFunc K) c) + algebraMap K (RatFunc K) (c - d) := by
      rw [map_sub]
      ring
    change localRatAlg a (F - algebraMap K (RatFunc K) d) = U + seriesConstant (c - d)
    rw [he, map_add, localRatAlg_constant]
  have hotherRegular (d : K) : jetOrder 0 (other d) := by
    rw [hother]
    exact residue_jetOrder_add hUregular (seriesConstant_order _)
  have hotherCoeff (d : K) : (other d).coeff 0 = c - d := by
    rw [hother]
    simp only [HahnSeries.coeff_add', Pi.add_apply, hUzero, seriesConstant_coeff, zero_add]
  have hprod := jetOrder_prod_zero (S.erase c) other (fun d _ => hotherRegular d)
  have hVregular : jetOrder 0 V := hprod.1
  have hVcoeff : V.coeff 0 = ∏ d ∈ S.erase c, (c - d) := by
    change (∏ d ∈ S.erase c, other d).coeff 0 = _
    rw [hprod.2]
    apply Finset.prod_congr rfl
    intro d _
    exact hotherCoeff d
  have hVnonzero : V.coeff 0 ≠ 0 := by
    rw [hVcoeff]
    apply Finset.prod_ne_zero_iff.mpr
    intro d hd
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hd).1.symm
  have hlog := logarithmicDerivative_root hn hU hUn
  have hlognz : (LaurentSeries.derivative K U / U).coeff (-1) ≠ 0 := by
    rw [hlog.2]
    exact_mod_cast (ne_of_gt hn)
  have hres := coeff_div_at_bound hlog.1 hVregular hlognz hVnonzero
  rw [sub_zero, hlog.2, hVcoeff] at hres
  have hdU : LaurentSeries.derivative K U = LaurentSeries.derivative K (localRatAlg a F) := by
    change LaurentSeries.derivative K (localRatAlg a (F - algebraMap K (RatFunc K) c)) = _
    rw [map_sub, localRatAlg_constant, map_sub, laurent_derivative_constant, sub_zero]
  have hform : localRatAlg a (markedLogForm S F) =
      (LaurentSeries.derivative K U / U) / V := by
    rw [markedLogForm, map_div₀ (localRatAlg a), localRatDerivative_commutes, map_prod (localRatAlg a),
      ← Finset.mul_prod_erase S (fun d => localRatAlg a (F - algebraMap K (RatFunc K) d)) hc,
      ← hdU]
    change LaurentSeries.derivative K U / (U * V) = _
    rw [div_mul_eq_div_div]
  rw [← localRatAlg_eq, hform]
  exact hres

/-- A finite fiber of the actual reduced rational map supplies the
exact root order used by the residue theorem. No new local-order
assumption is needed for a point in the fiberSet. -/
theorem fiber_finiteOrder [DecidableEq K] (F : InfinityPoleMap K) (a c : K)
    (ha : a ∈ F.fiberSet c) :
    F.map - algebraMap K (RatFunc K) c ≠ 0 ∧
      finiteOrder (F.map - algebraMap K (RatFunc K) c) a =
        (rootMultiplicity a (F.fiberPoly c) : ℤ) := by
  have hq := RatFunc.algebraMap_ne_zero F.map.denom_ne_zero
  have hfrac : F.map - algebraMap K (RatFunc K) c =
      algebraMap K[X] (RatFunc K) (F.fiberPoly c) /
        algebraMap K[X] (RatFunc K) F.map.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom F.map]
    rw [InfinityPoleMap.fiberPoly, map_sub, map_mul, sub_div,
      mul_div_cancel_right₀ _ hq, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  have hne : F.map - algebraMap K (RatFunc K) c ≠ 0 := by
    rw [hfrac]
    exact div_ne_zero (RatFunc.algebraMap_ne_zero (F.fiberPoly_ne_zero c)) hq
  have he : (F.fiberPoly c).eval a = 0 :=
    (mem_roots (F.fiberPoly_ne_zero c)).mp (Multiset.mem_toFinset.mp ha)
  have hd := F.fiber_eval_denom_ne_zero c a he
  have hm := finiteOrder_of_fraction a _ (F.fiberPoly_ne_zero c) F.map.denom_ne_zero hne hfrac
  rw [rootMultiplicity_eq_zero (show ¬ F.map.denom.IsRoot a from hd)] at hm
  exact ⟨hne, by simpa using hm⟩

/-- Actual normalized maps: the residue uses the actual positive
fiber multiplicity counted by RationalMapRamification. -/
theorem markedLogForm_residue_of_fiber [CharZero K] [DecidableEq K]
    (S : Finset K) (F : InfinityPoleMap K) (a c : K) (hc : c ∈ S)
    (ha : a ∈ F.fiberSet c) :
    jetOrder (-1) (ratLocalSeries a (markedLogForm S F.map)) ∧
      (ratLocalSeries a (markedLogForm S F.map)).coeff (-1) =
        (rootMultiplicity a (F.fiberPoly c) : K) / ∏ d ∈ S.erase c, (c - d) := by
  have hb := fiber_finiteOrder F a c ha
  have hm : 0 < rootMultiplicity a (F.fiberPoly c) :=
    (rootMultiplicity_pos (F.fiberPoly_ne_zero c)).mpr
      ((mem_roots (F.fiberPoly_ne_zero c)).mp (Multiset.mem_toFinset.mp ha))
  have hn : 0 < finiteOrder (F.map - algebraMap K (RatFunc K) c) a := by
    rw [hb.2]
    exact_mod_cast hm
  have h := markedLogForm_residue S F.map a c hc hb.1 hn
  rw [hb.2, Int.cast_natCast] at h
  exact h

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.jetOrder_prod_zero
#print axioms Conjectures.Erdos.P931.markedLogForm_residue
#print axioms Conjectures.Erdos.P931.fiber_finiteOrder
#print axioms Conjectures.Erdos.P931.markedLogForm_residue_of_fiber

