module
public import Erdos931.Geometry.Projective.ProjectiveTransportSets
public import Erdos931.Foundations.P931OrderedDegree

/-! The actual upstream normalisation supplies the exact existing
downstream projective pole and mark interface, including local slope. -/
public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport
open scoped Polynomial
local notation "Xr" => (RatFunc.X : RatFunc K)

theorem pOrder_eq_actual_order (P : Place (RatFunc K)) (f : RatFunc K) (hf : f ≠ 0) :
    pOrder (P.value Xr) f = P.ord f := by
  cases h : P.value Xr with
  | none => rw [pOrder,infinityOrder,RatFunc.intDegree,ratFunc_ord_infty P h f hf]; ring
  | some b => rw [pOrder,finiteOrder,ratFunc_ord_finite P b h f hf]

variable [DecidableEq K]

theorem downstream_poles_eq_actual (f : RatFunc K) (hf : Nonconstant f) :
    (↑(pPoles f) : Set (Option K)) = {z | rationalPoleAt f z} := by
  ext z
  obtain ⟨P,hP⟩ := ratFunc_projective_place_bijective.2 z
  change P.value Xr = z at hP
  rw [← hP]
  change P.value Xr ∈ pPoles f ↔ rationalPoleAt f (P.value Xr)
  rw [mem_pPoles f hf.ne_zero,pOrder_eq_actual_order P f hf.ne_zero,rationalPoleAt_iff_ord_neg P f]

@[expose] def originalBlockLabels (k : ℕ) : Finset K :=
  (Finset.range k).image (fun a : ℕ => -(a : K))

theorem originalBlockLabels_card (k : ℕ) : (originalBlockLabels k).card = k := by
  rw [originalBlockLabels, Finset.card_image_of_injective _ (fun a b h => Nat.cast_injective (neg_injective h)),Finset.card_range]

theorem downstream_marks_eq_actual (f : RatFunc K) (hf : Nonconstant f) (k : ℕ) :
    (↑(pMarks f (originalBlockLabels k)) : Set (Option K)) = actualMarkedSet f k := by
  let : FunctionFieldTheory := functionFieldTheory
  ext z
  obtain ⟨P,hP⟩ := ratFunc_projective_place_bijective.2 z
  change P.value Xr = z at hP
  rw [← hP]
  change P.value Xr ∈ pMarks f (originalBlockLabels k) ↔ P.value Xr ∈ actualMarkedSet f k
  have hv (c : K) :
      0 < pOrder (P.value Xr) (f-RatFunc.C c) ↔ rationalValueAt f (P.value Xr) c := by
    have hne : f-RatFunc.C c ≠ 0 := sub_ne_zero.mpr (hf.ne c)
    rw [pOrder_eq_actual_order P _ hne,rationalValueAt_iff_place_value P f c,
      P.value_eq_iff_van,P.van_iff (sub_ne_zero.mpr (hf.ne c))]
    rfl
  rw [mem_pMarks f (fun c => hf.ne c)]
  constructor
  · rintro ⟨c,hc,ho⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    exact ⟨a,Finset.mem_range.mp ha,(hv _).mp ho⟩
  · rintro ⟨a,ha,hv'⟩
    exact ⟨-(a:K),Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr ha,rfl⟩,(hv _).mpr hv'⟩

omit [DecidableEq K] in
theorem downstream_degree_eq_actual (f : RatFunc K) (hf : Nonconstant f) :
    pDegree f = (fdeg f : ℤ) := by
  rw [ratFunc_degree_eq_num_denom f hf]
  unfold pDegree
  exact_mod_cast (rfl : max f.num.natDegree f.denom.natDegree = _)

theorem downstream_common_pole_ratio (f : Fin 2 → RatFunc K)
    (hf : ∀ i, Nonconstant (f i))
    (hcommon : pPoles (f 0) = pPoles (f 1))
    (huni : ∀ i, ∀ P Q : Place (RatFunc K), P.ord (f i) < 0 →
      Q.ord (f i) < 0 → P.ord (f i) = Q.ord (f i))
    (z : Option K) (hz : z ∈ pPoles (f 0)) :
    (polePart z (f 1) : ℚ)/(polePart z (f 0) : ℚ) =
      (pDegree (f 1) : ℚ)/(pDegree (f 0) : ℚ) := by
  obtain ⟨P,hP⟩ := ratFunc_projective_place_bijective.2 z
  change P.value Xr = z at hP
  have ht0 : P.ord (f 0) < 0 := by
    have h := (mem_pPoles (f 0) (hf 0).ne_zero z).mp hz
    rw [← hP,pOrder_eq_actual_order P _ (hf 0).ne_zero] at h
    exact h
  have ht1 : P.ord (f 1) < 0 := by
    have h := (mem_pPoles (f 1) (hf 1).ne_zero z).mp (hcommon ▸ hz)
    rw [← hP,pOrder_eq_actual_order P _ (hf 1).ne_zero] at h
    exact h
  have hpart (i : Fin 2) (h : P.ord (f i) < 0) :
      polePart z (f i) = -P.ord (f i) := by
    rw [← hP,polePart,pOrder_eq_actual_order P _ (hf i).ne_zero,max_eq_right (by omega)]
  have d0 := actual_uniform_pole_degree (f 0) (huni 0) P ht0
  have d1 := actual_uniform_pole_degree (f 1) (huni 1) P ht1
  rw [← downstream_poles_eq_actual (f 0) (hf 0),Set.ncard_coe_finset] at d0
  rw [← downstream_poles_eq_actual (f 1) (hf 1),Set.ncard_coe_finset,← hcommon] at d1
  rw [← downstream_degree_eq_actual _ (hf 0)] at d0
  rw [← downstream_degree_eq_actual _ (hf 1)] at d1
  rw [hpart 0 ht0,hpart 1 ht1,d0,d1]
  have hcard : ((pPoles (f 0)).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨z,hz⟩).ne'
  have hm : ((-P.ord (f 0) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (show -P.ord (f 0) ≠ 0 by omega)
  push_cast
  field_simp

open P931.UpstreamRadical in
theorem infinite_ordered_shared_block_downstream_interface
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x ∧ x 0 ≤ x 1) :
    ∃ f : Fin 2 → RatFunc K,
      (∀ i c, f i ≠ RatFunc.C c) ∧ IntermediateField.adjoin K (Set.range f) = ⊤ ∧
      pPoles (f 0) = pPoles (f 1) ∧
      ((pPoles (f 0)).card +
        ((pMarks (f 0) (originalBlockLabels (k 0)) \ pMarks (f 1) (originalBlockLabels (k 1))) ∪
         (pMarks (f 1) (originalBlockLabels (k 1)) \ pMarks (f 0) (originalBlockLabels (k 0)))).card ≤ 2) ∧
      0 < pDegree (f 0) ∧ pDegree (f 0) ≤ pDegree (f 1) ∧
      (∀ z ∈ pPoles (f 0), (polePart z (f 1) : ℚ)/(polePart z (f 0) : ℚ) =
        (pDegree (f 1) : ℚ)/(pDegree (f 0) : ℚ)) := by
  obtain ⟨f,p,q,a,x,hf,hgen,hcoef,hx,hvalue,hpoles,hmark,hdegree⟩ :=
    infinite_ordered_shared_block_actual_normalization k hk S hS hgood
  have hcommon : pPoles (f 0) = pPoles (f 1) := by
    apply Finset.coe_injective
    rw [downstream_poles_eq_actual _ (hf 0),downstream_poles_eq_actual _ (hf 1)]
    rcases hpoles with ⟨_,h,_⟩|⟨_,_,_,_,_,h,_⟩
    · exact (h 0).trans (h 1).symm
    · exact (h 0).trans (h 1).symm
  refine ⟨f,fun i c => (hf i).ne c,hgen,hcommon,?_,pDegree_pos _ (fun c => (hf 0).ne c),?_,?_⟩
  · dsimp only at hmark
    have h := hmark.2
    rw [← downstream_poles_eq_actual _ (hf 0),Set.ncard_coe_finset,
      ← downstream_marks_eq_actual _ (hf 0),← downstream_marks_eq_actual _ (hf 1),
      ← Finset.coe_sdiff,← Finset.coe_sdiff,← Finset.coe_union,Set.ncard_coe_finset] at h
    exact h
  · rw [downstream_degree_eq_actual _ (hf 0),downstream_degree_eq_actual _ (hf 1)]
    exact_mod_cast hdegree
  · apply downstream_common_pole_ratio f hf hcommon
    intro i
    apply actual_poles_uniform (f i) (hf i)
    rcases hpoles with ⟨z,h,_⟩|⟨b,c,hbc,_,_,h,hm⟩
    · exact Or.inl ⟨z,h i⟩
    · exact Or.inr ⟨b,c,hbc,h i,(hm i).2⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.pOrder_eq_actual_order
#print axioms P931.UpstreamCurve.downstream_poles_eq_actual
#print axioms P931.UpstreamCurve.originalBlockLabels_card
#print axioms P931.UpstreamCurve.downstream_marks_eq_actual
#print axioms P931.UpstreamCurve.downstream_degree_eq_actual
#print axioms P931.UpstreamCurve.downstream_common_pole_ratio
#print axioms P931.UpstreamCurve.infinite_ordered_shared_block_downstream_interface
