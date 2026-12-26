module
public import Erdos931.Foundations.P931ParameterGeneration

/-! Reuse the existing actual projective change of parameter and
Wronskian-degree window to remove arithmetic assumptions from the
downstream InfinityPoleMap entry point. -/
public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.TripleProjective
open scoped Polynomial

variable [DecidableEq K]

omit [DecidableEq K] in
theorem finiteLift_card (s : Finset K) : (finiteLift s).card = s.card := by
  simp [finiteLift]

theorem infinityMap_pPoles_card (F : InfinityPoleMap K) :
    (pPoles F.map).card = F.b := by
  rw [infinityMap_pPoles, Finset.card_insert_of_notMem (none_not_mem_lift _), finiteLift_card]
  rfl

omit [DecidableEq K] in
theorem infinityMap_pDegree (F : InfinityPoleMap K) : pDegree F.map = (F.M : ℤ) := by
  unfold pDegree InfinityPoleMap.M
  exact max_eq_left (by exact_mod_cast F.degree_lt.le)

theorem infinity_mark_difference_card (F G : InfinityPoleMap K) (S T : Finset K) :
    ((pMarks F.map S \ pMarks G.map T) ∪ (pMarks G.map T \ pMarks F.map S)).card =
      (F.marks S \ G.marks T).card + (G.marks T \ F.marks S).card := by
  rw [infinityMap_pMarks,infinityMap_pMarks]
  unfold finiteLift
  rw [← Finset.map_sdiff,← Finset.map_sdiff,← Finset.map_union,Finset.card_map]
  exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun a ha hb =>
    (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1))

theorem normalized_infinity_from_projective
    (f : Fin 2 → RatFunc K) (k : Fin 2 → ℕ)
    (hf : ∀ i c, f i ≠ RatFunc.C c)
    (hgen : IntermediateField.adjoin K (Set.range f) = ⊤)
    (hP : pPoles (f 0) = pPoles (f 1))
    (hE : (pPoles (f 0)).card +
        ((pMarks (f 0) (originalBlockLabels (k 0)) \ pMarks (f 1) (originalBlockLabels (k 1))) ∪
         (pMarks (f 1) (originalBlockLabels (k 1)) \ pMarks (f 0) (originalBlockLabels (k 0)))).card ≤ 2)
    (hM : pDegree (f 0) ≤ pDegree (f 1))
    (hr : ∀ z ∈ pPoles (f 0), (polePart z (f 1) : ℚ)/(polePart z (f 0) : ℚ) =
      (pDegree (f 1) : ℚ)/(pDegree (f 0) : ℚ)) :
    ∃ F G : InfinityPoleMap K,
      IntermediateField.adjoin K (Set.range (fun i : Fin 2 => if i = 0 then F.map else G.map)) = ⊤ ∧
      F.poles = G.poles ∧ F.b ≤ 2 ∧
      (((F.marks (originalBlockLabels (k 0)) \ G.marks (originalBlockLabels (k 1))).card : ℤ) +
        ((G.marks (originalBlockLabels (k 1)) \ F.marks (originalBlockLabels (k 0))).card : ℤ)) ≤ 2-(F.b : ℤ) ∧
      F.M ≤ G.M ∧
      (∀ z ∈ F.poles, (Polynomial.rootMultiplicity z G.map.denom : ℚ)/
        (Polynomial.rootMultiplicity z F.map.denom : ℚ) = (G.M : ℚ)/F.M) ∧
      (((G.M-G.Q : ℕ) : ℚ)/((F.M-F.Q : ℕ) : ℚ) = (G.M : ℚ)/F.M) ∧
      (((k 0 : ℤ)-1)*F.M ≤ (k 1 : ℤ)*G.M ∧
        ((k 1 : ℤ)-1)*G.M ≤ (k 0 : ℤ)*F.M) := by
  obtain ⟨base,hbase⟩ := pPoles_nonempty (f 0) (hf 0)
  let e := pointChange base
  let g := fun i => parameterChange base (f i)
  have hn (i : Fin 2) : f i ≠ 0 := by simpa only [map_zero] using hf i 0
  have hp (i : Fin 2) : (pPoles (g i)).map e.toEmbedding = pPoles (f i) :=
    pPoles_change base (hn i)
  have hm (i : Fin 2) : (pMarks (g i) (originalBlockLabels (k i))).map e.toEmbedding =
      pMarks (f i) (originalBlockLabels (k i)) := pMarks_change base (hf i) _
  have hg (i : Fin 2) : pOrder none (g i) < 0 := by
    change pOrder none (parameterChange base (f i)) < 0
    rw [parameterChange_order base none (hn i),pointChange_infinity]
    apply (mem_pPoles (f i) (hn i) base).mp
    fin_cases i
    · exact hbase
    · exact hP ▸ hbase
  let F : InfinityPoleMap K := infinityMap (g 0) (hg 0)
  let G : InfinityPoleMap K := infinityMap (g 1) (hg 1)
  have hp' : pPoles F.map = pPoles G.map :=
    (Finset.map_injective e.toEmbedding) ((hp 0).trans (hP.trans (hp 1).symm))
  have hP' : F.poles = G.poles := by
    ext z
    have H := congrArg (fun t : Finset (Option K) => some z ∈ t) hp'
    rw [infinityMap_pPoles,infinityMap_pPoles] at H
    simpa using H
  have hMc : (F.M : ℤ) = pDegree (f 0) := by
    rw [← infinityMap_pDegree F]
    exact pDegree_change base (hn 0)
  have hDc : (G.M : ℤ) = pDegree (f 1) := by
    rw [← infinityMap_pDegree G]
    exact pDegree_change base (hn 1)
  have hB : (pPoles (f 0)).card = F.b := by
    rw [← hp 0,Finset.card_map]
    exact infinityMap_pPoles_card F
  rw [hB,← hm 0,← hm 1,← Finset.map_sdiff,← Finset.map_sdiff,
    ← Finset.map_union,Finset.card_map] at hE
  change F.b + ((pMarks F.map (originalBlockLabels (k 0)) \ pMarks G.map (originalBlockLabels (k 1))) ∪
      (pMarks G.map (originalBlockLabels (k 1)) \ pMarks F.map (originalBlockLabels (k 0)))).card ≤ 2 at hE
  rw [infinity_mark_difference_card F G] at hE
  have hE' : (((F.marks (originalBlockLabels (k 0)) \ G.marks (originalBlockLabels (k 1))).card : ℤ) +
        ((G.marks (originalBlockLabels (k 1)) \ F.marks (originalBlockLabels (k 0))).card : ℤ)) ≤ 2-(F.b : ℤ) := by
    omega
  have hratio (z : Option K) (hz : z ∈ pPoles F.map) :
      (polePart z G.map : ℚ)/(polePart z F.map : ℚ) = (G.M : ℚ)/F.M := by
    have h := hr (e z) (by rw [← hp 0]; exact Finset.mem_map.mpr ⟨z,hz,rfl⟩)
    change ((polePart z (parameterChange base (f 1)) : ℤ) : ℚ)/
      ((polePart z (parameterChange base (f 0)) : ℤ) : ℚ) = _
    rw [polePart_change base z (hn 1),polePart_change base z (hn 0)]
    rw [← hMc,← hDc] at h
    simpa only [Int.cast_natCast] using h
  have hgen' : IntermediateField.adjoin K
      (Set.range (fun i : Fin 2 => if i = 0 then F.map else G.map)) = ⊤ := by
    have he : (fun i : Fin 2 => if i = 0 then F.map else G.map) = g := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact parameterChange_generates base f hgen
  refine ⟨F,G,hgen',hP',by omega,hE',?_,?_,?_,?_⟩
  · rw [← hMc,← hDc] at hM
    exact_mod_cast hM
  · intro z hz
    have h := hratio (some z) (by rw [infinityMap_pPoles]; simp [hz])
    rw [infinityMap_polePart_finite F z hz,
      infinityMap_polePart_finite G z (hP' ▸ hz)] at h
    simpa only [Int.cast_natCast] using h
  · have h := hratio none (by simp [infinityMap_pPoles])
    rw [infinityMap_polePart_infty F,infinityMap_polePart_infty G] at h
    have hF : F.Q ≤ F.M := F.degree_lt.le
    have hG : G.Q ≤ G.M := G.degree_lt.le
    change (((G.M : ℤ)-G.Q : ℤ) : ℚ) / (((F.M : ℤ)-F.Q : ℤ) : ℚ) = _ at h
    rw [← Int.ofNat_sub hG,← Int.ofNat_sub hF] at h
    simpa only [Int.cast_natCast] using h
  · have H := mapDegreeWindow F G (originalBlockLabels (k 0)) (originalBlockLabels (k 1)) hP' hE'
    rw [originalBlockLabels_card,originalBlockLabels_card] at H
    exact H

open P931.UpstreamRadical in
theorem infinite_integer_pairs_actual_degree_window
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x ∧ x 0 ≤ x 1) :
    ∃ F G : InfinityPoleMap K,
      IntermediateField.adjoin K (Set.range (fun i : Fin 2 => if i = 0 then F.map else G.map)) = ⊤ ∧
      F.poles = G.poles ∧ F.b ≤ 2 ∧
      (((F.marks (originalBlockLabels (k 0)) \ G.marks (originalBlockLabels (k 1))).card : ℤ) +
        ((G.marks (originalBlockLabels (k 1)) \ F.marks (originalBlockLabels (k 0))).card : ℤ)) ≤ 2-(F.b : ℤ) ∧
      F.M ≤ G.M ∧
      (∀ z ∈ F.poles, (Polynomial.rootMultiplicity z G.map.denom : ℚ)/
        (Polynomial.rootMultiplicity z F.map.denom : ℚ) = (G.M : ℚ)/F.M) ∧
      (((G.M-G.Q : ℕ) : ℚ)/((F.M-F.Q : ℕ) : ℚ) = (G.M : ℚ)/F.M) ∧
      (((k 0 : ℤ)-1)*F.M ≤ (k 1 : ℤ)*G.M ∧
        ((k 1 : ℤ)-1)*G.M ≤ (k 0 : ℤ)*F.M) := by
  obtain ⟨f,hf,hgen,hP,hE,_,hM,hr⟩ := infinite_ordered_shared_block_downstream_interface k hk S hS hgood
  exact normalized_infinity_from_projective f k hf hgen hP hE hM hr

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.normalized_infinity_from_projective

#print axioms P931.UpstreamCurve.infinite_integer_pairs_actual_degree_window
