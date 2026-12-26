module
public import Erdos931.Triple.GlobalTriplePsi
public import Erdos931.Foundations.SeriesGroupedBounds
public import Erdos931.Geometry.Projective.DifferentialPoleClosure
public import Erdos931.Geometry.Projective.SeriesPoleLeading

@[expose] public section

/-!
# Assembling the actual finite points and divisor closure

The sole additional proof inputs in the closing lemmas are the explicit
finite source coefficient certificate, derivative-weight bound, and
leading Laurent certificate at the actual pole(s). The finite regular
and exceptional bounds are consequences of the normalized rational-map
hypotheses and of the checked local lemmas, not assumptions.
-/
namespace Conjectures.Erdos.P931
open SeriesTaylorSemanticBridge
open scoped LaurentSeries BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def tripleAux (gs : List JetThirdCore.JetGroup) (F G : InfinityPoleMap K) : RatFunc K :=
  globalTriplePsi gs F.map G.map (markedLogForm (tripleLabels K) F.map)
    (markedLogForm (tripleLabels K) G.map)

def tripleExclusiveMarks (F G : InfinityPoleMap K) : Finset K :=
  (F.marks (tripleLabels K) \ G.marks (tripleLabels K)) ∪
    (G.marks (tripleLabels K) \ F.marks (tripleLabels K))

omit [CharZero K] in
/-- A true triple fiber has either a central root or an outer
squared root. -/
theorem markedTripleRoot (F : InfinityPoleMap K) (t c : K)
    (hc : c ∈ tripleLabels K) (ht : t ∈ F.fiberSet c) :
    jetOrder 1 (localRatAlg t F.map) ∨
      jetOrder 1 ((localRatAlg t F.map) ^ 2 - 1) := by
  have h := F.localRootOrder t c ht
  have hf : jetOrder 1 (localRatAlg t F.map - seriesConstant c) :=
    tripleJetOrder_mono (by exact_mod_cast (Nat.succ_le_of_lt h.1)) h.2
  rcases tripleLabels_cases hc with rfl | rfl | rfl
  · right
    have hh := jetOrder_squareLabel (localRatAlg t F.map) (-1 : K) 1
      (by decide) (by norm_num) (by decide : (0 : ℤ) ≤ 1) hf
    norm_num [seriesConstant_eq_C] at hh
    exact hh
  · left
    have hz : seriesConstant (0 : K) = 0 := by rw [seriesConstant_eq_C, map_zero]
    simpa only [hz, sub_zero] using hf
  · right
    have hh := jetOrder_squareLabel (localRatAlg t F.map) (1 : K) 1
      (by decide) (by norm_num) (by decide : (0 : ℤ) ≤ 1) hf
    norm_num [seriesConstant_eq_C] at hh
    exact hh

/-- Actual ordinary points: no label or pole in either map. -/
theorem tripleAux_ordinary (gs : List JetThirdCore.JetGroup) (hw : tripleWeightsOK gs)
    (F G : InfinityPoleMap K) (t : K) (hP : F.poles = G.poles)
    (hp : t ∉ F.poles) (hF : t ∉ F.marks (tripleLabels K)) (hG : t ∉ G.marks (tripleLabels K)) :
    jetOrder 0 (localRatAlg t (tripleAux gs F G)) := by
  have hpG : t ∉ G.poles := hP ▸ hp
  have h := groupedPsiOrdinary gs hw (localRatAlg t F.map) (localRatAlg t G.map)
    (localRatAlg t (markedLogForm (tripleLabels K) F.map))
    (localRatAlg t (markedLogForm (tripleLabels K) G.map))
    (F.actualMapRegular t hp) (G.actualMapRegular t hpG)
    (F.localMarkedLogRegular (tripleLabels K) t hp hF)
    (G.localMarkedLogRegular (tripleLabels K) t hpG hG)
  rw [tripleAux, localTriplePsi]
  exact h

/-- Actual exclusive marks: use the actual fiber of whichever side
is marked, and the regular logarithmic form on the other side. -/
theorem tripleAux_exclusive (gs : List JetThirdCore.JetGroup) (hw : tripleWeightsOK gs)
    (F G : InfinityPoleMap K) (t : K) (hP : F.poles = G.poles)
    (hp : t ∉ F.poles) (hex : t ∈ tripleExclusiveMarks F G) :
    jetOrder (-18) (localRatAlg t (tripleAux gs F G)) := by
  have hpG : t ∉ G.poles := hP ▸ hp
  let f := localRatAlg t (markedLogForm (tripleLabels K) F.map)
  let g := localRatAlg t (markedLogForm (tripleLabels K) G.map)
  have hMarkRoot : Exclusive.Mark f g ∧ Exclusive.Root (localRatAlg t F.map) (localRatAlg t G.map) := by
    rcases Finset.mem_union.mp hex with h | h
    · have hFG := Finset.mem_sdiff.mp h
      obtain ⟨c,hc,hcRoot⟩ := Finset.mem_biUnion.mp hFG.1
      have hf := (F.localMarkedLogPole (tripleLabels K) t c hc hcRoot).1
      have hg := G.localMarkedLogRegular (tripleLabels K) t hpG hFG.2
      refine ⟨Or.inr ⟨hf,hg⟩, ?_⟩
      rcases markedTripleRoot F t c hc hcRoot with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hGF := Finset.mem_sdiff.mp h
      obtain ⟨c,hc,hcRoot⟩ := Finset.mem_biUnion.mp hGF.1
      have hg := (G.localMarkedLogPole (tripleLabels K) t c hc hcRoot).1
      have hf := F.localMarkedLogRegular (tripleLabels K) t hp hGF.2
      refine ⟨Or.inl ⟨hf,hg⟩, ?_⟩
      rcases markedTripleRoot G t c hc hcRoot with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have h := groupedPsiExclusive gs hw (localRatAlg t F.map) (localRatAlg t G.map) f g
    (F.actualMapRegular t hp) (G.actualMapRegular t hpG) hMarkRoot.1 hMarkRoot.2
  rw [tripleAux, localTriplePsi]
  exact h

/-- Every actual finite point outside the finite poles and the
exclusive set is regular. The two shared mark labels are extracted
from the true fiber union before applying the Taylor rows. -/
theorem tripleAux_regular (gs : List JetThirdCore.JetGroup)
    (hw : tripleWeightsOK gs) (hrows : tripleFiniteRowsOK gs)
    (F G : InfinityPoleMap K) (t : K) (hP : F.poles = G.poles)
    (hp : t ∉ F.poles) (hex : t ∉ tripleExclusiveMarks F G) :
    jetOrder 0 (localRatAlg t (tripleAux gs F G)) := by
  by_cases hF : t ∈ F.marks (tripleLabels K)
  · have hG : t ∈ G.marks (tripleLabels K) := by
      by_contra hG
      exact hex (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hF,hG⟩))
    obtain ⟨c,hc,hcRoot⟩ := Finset.mem_biUnion.mp hF
    obtain ⟨d,hd,hdRoot⟩ := Finset.mem_biUnion.mp hG
    exact globalTriplePsi_shared gs hrows F G t c d hc hd hcRoot hdRoot
  · have hG : t ∉ G.marks (tripleLabels K) := by
      intro hG
      exact hex (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hG,hF⟩))
    exact tripleAux_ordinary gs hw F G t hP hp hF hG

omit [CharZero K] [DecidableEq K] in
/-- The genuine infinity tensor bound follows from the actual reciprocal
series order, not from an independently chosen divisor order. -/
theorem tensorBoundFromReciprocal (f : RatFunc K) (hf : f ≠ 0)
    (h : jetOrder (-21) ((inverseJacobian (K := K)) ^ 21 * infRatAlg f)) :
    -21 ≤ tensorInfinityOrder 21 f := by
  have hs : jetOrder 21 (infRatAlg f) := by
    apply (reciprocalTensor_order_iff 21 (infRatAlg f) 21).mp
    change jetOrder (21 - 2 * (21 : ℤ)) ((HahnSeries.single (-2 : ℤ) (-1 : K)) ^ 21 * infRatAlg f)
    simpa only [inverseJacobian, show (21 : ℤ) - 2 * 21 = -21 by decide] using h
  have hne : infRatAlg f ≠ 0 := by
    intro h0
    apply hf
    apply infRatAlg_injective
    rw [map_zero]
    exact h0
  have ho := order_of_jetOrder hs hne
  rw [infRatAlg_order f hf] at ho
  unfold tensorInfinityOrder
  omega

variable [IsAlgClosed K]

/-- Single-pole closure for the actual global auxiliary coefficient.
The remaining infinity premise has an actual local leading certificate;
finite point bounds are all derived. -/
theorem tripleAux_singlePole_zero (gs : List JetThirdCore.JetGroup)
    (hw : tripleWeightsOK gs) (hrows : tripleFiniteRowsOK gs)
    (F G : InfinityPoleMap K) (hP : F.poles = G.poles)
    (hEmpty : F.poles = ∅) (hcard : (tripleExclusiveMarks F G).card ≤ 1)
    (hinf : jetOrder (-21) ((inverseJacobian (K := K))^21 * infRatAlg (tripleAux gs F G))) :
    tripleAux gs F G = 0 := by
  by_contra hne
  apply hne
  apply thirdSinglePole_zero _ (tripleExclusiveMarks F G) hcard
  · intro t ht
    have hp : t ∉ F.poles := by rw [hEmpty]; simp
    have h := tripleAux_regular gs hw hrows F G t hP hp ht
    rw [localRatAlg_eq] at h
    exact finiteOrder_of_localJetOrder t hne h
  · intro t ht
    have hp : t ∉ F.poles := by rw [hEmpty]; simp
    have h := tripleAux_exclusive gs hw F G t hP hp ht
    rw [localRatAlg_eq] at h
    exact finiteOrder_of_localJetOrder t hne h
  · exact tensorBoundFromReciprocal _ hne hinf

/-- A nonzero certified pole coefficient is incompatible with the
single-pole finite calculation. -/
theorem tripleAux_singlePole_impossible (gs : List JetThirdCore.JetGroup)
    (hw : tripleWeightsOK gs) (hrows : tripleFiniteRowsOK gs)
    (F G : InfinityPoleMap K) (hP : F.poles = G.poles)
    (hEmpty : F.poles = ∅) (hcard : (tripleExclusiveMarks F G).card ≤ 1)
    (hinf : jetOrder (-21) ((inverseJacobian (K := K))^21 * infRatAlg (tripleAux gs F G)))
    (hnz : (((inverseJacobian (K := K))^21 * infRatAlg (tripleAux gs F G)).coeff (-21)) ≠ 0) :
    False := by
  have hzero := tripleAux_singlePole_zero gs hw hrows F G hP hEmpty hcard hinf
  rw [hzero, map_zero, mul_zero, HahnSeries.coeff_zero] at hnz
  exact hnz rfl

/-- Double-pole closure. Both actual local leading coefficients are
negative rational numbers embedded in K, so the algebraic odd-tensor
sign identity rules them out; K itself need not be an ordered field. -/
theorem tripleAux_twoPole_impossible (gs : List JetThirdCore.JetGroup)
    (hw : tripleWeightsOK gs) (hrows : tripleFiniteRowsOK gs)
    (F G : InfinityPoleMap K) (hP : F.poles = G.poles)
    (hZero : F.poles = {0}) (hEx : tripleExclusiveMarks F G = ∅)
    (h0ord : jetOrder (-21) (ratLocalSeries 0 (tripleAux gs F G)))
    (hinford : jetOrder (-21) ((inverseJacobian (K := K))^21 * infRatAlg (tripleAux gs F G)))
    (q0 qinf : ℚ) (hq0 : q0 < 0) (hqinf : qinf < 0)
    (h0 : (ratLocalSeries 0 (tripleAux gs F G)).coeff (-21) = algebraMap ℚ K q0)
    (hinf : (((inverseJacobian (K := K))^21 * infRatAlg (tripleAux gs F G)).coeff (-21)) =
      algebraMap ℚ K qinf) : False := by
  let A := tripleAux gs F G
  have hqInf0 : algebraMap ℚ K qinf ≠ 0 := by
    intro h
    exact (ne_of_lt hqinf) ((algebraMap ℚ K).injective (h.trans (map_zero _).symm))
  have hA : A ≠ 0 := by
    intro h
    change (((inverseJacobian (K := K))^21 * infRatAlg A).coeff (-21)) =
      algebraMap ℚ K qinf at hinf
    rw [h, map_zero, mul_zero, HahnSeries.coeff_zero] at hinf
    exact hqInf0 hinf.symm
  have hregular (t : K) (ht : t ≠ 0) : 0 ≤ finiteOrder A t := by
    have hp : t ∉ F.poles := by simpa [hZero] using ht
    have he : t ∉ tripleExclusiveMarks F G := by simp [hEx]
    have h := tripleAux_regular gs hw hrows F G t hP hp he
    rw [localRatAlg_eq] at h
    exact finiteOrder_of_localJetOrder t hA h
  have hz := finiteOrder_of_localJetOrder 0 hA h0ord
  have hi := tensorBoundFromReciprocal A hA hinford
  have hs := (twoPole_tensor_odd_sign (by decide : 0 < (21 : ℕ)) (by decide : Odd (21 : ℕ))
    A hA hregular hz hi (infRatAlg A) (infRatAlg_exact A hA).2).1
  change (((inverseJacobian (K := K))^21 * infRatAlg A).coeff (-21)) =
    -(ratLocalSeries 0 A).coeff (-21) at hs
  change (ratLocalSeries 0 A).coeff (-21) = algebraMap ℚ K q0 at h0
  change (((inverseJacobian (K := K))^21 * infRatAlg A).coeff (-21)) =
    algebraMap ℚ K qinf at hinf
  rw [h0, hinf, ← map_neg] at hs
  have hq := (algebraMap ℚ K).injective hs
  linarith

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.tripleAux_regular
#print axioms Conjectures.Erdos.P931.tripleAux_exclusive
#print axioms Conjectures.Erdos.P931.tripleAux_singlePole_impossible
#print axioms Conjectures.Erdos.P931.tripleAux_twoPole_impossible
