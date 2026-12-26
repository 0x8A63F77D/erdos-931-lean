module
public import Conjectures.Erdos.P931.ActualMarkedMap
public import Conjectures.Erdos.P931.SeriesSharedJets
public import Conjectures.Erdos.P931.SeriesTaylorSemanticBridge

@[expose] public section

/-!
# One global third-order auxiliary rational differential

The exact same grouped coefficient list is used in every parameter
chart. This file connects the actual marked maps, the checked local
residues and S/T/U substitutions to the frozen Taylor coefficient
certificate. The finite row condition is an explicit remaining input.
-/
namespace Conjectures.Erdos.P931
open SeriesTaylorSemanticBridge
open scoped LaurentSeries BigOperators
noncomputable section
variable {K : Type*} [Field K]

def tripleLabels (K : Type*) [Field K] [DecidableEq K] : Finset K := {-1, 0, 1}

theorem tripleLabels_cases [DecidableEq K] {c : K} (h : c ∈ tripleLabels K) :
    c = -1 ∨ c = 0 ∨ c = 1 := by
  simpa [tripleLabels] using h

theorem tripleLabelProduct [CharZero K] [DecidableEq K] (F : RatFunc K) :
    ∏ d ∈ tripleLabels K, (F - algebraMap K (RatFunc K) d) = F ^ 3 - F := by
  unfold tripleLabels
  rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]
  simp only [map_neg, map_one, map_zero, sub_neg_eq_add, sub_zero]
  ring

theorem tripleMarkedLogForm [CharZero K] [DecidableEq K] (F : RatFunc K) :
    markedLogForm (tripleLabels K) F = rationalDerivative F / (F ^ 3 - F) := by
  rw [markedLogForm, tripleLabelProduct]

theorem tripleLabelDifferences [CharZero K] [DecidableEq K] (c : K) (hc : c ∈ tripleLabels K) :
    ∏ d ∈ (tripleLabels K).erase c, (c - d) = 3 * c ^ 2 - 1 := by
  rcases tripleLabels_cases hc with rfl | rfl | rfl
  · norm_num [tripleLabels, Finset.erase_insert, Finset.prod_insert]
  · have he : (tripleLabels K).erase 0 = ({-1, 1} : Finset K) := by
      ext x
      simp only [tripleLabels, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, h | h | h⟩
        · exact Or.inl h
        · exact False.elim (hx h)
        · exact Or.inr h
      · rintro (rfl | rfl) <;> norm_num
    rw [he]
    norm_num [Finset.prod_insert]
  · have he : (tripleLabels K).erase 1 = ({-1, 0} : Finset K) := by
      ext x
      simp only [tripleLabels, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, h | h | h⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hx h)
      · rintro (rfl | rfl) <;> norm_num
    rw [he]
    norm_num [Finset.prod_insert]

theorem tripleLabelSquare [DecidableEq K] (c : K) (hc : c ∈ tripleLabels K) :
    ∃ i : ℕ, i ≤ 1 ∧ c ^ 2 = (i : K) := by
  rcases tripleLabels_cases hc with rfl | rfl | rfl
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨0, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩

/-- The rational value of the residue at label square i, multiplicity m. -/
def tripleResidueQ (i m : ℕ) : ℚ := (m : ℚ) / (3 * (i : ℚ) - 1)

theorem tripleResidueQ_ne_zero (i m : ℕ) (hi : i ≤ 1) (hm : 0 < m) :
    tripleResidueQ i m ≠ 0 := by
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl <;> unfold tripleResidueQ <;>
    exact div_ne_zero (by exact_mod_cast (ne_of_gt hm)) (by norm_num)

theorem actualTripleResidue [CharZero K] [DecidableEq K] (F : InfinityPoleMap K) (t c : K) (i : ℕ)
    (hc : c ∈ tripleLabels K) (hi : c ^ 2 = (i : K)) :
    F.labelResidue (tripleLabels K) t c =
      algebraMap ℚ K (tripleResidueQ i (Polynomial.rootMultiplicity t (F.fiberPoly c))) := by
  rw [InfinityPoleMap.labelResidue, tripleLabelDifferences c hc, hi, tripleResidueQ,
    map_div₀ (algebraMap ℚ K)]
  simp

/-- The two rational numbers p and r in the finite Taylor row really
are rational: their coefficient-field embeddings give the local
normalized Euler scale and ratio. -/
def tripleP (i m : ℕ) : ℚ := (tripleResidueQ i m)⁻¹
def tripleRatio (i j m n : ℕ) : ℚ := tripleResidueQ j n / tripleResidueQ i m

variable [CharZero K]

theorem tripleThreshold_cast (i j : ℕ) (x y : ℤ) (r : ℚ) :
    tripleTaylorThreshold i j x y (algebraMap ℚ K r) =
      tripleTaylorThreshold i j x y r := by
  unfold tripleTaylorThreshold
  by_cases hr : r = 1
  · simp [hr]
  · have hK : algebraMap ℚ K r ≠ 1 := by
      intro h
      apply hr
      exact (algebraMap ℚ K).injective (h.trans (map_one _).symm)
    rw [ite_eq_right hK, ite_eq_right hr]

/-- Certificate condition on the frozen source polynomial, independent
of the actual maps. All potential points use their true unreduced root
multiplicities. The numerical certificate files can subsequently
discharge this condition; we do not assume local geometric regularity. -/
def tripleFiniteRowsOK (gs : List JetThirdCore.JetGroup) : Prop :=
  ∀ i j m n : ℕ, i ≤ 1 → j ≤ 1 → 0 < m → 0 < n →
    ∀ u v α β γ : ℕ,
      ((2 - (i : ℤ)) * m) * u + ((2 - (j : ℤ)) * n) * v +
        (α : ℤ) + 2 * (β : ℤ) + 3 * (γ : ℤ) <
        tripleTaylorThreshold i j (m : ℤ) (n : ℤ) (tripleRatio i j m n) →
      JetThirdCore.contractedRow gs (i : ℚ) (j : ℚ)
        (tripleP i m) (tripleRatio i j m n) u v α β γ = 0

def globalTripleCoeff (K : Type*) [Field K] [CharZero K] : ℚ →+* RatFunc K :=
  (algebraMap K (RatFunc K)).comp (algebraMap ℚ K)

def globalTripleP (gs : List JetThirdCore.JetGroup) (F G w z : RatFunc K) : RatFunc K :=
  actualGroupedEvaluation (globalTripleCoeff K) gs (F ^ 2) (G ^ 2)
    (jetR w z) (jetS w z) (jetT w z) (jetU w z)

def globalTriplePsi (gs : List JetThirdCore.JetGroup) (F G w z : RatFunc K) : RatFunc K :=
  w ^ 19 * (z - w) ^ 2 * (F ^ 6 * (F ^ 2 - 1) ^ 5 * G ^ 4 * (G ^ 2 - 1) ^ 3) *
    globalTripleP gs F G w z

theorem localTripleCoeff (t : K) :
    (localRatAlg t).toRingHom.comp (globalTripleCoeff K) = rationalTaylorCoeffHom K := by
  apply RingHom.ext
  intro q
  change localRatAlg t (algebraMap K (RatFunc K) (algebraMap ℚ K q)) =
    HahnSeries.C (algebraMap ℚ K q)
  rw [AlgHom.commutes, LaurentSeries.algebraMap_apply]

theorem localTripleP (t : K) (gs : List JetThirdCore.JetGroup) (F G w z : RatFunc K) :
    localRatAlg t (globalTripleP gs F G w z) =
      actualGroupedEvaluation (rationalTaylorCoeffHom K) gs
        ((localRatAlg t F) ^ 2) ((localRatAlg t G) ^ 2)
        (seriesR (localRatAlg t w) (localRatAlg t z))
        (seriesS (localRatAlg t w) (localRatAlg t z))
        (seriesT (localRatAlg t w) (localRatAlg t z))
        (seriesU (localRatAlg t w) (localRatAlg t z)) := by
  unfold globalTripleP
  rw [show localRatAlg t (actualGroupedEvaluation (globalTripleCoeff K) gs
      (F ^ 2) (G ^ 2) (jetR w z) (jetS w z) (jetT w z) (jetU w z)) =
      actualGroupedEvaluation ((localRatAlg t).toRingHom.comp (globalTripleCoeff K))
        gs (localRatAlg t (F ^ 2)) (localRatAlg t (G ^ 2))
        (localRatAlg t (jetR w z)) (localRatAlg t (jetS w z))
        (localRatAlg t (jetT w z)) (localRatAlg t (jetU w z)) from
      map_actualGroupedEvaluation (localRatAlg t).toRingHom _ _ _ _ _ _ _ _]
  rw [localTripleCoeff, map_pow, map_pow, local_jetR, local_jetS, local_jetT, local_jetU]

theorem localTriplePsi (t : K) (gs : List JetThirdCore.JetGroup) (F G w z : RatFunc K) :
    localRatAlg t (globalTriplePsi gs F G w z) =
      tripleSharedPsi (localRatAlg t F) (localRatAlg t G) (localRatAlg t w) (localRatAlg t z)
        (actualGroupedEvaluation (rationalTaylorCoeffHom K) gs
          ((localRatAlg t F) ^ 2) ((localRatAlg t G) ^ 2)
          (seriesR (localRatAlg t w) (localRatAlg t z))
          (seriesS (localRatAlg t w) (localRatAlg t z))
          (seriesT (localRatAlg t w) (localRatAlg t z))
          (seriesU (localRatAlg t w) (localRatAlg t z))) := by
  simp only [globalTriplePsi, map_mul, map_pow, map_sub, map_one, localTripleP, tripleSharedPsi]
  ring

theorem rationalTaylorCoeff_eq_constant (q : ℚ) :
    rationalTaylorCoeffHom K q = seriesConstant (algebraMap ℚ K q) := by
  change HahnSeries.C (algebraMap ℚ K q) = _
  rw [HahnSeries.C_apply]
  rfl

/-- On a true shared point, coefficient certification implies the full
global auxiliary differential is regular there. All other hypotheses
here are actual membership in the two marked fiber sets. -/
theorem globalTriplePsi_shared [DecidableEq K] (gs : List JetThirdCore.JetGroup) (hrows : tripleFiniteRowsOK gs)
    (F G : InfinityPoleMap K) (t c d : K)
    (hc : c ∈ tripleLabels K) (hd : d ∈ tripleLabels K)
    (hF : t ∈ F.fiberSet c) (hG : t ∈ G.fiberSet d) :
    jetOrder 0 (localRatAlg t
      (globalTriplePsi gs F.map G.map
        (markedLogForm (tripleLabels K) F.map) (markedLogForm (tripleLabels K) G.map))) := by
  let m := Polynomial.rootMultiplicity t (F.fiberPoly c)
  let n := Polynomial.rootMultiplicity t (G.fiberPoly d)
  obtain ⟨i, hi, hci⟩ := tripleLabelSquare c hc
  obtain ⟨j, hj, hdj⟩ := tripleLabelSquare d hd
  have hFm := F.localRootOrder t c hF
  have hGn := G.localRootOrder t d hG
  have hm : 0 < m := hFm.1
  have hn : 0 < n := hGn.1
  let aq := tripleResidueQ i m
  let bq := tripleResidueQ j n
  let a := algebraMap ℚ K aq
  let b := algebraMap ℚ K bq
  have haq : aq ≠ 0 := tripleResidueQ_ne_zero i m hi hm
  have hbq : bq ≠ 0 := tripleResidueQ_ne_zero j n hj hn
  have ha : a ≠ 0 := fun h => haq ((algebraMap ℚ K).injective (h.trans (map_zero _).symm))
  have hb : b ≠ 0 := fun h => hbq ((algebraMap ℚ K).injective (h.trans (map_zero _).symm))
  let w := markedLogForm (tripleLabels K) F.map
  let z := markedLogForm (tripleLabels K) G.map
  let f := localRatAlg t w
  let g := localRatAlg t z
  have hf := F.localMarkedLogPole (tripleLabels K) t c hc hF
  have hg := G.localMarkedLogPole (tripleLabels K) t d hd hG
  have hfa : f.coeff (-1) = a := hf.2.1.trans (actualTripleResidue F t c i hc hci)
  have hgb : g.coeff (-1) = b := hg.2.1.trans (actualTripleResidue G t d j hd hdj)
  have hjet := actualSharedJet t w z a b ha hb hf.1 hg.1 hfa hgb
  dsimp only at hjet
  have hcastP : algebraMap ℚ K (tripleP i m) = a⁻¹ := by
    change algebraMap ℚ K aq⁻¹ = (algebraMap ℚ K aq)⁻¹
    rw [map_inv₀]
  have hcastR : algebraMap ℚ K (tripleRatio i j m n) = b / a := by
    change algebraMap ℚ K (bq / aq) = algebraMap ℚ K bq / algebraMap ℚ K aq
    rw [map_div₀]
  have hth : tripleTaylorThreshold i j (m : ℤ) (n : ℤ) (b / a) =
      tripleTaylorThreshold i j (m : ℤ) (n : ℤ) (tripleRatio i j m n) := by
    rw [← hcastR, tripleThreshold_cast]
  have hlocalRows : ∀ u v α β γ : ℕ,
      ((2 - (i : ℤ)) * m) * u + ((2 - (j : ℤ)) * n) * v +
        (α : ℤ) + 2 * (β : ℤ) + 3 * (γ : ℤ) <
        tripleTaylorThreshold i j (m : ℤ) (n : ℤ) (b / a) →
      JetThirdCore.contractedRow gs (i : ℚ) (j : ℚ)
        (tripleP i m) (tripleRatio i j m n) u v α β γ = 0 := by
    intro u v α β γ hh
    rw [hth] at hh
    exact hrows i j m n hi hj hm hn u v α β γ hh
  have hp := tripleSharedPsiOrder_of_contractedRows gs (tripleP i m) (tripleRatio i j m n)
    (localRatAlg t F.map) (localRatAlg t G.map) f g
    (seriesR f g) (seriesS f g) (seriesT f g) (seriesU f g) c d a b
    i j (m : ℤ) (n : ℤ) hi hj hci hdj (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    hFm.2 hGn.2 ha hb hf.1 hg.1 hfa hgb hlocalRows
  dsimp only at hp
  have hR := hjet.2.1
  have hS := hjet.2.2.1
  have hT := hjet.2.2.2.1
  have hU := hjet.2.2.2.2
  rw [local_jetR] at hR
  rw [local_jetS] at hS
  rw [local_jetT] at hT
  rw [local_jetU] at hU
  simp only [← seriesConstant_mul_smul] at hR hS hT hU
  have hcastS : algebraMap ℚ K (tripleP i m * tripleRatio i j m n) = a⁻¹ * (b / a) := by
    rw [map_mul, hcastP, hcastR]
  have hcastT : algebraMap ℚ K (tripleP i m ^ 2 * tripleRatio i j m n) = a⁻¹ ^ 2 * (b / a) := by
    rw [map_mul, map_pow, hcastP, hcastR]
  have hcastU : algebraMap ℚ K (tripleP i m ^ 2 * tripleRatio i j m n ^ 2) = a⁻¹ ^ 2 * (b / a) ^ 2 := by
    rw [map_mul, map_pow, map_pow, hcastP, hcastR]
  have hh := hp (by
    rw [rationalTaylorCoeff_eq_constant, hcastR]
    simpa only [f, g, seriesR] using hR) (by
    rw [rationalTaylorCoeff_eq_constant, hcastS]
    simpa only [f, g, seriesR] using hS) (by
    rw [rationalTaylorCoeff_eq_constant, hcastT]
    simpa only [f, g, seriesR] using hT) (by
    rw [rationalTaylorCoeff_eq_constant, hcastU]
    simpa only [f, g, seriesR] using hU)
  rw [localTriplePsi]
  exact hh

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.tripleMarkedLogForm
#print axioms Conjectures.Erdos.P931.actualTripleResidue
#print axioms Conjectures.Erdos.P931.localTriplePsi
#print axioms Conjectures.Erdos.P931.globalTriplePsi_shared
