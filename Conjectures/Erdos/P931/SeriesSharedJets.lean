module
public import Conjectures.Erdos.P931.SeriesLocalDerivative

@[expose] public section

/-!
# Actual shared-point third jets

The same rational derivative is used globally and in the actual
Laurent coordinate. The A,B,C expressions are the ones in
SeriesJetOrders.sharedJetOrders (not independently assumed small
variables). This file provides the exact substitution identities at shared points. The weighted
Wronskian regularity at unmarked and exclusive points is separate.
-/
namespace Conjectures.Erdos.P931
noncomputable section
open scoped LaurentSeries
variable {K : Type*} [Field K]

/-- Directional derivative with respect to a rational differential. -/
def jetD (w h : RatFunc K) : RatFunc K := rationalDerivative h / w
def jetR (w z : RatFunc K) : RatFunc K := z / w
def jetS (w z : RatFunc K) : RatFunc K := jetD w (jetR w z)
def jetT (w z : RatFunc K) : RatFunc K := jetD w (jetS w z)
def jetU (w z : RatFunc K) : RatFunc K := jetR w z * jetT w z - 3 * jetS w z ^ 2

def seriesD (f h : LS K) : LS K := LaurentSeries.derivative K h / f
def seriesR (f g : LS K) : LS K := g / f
def seriesS (f g : LS K) : LS K := seriesD f (seriesR f g)
def seriesT (f g : LS K) : LS K := seriesD f (seriesS f g)
def seriesU (f g : LS K) : LS K := seriesR f g * seriesT f g - 3 * seriesS f g ^ 2

theorem local_jetD (a : K) (w h : RatFunc K) :
    localRatAlg a (jetD w h) = seriesD (localRatAlg a w) (localRatAlg a h) := by
  rw [jetD, map_div₀ (localRatAlg a), localRatDerivative_commutes, seriesD]

theorem local_jetR (a : K) (w z : RatFunc K) :
    localRatAlg a (jetR w z) = seriesR (localRatAlg a w) (localRatAlg a z) := by
  rw [jetR, map_div₀ (localRatAlg a), seriesR]

theorem local_jetS (a : K) (w z : RatFunc K) :
    localRatAlg a (jetS w z) = seriesS (localRatAlg a w) (localRatAlg a z) := by
  rw [jetS, local_jetD, local_jetR, seriesS]

theorem local_jetT (a : K) (w z : RatFunc K) :
    localRatAlg a (jetT w z) = seriesT (localRatAlg a w) (localRatAlg a z) := by
  rw [jetT, local_jetD, local_jetS, seriesT]

theorem local_jetU (a : K) (w z : RatFunc K) :
    localRatAlg a (jetU w z) = seriesU (localRatAlg a w) (localRatAlg a z) := by
  simp only [jetU, map_sub, map_mul, map_ofNat, map_pow, local_jetR, local_jetT, local_jetS,
    seriesU]

/-- The canonical coefficientwise scalar action on LaurentSeries is
multiplication by a constant Laurent series. This uses the actual
HahnSeries action rather than selecting a possibly different
algebra-derived scalar instance. -/
theorem seriesConstant_mul_smul (c : K) (f : LS K) :
    seriesConstant c * f = c • f := by
  rw [seriesConstant, HahnSeries.single_zero_mul_eq_smul]

/-- Linear normalized Euler operator v∂. -/
def normalizedD (v f : LS K) : LS K := v * LaurentSeries.derivative K f

theorem normalizedD_add (v f g : LS K) :
    normalizedD v (f + g) = normalizedD v f + normalizedD v g := by
  unfold normalizedD
  rw [map_add, mul_add]

theorem normalizedD_smul (v f : LS K) (c : K) :
    normalizedD v (c • f) = c • normalizedD v f := by
  unfold normalizedD
  rw [map_smul, ← seriesConstant_mul_smul, ← seriesConstant_mul_smul]
  ring

theorem normalizedD_one (v : LS K) : normalizedD v 1 = 0 := by
  have h : LaurentSeries.derivative K (1 : LS K) = 0 := by
    ext j
    rw [coeff_derivative_laurent]
    by_cases he : j + 1 = 0
    · simp [he]
    · simp [HahnSeries.coeff_one, he]
  rw [normalizedD, h, mul_zero]

theorem seriesConstant_eq_C (a : K) : seriesConstant a = (HahnSeries.C a : LS K) := by
  rw [seriesConstant, HahnSeries.C_apply]

theorem seriesD_normalized (f x : LS K) (a : K) (ha : a ≠ 0) :
    seriesD f x = a⁻¹ • normalizedD (seriesConstant a / f) x := by
  unfold seriesD normalizedD
  rw [← seriesConstant_mul_smul, seriesConstant_eq_C, seriesConstant_eq_C]
  have hmul : (HahnSeries.C a⁻¹ : LS K) * HahnSeries.C a = 1 := by
    rw [← (HahnSeries.C : K →+* LS K).map_mul, inv_mul_cancel₀ ha, map_one]
  calc
    _ = (HahnSeries.C a⁻¹ * HahnSeries.C a) * (LaurentSeries.derivative K x / f) := by
      rw [hmul, one_mul]
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

theorem normalizedD_step_one (v A : LS K) :
    normalizedD v A = A + eulerStep v 1 A := by
  unfold normalizedD eulerStep
  simp only [Int.cast_one, one_smul]
  ring

theorem normalizedD_step_two (v B : LS K) :
    normalizedD v B = B + B + eulerStep v 2 B := by
  unfold normalizedD eulerStep
  have htwo : ((2 : ℤ) : K) = 1 + 1 := by norm_num
  rw [htwo, add_smul, one_smul]
  ring

/-- All four substitution identities, on actual Laurent series, for the
same A,B,C defined by the normalized Euler operator. Combined with
sharedJetOrders these are exactly the finite local substitutions
in the third-jet interpolation matrix. -/
theorem sharedJetIdentities (f g : LS K) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    let p := a⁻¹
    let r := b / a
    let v := seriesConstant a / f
    let A := seriesR f g / seriesConstant r - 1
    let B := eulerStep v 1 A
    let C := eulerStep v 2 B
    seriesR f g = r • (1 + A) ∧
      seriesS f g = (p * r) • (A + B) ∧
      seriesT f g = (p ^ 2 * r) • (A + 3 * B + C) ∧
      seriesU f g = (p ^ 2 * r ^ 2) • ((1 + A) * (A + 3 * B + C) - 3 * (A + B) ^ 2) := by
  let p := a⁻¹
  let r := b / a
  let v := seriesConstant a / f
  let A := seriesR f g / seriesConstant r - 1
  let B := eulerStep v 1 A
  let C := eulerStep v 2 B
  have hr : r ≠ 0 := div_ne_zero hb ha
  have hCr : seriesConstant r ≠ 0 := by
    apply HahnSeries.ne_zero_of_coeff_ne_zero (g := 0)
    rw [seriesConstant_coeff]
    exact hr
  have hR : seriesR f g = r • (1 + A) := by
    rw [← seriesConstant_mul_smul]
    change seriesR f g = seriesConstant r * (1 + (seriesR f g / seriesConstant r - 1))
    rw [show 1 + (seriesR f g / seriesConstant r - 1) = seriesR f g / seriesConstant r by ring,
      ← mul_div_assoc, mul_div_cancel_left₀ _ hCr]
  have hEA : normalizedD v A = A + B := normalizedD_step_one v A
  have hEB : normalizedD v B = B + B + C := normalizedD_step_two v B
  have hS : seriesS f g = (p * r) • (A + B) := by
    unfold seriesS
    rw [seriesD_normalized _ _ a ha]
    change p • normalizedD v (seriesR f g) = _
    rw [hR, normalizedD_smul, normalizedD_add, normalizedD_one, zero_add, hEA, smul_smul]
  have hT : seriesT f g = (p ^ 2 * r) • (A + 3 * B + C) := by
    unfold seriesT
    rw [seriesD_normalized _ _ a ha]
    change p • normalizedD v (seriesS f g) = _
    rw [hS, normalizedD_smul, normalizedD_add, hEA, hEB, smul_smul,
      show p * (p * r) = p ^ 2 * r by ring]
    congr 1
    ring
  have hU : seriesU f g = (p ^ 2 * r ^ 2) •
      ((1 + A) * (A + 3 * B + C) - 3 * (A + B) ^ 2) := by
    unfold seriesU
    rw [hR, hS, hT]
    simp only [← seriesConstant_mul_smul, seriesConstant_eq_C, map_mul, map_pow]
    ring
  exact ⟨hR, hS, hT, hU⟩

/-- The same substitution for actual rational jets expanded at a point,
together with the required vanishing orders of the three local jets. -/
theorem actualSharedJet (x : K) (w z : RatFunc K) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : jetOrder (-1) (localRatAlg x w)) (hg : jetOrder (-1) (localRatAlg x z))
    (hfa : (localRatAlg x w).coeff (-1) = a) (hgb : (localRatAlg x z).coeff (-1) = b) :
    let f := localRatAlg x w
    let g := localRatAlg x z
    let p := a⁻¹
    let r := b / a
    let v := seriesConstant a / f
    let A := seriesR f g / seriesConstant r - 1
    let B := eulerStep v 1 A
    let C := eulerStep v 2 B
    (jetOrder 1 A ∧ jetOrder 2 B ∧ jetOrder 3 C) ∧
      localRatAlg x (jetR w z) = r • (1 + A) ∧
      localRatAlg x (jetS w z) = (p * r) • (A + B) ∧
      localRatAlg x (jetT w z) = (p ^ 2 * r) • (A + 3 * B + C) ∧
      localRatAlg x (jetU w z) =
        (p ^ 2 * r ^ 2) • ((1 + A) * (A + 3 * B + C) - 3 * (A + B) ^ 2) := by
  have hO := sharedJetOrders (localRatAlg x w) (localRatAlg x z) a b ha hb hf hg hfa hgb
  have hI := sharedJetIdentities (localRatAlg x w) (localRatAlg x z) a b ha hb
  simp only [local_jetR, local_jetS, local_jetT, local_jetU]
  exact ⟨hO, hI⟩

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.local_jetU
#print axioms Conjectures.Erdos.P931.sharedJetIdentities
#print axioms Conjectures.Erdos.P931.actualSharedJet
