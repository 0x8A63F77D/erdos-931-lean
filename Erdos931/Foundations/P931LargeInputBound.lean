module
public import Erdos931.Foundations.P931PolynomialGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Average the two actual joint-support bounds: each shared consecutive
block is charged at half its logarithmic size, while both residual
factors are charged in full. All coefficients retain their true degrees. -/

public section
noncomputable section
namespace P931.UpstreamRadical
open Polynomial OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Unbounded

private theorem log_natAbs_mul (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.log ((a*b).natAbs : ℝ) =
      Real.log (a.natAbs : ℝ) + Real.log (b.natAbs : ℝ) := by
  rw [Int.natAbs_mul, Nat.cast_mul]
  apply Real.log_mul
  · exact_mod_cast (show a.natAbs ≠ 0 by simpa using ha)
  · exact_mod_cast (show b.natAbs ≠ 0 by simpa using hb)

theorem jointSupportProduct_log (k : Fin 2 → ℕ) (m : ∀ i, MarkedModel (k i))
    (x : Fin 2 → ℤ) (j : Fin 2)
    (h0 : ∀ i, (m i).R.eval (x i : ℚ) ≠ 0)
    (h1 : ∀ i, (m i).R.eval (x i : ℚ) ≠ 1) :
    Real.log ((jointSupportProduct k m x j).natAbs : ℝ) =
      Real.log ((m 0).badScale.natAbs : ℝ) + Real.log ((m 1).badScale.natAbs : ℝ) +
      Real.log ((consecutiveBlock (k j) (x j)).natAbs : ℝ) +
      Real.log (((m 0).vModel.numerator.eval (x 0)).natAbs : ℝ) +
      Real.log (((m 1).vModel.numerator.eval (x 1)).natAbs : ℝ) := by
  have hs0 := (m 0).badScale_ne
  have hs1 := (m 1).badScale_ne
  have hU := ((m j).block_residual_nonzero (x j) (h0 j) (h1 j)).1
  have hV0 := ((m 0).block_residual_nonzero (x 0) (h0 0) (h1 0)).2
  have hV1 := ((m 1).block_residual_nonzero (x 1) (h0 1) (h1 1)).2
  unfold jointSupportProduct
  rw [log_natAbs_mul _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hs1) hU) hV0) hV1,
    log_natAbs_mul _ _ (mul_ne_zero (mul_ne_zero hs0 hs1) hU) hV0,
    log_natAbs_mul _ _ (mul_ne_zero hs0 hs1) hU,
    log_natAbs_mul _ _ hs0 hs1]

/-- With both block lengths at least three, and both input coordinates
sufficiently large, the logarithms of the original input integers are
bounded outside one nonzero polynomial exceptional equation. -/
theorem official_marked_large_log_bound (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (m : ∀ i, MarkedModel (k i)) :
    ∃ P : MvPolynomial (Fin 2) ℚ, P ≠ 0 ∧ ∃ T U : ℝ, 1 ≤ T ∧
      ∀ x : Fin 2 → ℤ, (∀ i, T ≤ (x i : ℝ)) →
        MvPolynomial.aeval (fun i => (x i : ℚ)) P ≠ 0 →
        (∀ i, (m i).R.eval (x i : ℚ) ≠ 0) →
        (∀ i, (m i).R.eval (x i : ℚ) ≠ 1) →
        SharedBlockSupport k x →
        Real.log (x 0 : ℝ) + Real.log (x 1 : ℝ) ≤ U := by
  obtain ⟨T0,A0,B0,V0,hT0,hG0⟩ := (m 0).log_growth (hk 0)
  obtain ⟨T1,A1,B1,V1,hT1,hG1⟩ := (m 1).log_growth (hk 1)
  let d0 : ℝ := (m 0).R.natDegree
  let d1 : ℝ := (m 1).R.natDegree
  let D : ℝ := d0 + d1 + 1
  have hd0 : 0 ≤ d0 := by dsimp [d0]; positivity
  have hd1 : 0 ≤ d1 := by dsimp [d1]; positivity
  have hD : 0 < D := by dsimp [D]; linarith
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  let η : ℝ := 1/(4*D)
  have hη : 0 < η := div_pos zero_lt_one (mul_pos (by norm_num) hD)
  have hηD : η * D = 1/4 := by
    calc
      η * D = D / (4*D) := by dsimp [η]; ring
      _ = 1/4 := (div_eq_iff (mul_ne_zero (by norm_num) hD.ne')).mpr (by ring)
  have hη0 : η * d0 ≤ 1/4 := by
    rw [← hηD]
    exact mul_le_mul_of_nonneg_left (by dsimp [D]; linarith) hη.le
  have hη1 : η * d1 ≤ 1/4 := by
    rw [← hηD]
    exact mul_le_mul_of_nonneg_left (by dsimp [D]; linarith) hη.le
  have hη4 : η ≤ 1/4 := by
    calc
      η = η * 1 := (mul_one η).symm
      _ ≤ η * D := mul_le_mul_of_nonneg_left hD1 hη.le
      _ = 1/4 := hηD
  have hηle : 0 ≤ 1-η := by linarith
  have hk0 : (3 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast hk 0
  have hk1 : (3 : ℝ) ≤ (k 1 : ℝ) := by exact_mod_cast hk 1
  have hc0 : 1/4 ≤ (k 0 : ℝ)/2 - 1 - η*d0 := by linarith
  have hc1 : 1/4 ≤ (k 1 : ℝ)/2 - 1 - η*d1 := by linarith
  obtain ⟨P,hP,C,hC⟩ := official_marked_pullback_bound k m η hη
  let A : ℝ := Real.log ((m 0).badScale.natAbs : ℝ) +
    Real.log ((m 1).badScale.natAbs : ℝ)
  let K : ℝ := (1-η)*(A0+A1) + A + (B0+B1)/2 + V0+V1+C*cost 1 ℚ
  refine ⟨P,hP,max T0 T1,4*K,hT0.trans (le_max_left _ _),?_⟩
  intro x hx hPx h0 h1 hs
  let L0 : ℝ := Real.log (x 0 : ℝ)
  let L1 : ℝ := Real.log (x 1 : ℝ)
  have hx0 := (le_max_left T0 T1).trans (hx 0)
  have hx1 := (le_max_right T0 T1).trans (hx 1)
  have hL0 : 0 ≤ L0 := Real.log_nonneg (hT0.trans hx0)
  have hL1 : 0 ≤ L1 := Real.log_nonneg (hT1.trans hx1)
  obtain ⟨hR0,hU0,hV0⟩ := hG0 (x 0) hx0 (h0 0)
  obtain ⟨hR1,hU1,hV1⟩ := hG1 (x 1) hx1 (h0 1)
  have hlow : (1-η)*((d0*L0-A0)+(d1*L1-A1)) ≤
      (1-η)*(height ((m 0).R.eval (x 0 : ℚ)) +
        height ((m 1).R.eval (x 1 : ℚ))) :=
    mul_le_mul_of_nonneg_left (add_le_add hR0 hR1) hηle
  have hJ0 := hC x hPx h0 h1 hs 0
  have hJ1 := hC x hPx h0 h1 hs 1
  rw [Fin.sum_univ_two, jointSupportProduct_log k m x 0 h0 h1] at hJ0
  rw [Fin.sum_univ_two, jointSupportProduct_log k m x 1 h0 h1] at hJ1
  change Real.log ((consecutiveBlock (k 0) (x 0)).natAbs : ℝ) ≤
    (k 0 : ℝ)*L0+B0 at hU0
  change Real.log ((consecutiveBlock (k 1) (x 1)).natAbs : ℝ) ≤
    (k 1 : ℝ)*L1+B1 at hU1
  change Real.log (((m 0).vModel.numerator.eval (x 0)).natAbs : ℝ) ≤
    (d0+1-(k 0 : ℝ))*L0+V0 at hV0
  change Real.log (((m 1).vModel.numerator.eval (x 1)).natAbs : ℝ) ≤
    (d1+1-(k 1 : ℝ))*L1+V1 at hV1
  have hweighted : ((k 0 : ℝ)/2-1-η*d0)*L0 +
      ((k 1 : ℝ)/2-1-η*d1)*L1 ≤ K := by
    dsimp [K,A]
    nlinarith only [hlow,hJ0,hJ1,hU0,hU1,hV0,hV1]
  have hsmall := add_le_add (mul_le_mul_of_nonneg_right hc0 hL0)
    (mul_le_mul_of_nonneg_right hc1 hL1)
  change L0 + L1 ≤ 4*K
  linarith [hsmall.trans hweighted]

end P931.UpstreamRadical
#print axioms P931.UpstreamRadical.jointSupportProduct_log
#print axioms P931.UpstreamRadical.official_marked_large_log_bound
