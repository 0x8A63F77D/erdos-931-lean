module
public import Erdos931.Curves.P931OfficialCurveAPI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

/-- Actual official positive-degree height comparison applied to a
single pole divisor against the projective line divisor of a generating
tuple, with an arbitrary strict ratio. -/
theorem pole_height_comparison (t : Fin 4 → F) (ht : ∀ i, t i ≠ 0) (x : F)
    (c : ℝ) (hc : 0 ≤ c)
    (hd : (deg (poles x) : ℝ) < c * (deg (lineDiv t) : ℝ)) :
    ∃ A : ℝ, ∀ P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F,
      height (P.res x) ≤ c * hgt (P.res ∘ t) + A := by
  let : FunctionFieldTheory := functionFieldTheory
  let : HeightMachine := heightMachine
  obtain ⟨B,hB⟩ := divHt_lower ![lineDiv t,poles x] ![c,-1] (by
    simp [Fin.sum_univ_two]
    linarith)
  obtain ⟨C,hC⟩ := divHt_lineDiv t ht
  obtain ⟨D,hD⟩ := divHt_poles x
  refine ⟨c*C+D-B,?_⟩
  intro P
  have hb := hB P
  simp [Fin.sum_univ_two] at hb
  have hc' := mul_le_mul_of_nonneg_left (abs_le.mp (hC P)).2 hc
  have hd' := (abs_le.mp (hD P)).1
  change height (P.res x) ≤ c * hgt (fun i => P.res (t i)) + (c*C+D-B)
  nlinarith only [hb,hc',hd']

/-- Compare the sum of two genuine pole heights against the common line
divisor. The strict ratio is precisely the positive degree input to the
official height machine. -/
theorem two_pole_height_comparison (t : Fin 4 → F) (ht : ∀ i, t i ≠ 0)
    (x y : F) (c : ℝ) (hc : 0 ≤ c)
    (hd : (deg (poles x) : ℝ) + (deg (poles y) : ℝ) < c * (deg (lineDiv t) : ℝ)) :
    ∃ A : ℝ, ∀ P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F,
      height (P.res x) + height (P.res y) ≤ c * hgt (P.res ∘ t) + A := by
  let : FunctionFieldTheory := functionFieldTheory
  let : HeightMachine := heightMachine
  obtain ⟨B,hB⟩ := divHt_lower ![lineDiv t,poles x,poles y] ![c,-1,-1] (by
    simp [Fin.sum_univ_three]
    linarith)
  obtain ⟨C,hC⟩ := divHt_lineDiv t ht
  obtain ⟨D,hD⟩ := divHt_poles x
  obtain ⟨E,hE⟩ := divHt_poles y
  refine ⟨c*C+D+E-B,?_⟩
  intro P
  have hb := hB P
  simp [Fin.sum_univ_three] at hb
  have hc' := mul_le_mul_of_nonneg_left (abs_le.mp (hC P)).2 hc
  have hd' := (abs_le.mp (hD P)).1
  have he' := (abs_le.mp (hE P)).1
  change height (P.res x) + height (P.res y) ≤ c * hgt (fun i => P.res (t i)) + (c*C+D+E-B)
  nlinarith only [hb,hc',hd',he']

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.pole_height_comparison
#print axioms P931.UpstreamCurve.two_pole_height_comparison
