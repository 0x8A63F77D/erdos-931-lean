module
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

public section
noncomputable section
namespace P931.UpstreamRadical
open Polynomial
open OAI.NumberTheory.Transcendence.Arith

/-- Actual absolute logarithmic height over the rational number field
dominates the real absolute value of that rational number. -/
theorem rat_height_lower (a : ℚ) (ha : a ≠ 0) :
    Real.log |(a : ℝ)| ≤ height a := by
  have hd : (minpoly ℚ a).natDegree = 1 :=
    (minpoly.natDegree_eq_one_iff).mpr ⟨a, by simp⟩
  have h := norm_map_le (Rat.castHom ℂ) a
  rw [hd, Nat.cast_one, one_mul] at h
  change ‖(a : ℂ)‖ ≤ Real.exp (height a) at h
  have h' : |(a : ℝ)| ≤ Real.exp (height a) := by
    simpa only [Complex.norm_ratCast] using h
  exact (Real.log_le_iff_le_exp (abs_pos.mpr (by exact_mod_cast ha))).mpr h'

end P931.UpstreamRadical

#print axioms P931.UpstreamRadical.rat_height_lower
