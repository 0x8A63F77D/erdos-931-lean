module
public import Erdos931.Geometry.Comparable.ComparableSinglePoleLong
public import Mathlib.Analysis.Polynomial.Basic

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial Filter Asymptotics Bornology
open scoped Topology

/-- Preserve the order of the original positive starts even though the
marked intervals are made positive by negating the target coordinates. -/
@[expose] def comparableNegativeOrderedEscape (p g : ℂ[X]) (k : ℕ) : Prop :=
  ∀ R : ℝ,∃ z : ℂ,∃ u v : ℝ,
    0<u ∧ u+k≤v ∧ R<v ∧ p.eval z=-(u:ℂ) ∧ g.eval z=-(v:ℂ)

/-- The quotient of equal-degree polynomials converges at complex
infinity to the actual leading coefficient quotient. -/
theorem comparable_polynomial_ratio_tendsto (p g : ℂ[X])
    (hdeg : p.natDegree=g.natDegree) :
    Tendsto (fun z=>g.eval z/p.eval z) (cobounded ℂ)
      (𝓝 (g.leadingCoeff/p.leadingCoeff)) := by
  have E := (isEquivalent_cobounded_leading_monomial (P:=g)).div
    (isEquivalent_cobounded_leading_monomial (P:=p))
  have h : (fun z : ℂ=>(g.leadingCoeff*z^g.natDegree)/(p.leadingCoeff*z^p.natDegree)) =ᶠ[cobounded ℂ]
      (fun _=>g.leadingCoeff/p.leadingCoeff) := by
    filter_upwards [(tendsto_norm_cobounded_atTop (E:=ℂ)).eventually_gt_atTop 0] with z hz
    have hn := norm_pos_iff.mp hz
    rw [← hdeg,mul_div_mul_right _ _ (pow_ne_zero _ hn)] -- reversed degree below
  exact (E.congr_right h).tendsto_const

/-- Actual ordered escape implies a real leading ratio at least one;
the parameter z is not assumed real. -/
theorem comparable_leading_ratio_ordered (p g : ℂ[X]) (hdeg : p.natDegree=g.natDegree)
    (k : ℕ) (hesc : comparableNegativeOrderedEscape p g k) :
    1≤(g.leadingCoeff/p.leadingCoeff).re ∧ (g.leadingCoeff/p.leadingCoeff).im=0 := by
  classical
  choose z u v hp ho hv hP hG using fun n : ℕ=>hesc (n:ℝ)
  have hz : Tendsto z atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    apply tendsto_atTop.mpr
    intro R
    have hb : BddAbove ((fun w : ℂ=>‖g.eval w‖) '' Metric.closedBall (0:ℂ) R) :=
      (isCompact_closedBall _ _).bddAbove_image (g.continuous.norm.continuousOn)
    obtain ⟨B,hB⟩ := hb
    obtain ⟨N,hN⟩ := exists_nat_gt B
    filter_upwards [eventually_ge_atTop N] with n hn
    by_contra! hlt
    have hball : z n∈Metric.closedBall (0:ℂ) R := by simpa [Metric.mem_closedBall,dist_zero_right] using hlt.le
    have hbound := hB (Set.mem_image_of_mem (fun w : ℂ=>‖g.eval w‖) hball)
    have hnonneg : 0≤v n := by
      have hh : 0≤(n:ℝ) := Nat.cast_nonneg _
      linarith only [hh,hv n]
    rw [hG n,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnonneg] at hbound
    have hn' : (N:ℝ)≤n := by exact_mod_cast hn
    linarith only [hbound,hN,hn',hv n]
  have hlim := (comparable_polynomial_ratio_tendsto p g hdeg).comp hz
  have hr (n : ℕ) : g.eval (z n)/p.eval (z n)=((v n/u n:ℝ):ℂ) := by simp [hG n,hP n,Complex.ofReal_div]
  have hlimRe := Complex.continuous_re.tendsto (g.leadingCoeff/p.leadingCoeff) |>.comp hlim
  have hlimIm := Complex.continuous_im.tendsto (g.leadingCoeff/p.leadingCoeff) |>.comp hlim
  refine ⟨ge_of_tendsto' hlimRe (fun n=>?_ ),?_⟩
  · change 1≤(g.eval (z n)/p.eval (z n)).re
    rw [hr,Complex.ofReal_re]
    apply (le_div_iff₀ (hp n)).mpr
    have hk : 0≤(k:ℝ) := Nat.cast_nonneg _
    linarith only [ho n,hk]
  · have hi : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 (g.leadingCoeff/p.leadingCoeff).im) := by
      apply hlimIm.congr'
      filter_upwards with n
      change (g.eval (z n)/p.eval (z n)).im=0
      rw [hr,Complex.ofReal_im]
    exact tendsto_nhds_unique hi tendsto_const_nhds

/-- The two trivial translations from the complete-extreme case
contradict the original positive disjoint-block relation. -/
theorem comparable_escape_not_translation (p g : ℂ[X]) (k : ℕ)
    (hk : 3≤k) (hesc : comparableNegativeOrderedEscape p g k)
    (b : ℂ) (hb : b∈({0,-1}:Finset ℂ)) : g≠p+C b := by
  intro h
  obtain ⟨z,u,v,hu,hov,hv,hp,hg⟩ := hesc 0
  rw [h,eval_add,eval_C,hp] at hg
  have he := congrArg Complex.re hg
  simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re] at he
  have hk' : (3:ℝ)≤k := by exact_mod_cast hk
  have hbb : -1≤b.re := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl|rfl <;> norm_num
  linarith only [he,hov,hk',hbb]

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparable_polynomial_ratio_tendsto
#print axioms Conjectures.Erdos.P931.comparable_leading_ratio_ordered
#print axioms Conjectures.Erdos.P931.comparable_escape_not_translation
