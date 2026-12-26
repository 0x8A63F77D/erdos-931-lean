module
public import Conjectures.Erdos.P931.LowerEndpointTables
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Analytic interpretation of the exact cutoff inequalities

The thirty-term rational sum is a genuine lower bound for exp. For each
of the nine listed starting pairs the strict inequality follows without
numerical logarithms. The strict slope condition propagates it to all
larger L at that fixed q. The separate induction in q, and the geometric
orthogonal-projection proof of (L1), are not asserted by this module.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators

theorem expLower_le_exp (x : ℚ) (hx : 0≤x) :
    (expLower x:ℝ) ≤ Real.exp (x:ℝ) := by
  have hx' : (0:ℝ)≤(x:ℝ) := by exact_mod_cast hx
  unfold expLower
  have hc :
      ((∑ j ∈ Finset.range 30, x^j/(j.factorial:ℚ) : ℚ):ℝ) =
        ∑ j ∈ Finset.range 30, (x:ℝ)^j/(j.factorial:ℝ) := by
    simp only [Rat.cast_sum,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]
  rw [hc]
  exact Real.sum_le_exp_of_nonneg hx' 30

theorem lateZ_pos {q : ℕ} (hq : 0<q) : 0<lateZ q := by
  unfold lateZ
  rw [binom_eq_choose]
  exact Nat.choose_pos (by omega)

theorem cutoffRHS_pos {q L : ℕ} (hq : 0<q) (hL : 0<L) :
    (0:ℝ)<(cutoffRHS q L:ℝ) := by
  have hz := lateZ_pos hq
  have hq' : (0:ℚ)<(q:ℚ) := by exact_mod_cast hq
  have hL' : (0:ℚ)<(L:ℚ) := by exact_mod_cast hL
  have hz' : (0:ℚ)<(lateZ q:ℚ) := by exact_mod_cast hz
  have h : 0<cutoffRHS q L := by unfold cutoffRHS; positivity
  exact_mod_cast h

/-- The rational certificate implies the claimed strict exponential
inequality at the listed starting length. -/
theorem cutoff_exp_strict (q L : ℕ) (h : (q,L) ∈ cutoffRows) :
    (cutoffRHS q L:ℝ) < Real.exp (cutoffExponent q L:ℝ) := by
  obtain ⟨_,_,_,hnn,hlt⟩ := cutoff_facts q L h
  have hlt' : (cutoffRHS q L:ℝ)<(expLower (cutoffExponent q L):ℝ) :=
    by exact_mod_cast hlt
  exact hlt'.trans_le (expLower_le_exp _ hnn)

/-- Propagate a checked cutoff at a fixed q using exp(t) ≥ 1+t,
which is the multiplicative form of the slope comparison in the paper. -/
theorem fixedCutoff_exp_strict (q L₀ L : ℕ)
    (hrow : (q,L₀) ∈ cutoffRows) (hL : L₀≤L) :
    (cutoffRHS q L:ℝ)<Real.exp (cutoffExponent q L:ℝ) := by
  obtain ⟨hq,hL₀,hslope,_,_⟩ := cutoff_facts q L₀ hrow
  have hL₀R : (0:ℝ)<(L₀:ℝ) := by exact_mod_cast hL₀
  have hLR : (0:ℝ)<(L:ℝ) := by exact_mod_cast (hL₀.trans_le hL)
  have hs : (1:ℝ)/(L₀:ℝ)<(cutoffSlope q:ℝ) := by
    have hcast : ∀ a b : ℚ, a<b → (a:ℝ)<(b:ℝ) :=
      fun _ _ h => Rat.cast_lt.mpr h
    have hc := hcast _ _ hslope
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hc
  have hdelta : (0:ℝ)≤(L:ℝ)-(L₀:ℝ) := sub_nonneg.mpr (by exact_mod_cast hL)
  have hprod := mul_le_mul_of_nonneg_left hs.le hdelta
  have hratio :
      (L:ℝ)/(L₀:ℝ) =
        1+((L:ℝ)-(L₀:ℝ))*(1/(L₀:ℝ)) := by
    field_simp [hL₀R.ne']
    ring
  have hratio' :
      (L:ℝ)/(L₀:ℝ) ≤ Real.exp (((L:ℝ)-(L₀:ℝ))*(cutoffSlope q:ℝ)) := by
    rw [hratio]
    calc
      _ ≤ 1+((L:ℝ)-(L₀:ℝ))*(cutoffSlope q:ℝ) := by linarith only [hprod]
      _ ≤ _ := by
        simpa only [add_comm] using (Real.add_one_le_exp (((L:ℝ)-(L₀:ℝ))*(cutoffSlope q:ℝ)))
  have he : cutoffExponent q L =
      cutoffExponent q L₀+((L:ℚ)-(L₀:ℚ))*cutoffSlope q := by
    unfold cutoffExponent
    ring
  have heR : (cutoffExponent q L:ℝ) =
      (cutoffExponent q L₀:ℝ)+((L:ℝ)-(L₀:ℝ))*(cutoffSlope q:ℝ) := by
    have hh := congrArg (fun x : ℚ => (x:ℝ)) he
    simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_natCast,Rat.cast_mul] using hh
  have hL₀Q : (L₀:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hL₀)
  have hqQ : (q:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hR : cutoffRHS q L = cutoffRHS q L₀*((L:ℚ)/(L₀:ℚ)) := by
    unfold cutoffRHS
    field_simp [hL₀Q,hqQ]
  have hRR : (cutoffRHS q L:ℝ) =
      (cutoffRHS q L₀:ℝ)*((L:ℝ)/(L₀:ℝ)) := by
    have hh := congrArg (fun x : ℚ => (x:ℝ)) hR
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast] using hh
  have hratioPos : (0:ℝ)<(L:ℝ)/(L₀:ℝ) := div_pos hLR hL₀R
  calc
    _ = (cutoffRHS q L₀:ℝ)*((L:ℝ)/(L₀:ℝ)) := hRR
    _ < Real.exp (cutoffExponent q L₀:ℝ)*((L:ℝ)/(L₀:ℝ)) :=
      mul_lt_mul_of_pos_right (cutoff_exp_strict q L₀ hrow) hratioPos
    _ ≤ Real.exp (cutoffExponent q L₀:ℝ)*
        Real.exp (((L:ℝ)-(L₀:ℝ))*(cutoffSlope q:ℝ)) :=
      mul_le_mul_of_nonneg_left hratio' (Real.exp_pos _).le
    _ = Real.exp (cutoffExponent q L:ℝ) := by
      rw [heR,Real.exp_add]

/-- This is the actual contradiction to the reciprocal form of (L1)
for the listed q, propagated to every length beyond its cutoff. -/
theorem fixedCutoff_contradicts_L1 (q L₀ L : ℕ)
    (hrow : (q,L₀) ∈ cutoffRows) (hL : L₀≤L)
    (hL1 : (1:ℝ)/(cutoffRHS q L:ℝ)≤Real.exp (-(cutoffExponent q L:ℝ))) :
    False := by
  obtain ⟨hq,hL₀,_,_,_⟩ := cutoff_facts q L₀ hrow
  have hpos := cutoffRHS_pos hq (hL₀.trans_le hL)
  have hlt := one_div_lt_one_div_of_lt hpos (fixedCutoff_exp_strict q L₀ L hrow hL)
  rw [Real.exp_neg] at hL1
  have hlt' : (Real.exp (cutoffExponent q L:ℝ))⁻¹ < (1:ℝ)/(cutoffRHS q L:ℝ) := by
    simpa only [one_div] using hlt
  exact (not_le_of_gt hlt') hL1

end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.expLower_le_exp
#print axioms Conjectures.Erdos.P931.LowerEndpoint.cutoff_exp_strict
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fixedCutoff_exp_strict
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fixedCutoff_contradicts_L1
