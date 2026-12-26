module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Arithmetic of the shared-mark degree window

The parameters are integers so that the Riemann--Hurwitz budgets can
be used without truncated subtraction. This module proves the counting
part of the degree window and its endpoint saturation. It does NOT
construct the counts from rational maps; those facts belong to the
future curve/divisor layer.
-/

namespace Conjectures.Erdos.P931

/-- Counting data of a pair of marked maps.

* \`shared\`, \`earlyOnly\`, \`lateOnly\` count distinct geometric points.
* \`k*M\` and \`l*D\` are the counts with multiplicity.
* The finite ramification budgets come from genus zero and a common
  pole set of cardinality \`b\`.
* The two exclusive sets have total cardinality at most \`2-b\`.

This structure states only the arithmetic hypotheses, not the
existence of geometric maps that realize them.
-/
structure MarkBudget where
  k : ℤ
  l : ℤ
  M : ℤ
  D : ℤ
  b : ℤ
  shared : ℤ
  earlyOnly : ℤ
  lateOnly : ℤ
  earlyOnly_nonneg : 0 ≤ earlyOnly
  lateOnly_nonneg : 0 ≤ lateOnly
  early_capacity : shared + earlyOnly ≤ k * M
  late_capacity : shared + lateOnly ≤ l * D
  early_ramification : k * M - shared - earlyOnly ≤ M + b - 2
  late_ramification : l * D - shared - lateOnly ≤ D + b - 2
  exclusive_budget : earlyOnly + lateOnly ≤ 2 - b

namespace MarkBudget

/-- The two inequalities bounding the degree ratio, expressed without
division. Source: the Riemann--Hurwitz interval in INTEGRATION.md §1.2. -/
theorem degreeWindow (B : MarkBudget) :
    (B.k - 1) * B.M ≤ B.l * B.D ∧
    (B.l - 1) * B.D ≤ B.k * B.M := by
  have h₁ : (B.k - 1) * B.M = B.k * B.M - B.M := by ring
  have h₂ : (B.l - 1) * B.D = B.l * B.D - B.D := by ring
  constructor
  · rw [h₁]
    linarith only [B.early_ramification, B.late_capacity,
      B.exclusive_budget, B.lateOnly_nonneg]
  · rw [h₂]
    linarith only [B.late_ramification, B.early_capacity,
      B.exclusive_budget, B.earlyOnly_nonneg]

/-- At the upper ratio endpoint every early mark is shared and
simple, and the late finite ramification budget is exhausted. The
counting formulation records the exact cardinalities/equalities:
the conversion to simplicity at every point belongs to the geometric
layer. -/
theorem upperEndpoint (B : MarkBudget)
    (h : (B.l - 1) * B.D = B.k * B.M) :
    B.earlyOnly = 0 ∧
    B.lateOnly = 2 - B.b ∧
    B.shared = B.k * B.M ∧
    B.l * B.D - B.shared - B.lateOnly = B.D + B.b - 2 := by
  have h₀ : B.l * B.D - B.D = B.k * B.M := by
    calc
      B.l * B.D - B.D = (B.l - 1) * B.D := by ring
      _ = B.k * B.M := h
  have he : B.earlyOnly = 0 := by
    linarith only [h₀, B.early_capacity, B.late_ramification,
      B.exclusive_budget, B.earlyOnly_nonneg]
  have hf : B.lateOnly = 2 - B.b := by
    linarith only [h₀, he, B.early_capacity, B.late_ramification,
      B.exclusive_budget]
  have hs : B.shared = B.k * B.M := by
    linarith only [h₀, he, hf, B.early_capacity, B.late_ramification]
  refine ⟨he, hf, hs, ?_⟩
  linarith only [h₀, hs, hf]

/-- At the lower ratio endpoint the reflected saturation holds. -/
theorem lowerEndpoint (B : MarkBudget)
    (h : (B.k - 1) * B.M = B.l * B.D) :
    B.lateOnly = 0 ∧
    B.earlyOnly = 2 - B.b ∧
    B.shared = B.l * B.D ∧
    B.k * B.M - B.shared - B.earlyOnly = B.M + B.b - 2 := by
  have h₀ : B.k * B.M - B.M = B.l * B.D := by
    calc
      B.k * B.M - B.M = (B.k - 1) * B.M := by ring
      _ = B.l * B.D := h
  have hf : B.lateOnly = 0 := by
    linarith only [h₀, B.late_capacity, B.early_ramification,
      B.exclusive_budget, B.lateOnly_nonneg]
  have he : B.earlyOnly = 2 - B.b := by
    linarith only [h₀, hf, B.late_capacity, B.early_ramification,
      B.exclusive_budget]
  have hs : B.shared = B.l * B.D := by
    linarith only [h₀, hf, he, B.late_capacity, B.early_ramification]
  refine ⟨hf, he, hs, ?_⟩
  linarith only [h₀, hs, he]

/-- With two common poles the discrepancy budget allows no
exclusive mark on either side. -/
theorem twoPoles (B : MarkBudget) (hb : B.b = 2) :
    B.earlyOnly = 0 ∧ B.lateOnly = 0 := by
  constructor
  · linarith only [hb, B.exclusive_budget,
      B.earlyOnly_nonneg, B.lateOnly_nonneg]
  · linarith only [hb, B.exclusive_budget,
      B.earlyOnly_nonneg, B.lateOnly_nonneg]

end MarkBudget

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.MarkBudget.degreeWindow
#print axioms Conjectures.Erdos.P931.MarkBudget.upperEndpoint
#print axioms Conjectures.Erdos.P931.MarkBudget.lowerEndpoint
#print axioms Conjectures.Erdos.P931.MarkBudget.twoPoles

