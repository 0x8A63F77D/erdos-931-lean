module
public import Conjectures.Erdos.P931.SlopeMargins
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact slope-cell coverage without numerical matrix proof.
The checker verifies only contiguous open intervals and singleton seams.
Integer seams are intentionally left to the separate integer theorem. -/
namespace Conjectures.Erdos.P931
noncomputable section

structure FrozenGridCell where
  k : ℕ
  l : ℕ
  left : ℚ
  right : ℚ
  n : ℕ
  A : ℕ
  B : ℕ
  deriving DecidableEq

def gridChainCheck (all : List FrozenGridCell) (hi lo : ℚ) : List FrozenGridCell → Bool
  | [] => decide (lo=hi)
  | c::cs =>
      decide (c.left=lo) &&
      (decide (c.left<c.right) &&
      ((decide (c.right=hi ∨ c.right.den=1) ||
        all.any (fun d => decide (d.left=c.right ∧ d.right=c.right))) &&
        gridChainCheck all hi c.right cs))

theorem gridChainCheck_sound (all : List FrozenGridCell)
    (hi lo z : ℚ) (xs : List FrozenGridCell)
    (hsub : ∀ c∈xs,c∈all)
    (hc : gridChainCheck all hi lo xs=true)
    (hl : lo<z) (hr : z<hi) (hnt : z.den≠1) :
    ∃ c∈all, InSlopeCell c.left c.right z := by
  induction xs generalizing lo with
  | nil =>
    simp [gridChainCheck] at hc
    linarith
  | cons c cs ih =>
    simp only [gridChainCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨ha,hb,hs,ht⟩ := hc
    rcases lt_trichotomy z c.right with hlt|he|hgt
    · exact ⟨c,hsub c (by simp),Or.inl ⟨ha ▸ hl,hlt⟩⟩
    · have hnot : ¬(c.right=hi ∨ c.right.den=1) := by
        rw [← he]
        exact not_or_intro (ne_of_lt hr) hnt
      have hh : all.any (fun d => decide (d.left=c.right ∧ d.right=c.right))=true := by
        rcases Bool.or_eq_true_iff.mp hs with h|h
        · exact (hnot (of_decide_eq_true h)).elim
        · exact h
      obtain ⟨d,hd,hde⟩ := List.any_eq_true.mp hh
      have hc' := of_decide_eq_true hde
      exact ⟨d,hd,Or.inr ⟨hc'.1.trans hc'.2.symm,he.trans hc'.1.symm⟩⟩
    · exact ih c.right (fun d hd=>hsub d (by simp [hd])) ht hgt

#print axioms gridChainCheck_sound
end
end Conjectures.Erdos.P931
