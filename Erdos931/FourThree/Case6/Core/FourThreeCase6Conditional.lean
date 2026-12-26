module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Q1Core
public import Erdos931.FourThree.FourThreeBridgeCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- Formula matching the original case6IsRow, separated from the
computational enumeration and its proof. -/
def case6SourceRowPred (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 10 ∧ m < 5 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (6 + r) * x + (3 + (if mid then 2 * m + 0 else 4 - m)) * y < 19

def case6SourceRowEntry (i r m : ℕ) (mid : Bool) (x y c f : ℕ) (a : Col 19) : ℤ :=
  bridgeRowEntry 19 4 i r m mid x y c f a.u a.v a.s a.t

noncomputable def case6Weight (a : Fin case6LowList.length) : ℚ :=
  (case6LowCoeff a : ℚ) / (case6TopCoeff : ℚ)

/-- The normalized actual case6 row contract. This is still in the
integer-entry Bernstein row coordinates, not the raw Taylor coordinates. -/
def Case6RowChecks (w : Fin case6LowList.length → ℚ) : Prop :=
  ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
    case6SourceRowPred i r m mid x y c f →
      (∑ a : Fin case6LowList.length, w a *
        (case6SourceRowEntry i r m mid x y c f (case6LowCol a) : ℚ)) +
        (case6SourceRowEntry i r m mid x y c f case6Top : ℚ) = 0

/-- This bridge depends only on the actual witness columns and literal
integer-entry formula. Its premise is the source-bound integer theorem
which the repetitive data-checking line must prove. -/
theorem case6Normalization_of_integerRows (h :
    ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
      case6SourceRowPred i r m mid x y c f →
      (∑ a : Fin case6LowList.length, case6LowCoeff a *
        case6SourceRowEntry i r m mid x y c f (case6LowCol a)) +
        case6TopCoeff * case6SourceRowEntry i r m mid x y c f case6Top = 0) :
    Case6RowChecks case6Weight := by
  intro i r m mid x y c f hp
  exact bridgeNormalizeRow case6LowCoeff
    (fun a => case6SourceRowEntry i r m mid x y c f (case6LowCol a))
    case6TopCoeff (case6SourceRowEntry i r m mid x y c f case6Top)
    (ne_of_gt case6TopCoeff_pos) (h i r m mid x y c f hp)

/-- Bounds needed by the actual enumeration, proved from the row predicate
alone. In particular no actual row can be missed by the finite ranges. -/
theorem case6SourceRowBounds {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case6SourceRowPred i r m mid x y c f) :
    x < 3 ∧ y < 5 ∧ f < 5 ∧ c < 10 := by
  unfold case6SourceRowPred at h
  obtain ⟨_, _, _, hx, hy, _, hwt⟩ := h
  have hxle : 6*x ≤ (6+r)*x := Nat.mul_le_mul_right x (by omega)
  have hyle : 3*y ≤ (3+(if mid then 2*m+0 else 4-m))*y :=
    Nat.mul_le_mul_right y (by omega)
  have hsmall : c + 2*f + 6*x + 3*y < 19 := by omega
  omega

#print axioms case6TopCoeff_pos
#print axioms case6Normalization_of_integerRows
#print axioms case6SourceRowBounds

end Conjectures.Erdos.P931.FourThree