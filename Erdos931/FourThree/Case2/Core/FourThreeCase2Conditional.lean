module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Witness
public import Erdos931.FourThree.FourThreeBridgeCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- Formula matching the original case2IsRow, separated from the
computational enumeration and its proof. -/
def case2SourceRowPred (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 9 ∧ m < 7 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (3 + r) * x + (4 + (if mid then 2 * m + 0 else 6 - m)) * y < 16

def case2SourceRowEntry (i r m : ℕ) (mid : Bool) (x y c f : ℕ) (a : Col 16) : ℤ :=
  bridgeRowEntry 16 6 i r m mid x y c f a.u a.v a.s a.t

theorem case2TopCoeff_pos : 0 < case2TopCoeff := by decide +kernel

noncomputable def case2Weight (a : Fin case2LowList.length) : ℚ :=
  (case2LowCoeff a : ℚ) / (case2TopCoeff : ℚ)

/-- The normalized actual case2 row contract. This is still in the
integer-entry Bernstein row coordinates, not the raw Taylor coordinates. -/
def Case2RowChecks (w : Fin case2LowList.length → ℚ) : Prop :=
  ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
    case2SourceRowPred i r m mid x y c f →
      (∑ a : Fin case2LowList.length, w a *
        (case2SourceRowEntry i r m mid x y c f (case2LowCol a) : ℚ)) +
        (case2SourceRowEntry i r m mid x y c f case2Top : ℚ) = 0

/-- This bridge depends only on the actual witness columns and literal
integer-entry formula. Its premise is the source-bound integer theorem
which the repetitive data-checking line must prove. -/
theorem case2Normalization_of_integerRows (h :
    ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
      case2SourceRowPred i r m mid x y c f →
      (∑ a : Fin case2LowList.length, case2LowCoeff a *
        case2SourceRowEntry i r m mid x y c f (case2LowCol a)) +
        case2TopCoeff * case2SourceRowEntry i r m mid x y c f case2Top = 0) :
    Case2RowChecks case2Weight := by
  intro i r m mid x y c f hp
  exact bridgeNormalizeRow case2LowCoeff
    (fun a => case2SourceRowEntry i r m mid x y c f (case2LowCol a))
    case2TopCoeff (case2SourceRowEntry i r m mid x y c f case2Top)
    (ne_of_gt case2TopCoeff_pos) (h i r m mid x y c f hp)

/-- Bounds needed by the actual enumeration, proved from the row predicate
alone. In particular no actual row can be missed by the finite ranges. -/
theorem case2SourceRowBounds {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case2SourceRowPred i r m mid x y c f) :
    x < 4 ∧ y < 4 ∧ f < 5 ∧ c < 9 := by
  unfold case2SourceRowPred at h
  obtain ⟨_, _, _, hx, hy, _, hwt⟩ := h
  have hxle : 3*x ≤ (3+r)*x := Nat.mul_le_mul_right x (by omega)
  have hyle : 4*y ≤ (4+(if mid then 2*m+0 else 6-m))*y :=
    Nat.mul_le_mul_right y (by omega)
  have hsmall : c + 2*f + 3*x + 4*y < 16 := by omega
  omega

#print axioms case2TopCoeff_pos
#print axioms case2Normalization_of_integerRows
#print axioms case2SourceRowBounds

end Conjectures.Erdos.P931.FourThree