module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Witness
public import Erdos931.FourThree.FourThreeBridgeCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- Formula matching the original case3IsRow, separated from the
computational enumeration and its proof. -/
def case3SourceRowPred (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 11 ∧ m < 6 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (4 + r) * x + (5 + (if mid then 2 * m + 0 else 5 - m)) * y < 20

def case3SourceRowEntry (i r m : ℕ) (mid : Bool) (x y c f : ℕ) (a : Col 20) : ℤ :=
  bridgeRowEntry 20 5 i r m mid x y c f a.u a.v a.s a.t

theorem case3TopCoeff_pos : 0 < case3TopCoeff := by decide +kernel

noncomputable def case3Weight (a : Fin case3LowList.length) : ℚ :=
  (case3LowCoeff a : ℚ) / (case3TopCoeff : ℚ)

/-- The normalized actual case3 row contract. This is still in the
integer-entry Bernstein row coordinates, not the raw Taylor coordinates. -/
def Case3RowChecks (w : Fin case3LowList.length → ℚ) : Prop :=
  ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
    case3SourceRowPred i r m mid x y c f →
      (∑ a : Fin case3LowList.length, w a *
        (case3SourceRowEntry i r m mid x y c f (case3LowCol a) : ℚ)) +
        (case3SourceRowEntry i r m mid x y c f case3Top : ℚ) = 0

/-- This bridge depends only on the actual witness columns and literal
integer-entry formula. Its premise is the source-bound integer theorem
which the repetitive data-checking line must prove. -/
theorem case3Normalization_of_integerRows (h :
    ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
      case3SourceRowPred i r m mid x y c f →
      (∑ a : Fin case3LowList.length, case3LowCoeff a *
        case3SourceRowEntry i r m mid x y c f (case3LowCol a)) +
        case3TopCoeff * case3SourceRowEntry i r m mid x y c f case3Top = 0) :
    Case3RowChecks case3Weight := by
  intro i r m mid x y c f hp
  exact bridgeNormalizeRow case3LowCoeff
    (fun a => case3SourceRowEntry i r m mid x y c f (case3LowCol a))
    case3TopCoeff (case3SourceRowEntry i r m mid x y c f case3Top)
    (ne_of_gt case3TopCoeff_pos) (h i r m mid x y c f hp)

/-- Bounds needed by the actual enumeration, proved from the row predicate
alone. In particular no actual row can be missed by the finite ranges. -/
theorem case3SourceRowBounds {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case3SourceRowPred i r m mid x y c f) :
    x < 4 ∧ y < 4 ∧ f < 6 ∧ c < 11 := by
  unfold case3SourceRowPred at h
  obtain ⟨_, _, _, hx, hy, _, hwt⟩ := h
  have hxle : 4*x ≤ (4+r)*x := Nat.mul_le_mul_right x (by omega)
  have hyle : 5*y ≤ (5+(if mid then 2*m+0 else 5-m))*y :=
    Nat.mul_le_mul_right y (by omega)
  have hsmall : c + 2*f + 4*x + 5*y < 20 := by omega
  omega

#print axioms case3TopCoeff_pos
#print axioms case3Normalization_of_integerRows
#print axioms case3SourceRowBounds

end Conjectures.Erdos.P931.FourThree