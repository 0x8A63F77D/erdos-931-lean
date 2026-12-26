module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5Witness
public import Erdos931.FourThree.FourThreeBridgeCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


def case5SourceRowPred (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 11 ∧ m < 7 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (4 + r) * x + (3 + (if mid then 2 * m + 0 else 6 - m)) * y < 18

def case5SourceRowEntry (i r m : ℕ) (mid : Bool) (x y c f : ℕ) (a : Col 18) : ℤ :=
  bridgeRowEntry 18 6 i r m mid x y c f a.u a.v a.s a.t

theorem case5TopCoeff_pos_cond : 0 < case5TopCoeff := by decide +kernel

noncomputable def case5Weight (a : Fin case5LowList.length) : ℚ :=
  (case5LowCoeff a : ℚ) / (case5TopCoeff : ℚ)

def Case5RowChecks (w : Fin case5LowList.length → ℚ) : Prop :=
  ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
    case5SourceRowPred i r m mid x y c f →
      (∑ a : Fin case5LowList.length, w a *
        (case5SourceRowEntry i r m mid x y c f (case5LowCol a) : ℚ)) +
        (case5SourceRowEntry i r m mid x y c f case5Top : ℚ) = 0

theorem case5Normalization_of_integerRows (h :
    ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
      case5SourceRowPred i r m mid x y c f →
      (∑ a : Fin case5LowList.length, case5LowCoeff a *
        case5SourceRowEntry i r m mid x y c f (case5LowCol a)) +
        case5TopCoeff * case5SourceRowEntry i r m mid x y c f case5Top = 0) :
    Case5RowChecks case5Weight := by
  intro i r m mid x y c f hp
  exact bridgeNormalizeRow case5LowCoeff
    (fun a => case5SourceRowEntry i r m mid x y c f (case5LowCol a))
    case5TopCoeff (case5SourceRowEntry i r m mid x y c f case5Top)
    (ne_of_gt case5TopCoeff_pos_cond) (h i r m mid x y c f hp)

theorem case5SourceRowBounds {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case5SourceRowPred i r m mid x y c f) :
    x < 4 ∧ y < 5 ∧ f < 6 ∧ c < 11 := by
  unfold case5SourceRowPred at h
  obtain ⟨_, _, _, hx, hy, _, hwt⟩ := h
  have hxle : 4 * x ≤ (4 + r) * x := Nat.mul_le_mul_right x (by omega)
  have hyle : 3 * y ≤ (3 + (if mid then 2 * m + 0 else 6 - m)) * y :=
    Nat.mul_le_mul_right y (by omega)
  have hsmall : c + 2 * f + 4 * x + 3 * y < 18 := by omega
  omega

#print axioms case5TopCoeff_pos_cond
#print axioms case5Normalization_of_integerRows
#print axioms case5SourceRowBounds

end Conjectures.Erdos.P931.FourThree
