module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7Witness
public import Erdos931.FourThree.FourThreeBridgeCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


def case7SourceRowPred (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 12 ∧ m < 6 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (6 + r) * x + (3 + (if mid then 2 * m + 1 else 5 - m)) * y < 21

def case7SourceRowEntry (i r m : ℕ) (mid : Bool) (x y c f : ℕ) (a : Col 21) : ℤ :=
  bridgeRowEntry 21 5 i r m mid x y c f a.u a.v a.s a.t

theorem case7TopCoeff_pos_cond : 0 < case7TopCoeff := by decide +kernel

noncomputable def case7Weight (a : Fin case7LowList.length) : ℚ :=
  (case7LowCoeff a : ℚ) / (case7TopCoeff : ℚ)

def Case7RowChecks (w : Fin case7LowList.length → ℚ) : Prop :=
  ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
    case7SourceRowPred i r m mid x y c f →
      (∑ a : Fin case7LowList.length, w a *
        (case7SourceRowEntry i r m mid x y c f (case7LowCol a) : ℚ)) +
        (case7SourceRowEntry i r m mid x y c f case7Top : ℚ) = 0

theorem case7Normalization_of_integerRows (h :
    ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
      case7SourceRowPred i r m mid x y c f →
      (∑ a : Fin case7LowList.length, case7LowCoeff a *
        case7SourceRowEntry i r m mid x y c f (case7LowCol a)) +
        case7TopCoeff * case7SourceRowEntry i r m mid x y c f case7Top = 0) :
    Case7RowChecks case7Weight := by
  intro i r m mid x y c f hp
  exact bridgeNormalizeRow case7LowCoeff
    (fun a => case7SourceRowEntry i r m mid x y c f (case7LowCol a))
    case7TopCoeff (case7SourceRowEntry i r m mid x y c f case7Top)
    (ne_of_gt case7TopCoeff_pos_cond) (h i r m mid x y c f hp)

theorem case7SourceRowBounds {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case7SourceRowPred i r m mid x y c f) :
    x < 3 ∧ y < 5 ∧ f < 6 ∧ c < 12 := by
  unfold case7SourceRowPred at h
  obtain ⟨_, _, _, hx, hy, _, hwt⟩ := h
  have hxle : 6 * x ≤ (6 + r) * x := Nat.mul_le_mul_right x (by omega)
  have hyle : 3 * y ≤ (3 + (if mid then 2 * m + 1 else 5 - m)) * y :=
    Nat.mul_le_mul_right y (by omega)
  have hsmall : c + 2 * f + 6 * x + 3 * y < 21 := by omega
  omega

#print axioms case7TopCoeff_pos_cond
#print axioms case7Normalization_of_integerRows
#print axioms case7SourceRowBounds

end Conjectures.Erdos.P931.FourThree
