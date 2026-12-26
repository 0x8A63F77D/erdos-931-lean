module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4Witness
public import Erdos931.FourThree.FourThreeBridgeCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


def case4SourceRowPred (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 12 ∧ m < 6 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (5 + r) * x + (4 + (if mid then 2 * m + 1 else 5 - m)) * y < 21

def case4SourceRowEntry (i r m : ℕ) (mid : Bool) (x y c f : ℕ) (a : Col 21) : ℤ :=
  bridgeRowEntry 21 5 i r m mid x y c f a.u a.v a.s a.t

theorem case4TopCoeff_pos_cond : 0 < case4TopCoeff := by decide +kernel

noncomputable def case4Weight (a : Fin case4LowList.length) : ℚ :=
  (case4LowCoeff a : ℚ) / (case4TopCoeff : ℚ)

def Case4RowChecks (w : Fin case4LowList.length → ℚ) : Prop :=
  ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
    case4SourceRowPred i r m mid x y c f →
      (∑ a : Fin case4LowList.length, w a *
        (case4SourceRowEntry i r m mid x y c f (case4LowCol a) : ℚ)) +
        (case4SourceRowEntry i r m mid x y c f case4Top : ℚ) = 0

theorem case4Normalization_of_integerRows (h :
    ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
      case4SourceRowPred i r m mid x y c f →
      (∑ a : Fin case4LowList.length, case4LowCoeff a *
        case4SourceRowEntry i r m mid x y c f (case4LowCol a)) +
        case4TopCoeff * case4SourceRowEntry i r m mid x y c f case4Top = 0) :
    Case4RowChecks case4Weight := by
  intro i r m mid x y c f hp
  exact bridgeNormalizeRow case4LowCoeff
    (fun a => case4SourceRowEntry i r m mid x y c f (case4LowCol a))
    case4TopCoeff (case4SourceRowEntry i r m mid x y c f case4Top)
    (ne_of_gt case4TopCoeff_pos_cond) (h i r m mid x y c f hp)

theorem case4SourceRowBounds {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case4SourceRowPred i r m mid x y c f) :
    x < 4 ∧ y < 4 ∧ f < 6 ∧ c < 12 := by
  unfold case4SourceRowPred at h
  obtain ⟨_, _, _, hx, hy, _, hwt⟩ := h
  have hxle : 5 * x ≤ (5 + r) * x := Nat.mul_le_mul_right x (by omega)
  have hyle : 4 * y ≤ (4 + (if mid then 2 * m + 1 else 5 - m)) * y :=
    Nat.mul_le_mul_right y (by omega)
  have hsmall : c + 2 * f + 5 * x + 4 * y < 21 := by omega
  omega

#print axioms case4TopCoeff_pos_cond
#print axioms case4Normalization_of_integerRows
#print axioms case4SourceRowBounds

end Conjectures.Erdos.P931.FourThree
