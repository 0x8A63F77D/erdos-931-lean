module
public import Erdos931.FourThree.First.Core.FourThreeFirstWitness
public import Erdos931.FourThree.FourThreeBridgeCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- Formula matching the original firstIsRow, separated from the
computational enumeration and its proof. -/
def firstSourceRowPred (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 9 ∧ m < 7 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (2 + r) * x + (4 + (if mid then 2 * m + 1 else 6 - m)) * y < 15

def firstSourceRowEntry (i r m : ℕ) (mid : Bool) (x y c f : ℕ) (a : Col 15) : ℤ :=
  bridgeRowEntry 15 6 i r m mid x y c f a.u a.v a.s a.t

theorem firstTopCoeff_pos : 0 < firstTopCoeff := by decide +kernel

noncomputable def firstWeight (a : Fin firstLowList.length) : ℚ :=
  (firstLowCoeff a : ℚ) / (firstTopCoeff : ℚ)

/-- The normalized actual first-case row contract. This is still in the
integer-entry Bernstein row coordinates, not the raw Taylor coordinates. -/
def FirstRowChecks (w : Fin firstLowList.length → ℚ) : Prop :=
  ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
    firstSourceRowPred i r m mid x y c f →
      (∑ a : Fin firstLowList.length, w a *
        (firstSourceRowEntry i r m mid x y c f (firstLowCol a) : ℚ)) +
        (firstSourceRowEntry i r m mid x y c f firstTop : ℚ) = 0

/-- This bridge depends only on the actual witness columns and literal
integer-entry formula. Its premise is the source-bound integer theorem
which the repetitive data-checking line must prove. -/
theorem firstNormalization_of_integerRows (h :
    ∀ i r m : ℕ, ∀ mid : Bool, ∀ x y c f : ℕ,
      firstSourceRowPred i r m mid x y c f →
      (∑ a : Fin firstLowList.length, firstLowCoeff a *
        firstSourceRowEntry i r m mid x y c f (firstLowCol a)) +
        firstTopCoeff * firstSourceRowEntry i r m mid x y c f firstTop = 0) :
    FirstRowChecks firstWeight := by
  intro i r m mid x y c f hp
  exact bridgeNormalizeRow firstLowCoeff
    (fun a => firstSourceRowEntry i r m mid x y c f (firstLowCol a))
    firstTopCoeff (firstSourceRowEntry i r m mid x y c f firstTop)
    (ne_of_gt firstTopCoeff_pos) (h i r m mid x y c f hp)

/-- Bounds needed by the actual enumeration, proved from the row predicate
alone. In particular no actual row can be missed by the finite ranges. -/
theorem firstSourceRowBounds {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : firstSourceRowPred i r m mid x y c f) :
    x < 6 ∧ y < 4 ∧ f < 5 ∧ c < 9 := by
  unfold firstSourceRowPred at h
  obtain ⟨_, _, _, hx, hy, _, hwt⟩ := h
  have hxle : 2*x ≤ (2+r)*x := Nat.mul_le_mul_right x (by omega)
  have hyle : 4*y ≤ (4+(if mid then 2*m+1 else 6-m))*y :=
    Nat.mul_le_mul_right y (by omega)
  have hsmall : c + 2*f + 2*x + 4*y < 15 := by omega
  omega

#print axioms firstTopCoeff_pos
#print axioms firstNormalization_of_integerRows
#print axioms firstSourceRowBounds

end Conjectures.Erdos.P931.FourThree
