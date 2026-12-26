module
public import Erdos931.FourThree.FourThreeParityGlue
public import Erdos931.FourThree.Case7.Core.FourThreeCase7Conditional
public import Erdos931.FourThree.Case7.Support.FourThreeCase7Support
public import Erdos931.FourThree.FourThreeZoom

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Finset
variable {K : Type*} [Field K] [CharZero K]

def case7FieldWeight (k : Fin case7LowList.length) : K := ((case7Weight k : ℚ) : K)

theorem case7BridgeWithTopSum {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (v : Option ι → R) :
    (∑ i ∈ withTop s, v i) = v none + ∑ i ∈ s, v (some i) := by
  simp only [withTop, Finset.sum, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_map, Function.comp_def]

theorem case7ScaledRows_of_normalized (h : Case7RowChecks case7Weight) :
    BridgeScaledRows 6 3 5 1 (withTop (Finset.univ : Finset (Fin case7LowList.length)))
      (plus (1 : K) case7FieldWeight) (plus case7Top case7LowCol) := by
  intro i hi r m hm mid x y hx hy cp c f hwt
  rw [Nat.add_comm 1 (2*m)] at hwt
  have h1 : (6 + r) ≤ (6 + r) * x := by
    have hx1 : 1 ≤ x := by omega
    have := Nat.mul_le_mul_left (6 + r) hx1
    simpa using this
  have h2 : 3 ≤ (3 + (if mid then 2 * m + 1 else 5 - m)) * y := by
    have hy1 : 1 ≤ y := by omega
    have hh := Nat.mul_le_mul_left (3 + (if mid then 2 * m + 1 else 5 - m)) hy1
    omega
  have hr : r < 12 := by omega
  have hpred : case7SourceRowPred i r m mid x y c f :=
    ⟨hi, hr, by omega, hx, hy, cp, hwt⟩
  have hQ := h i r m mid x y c f hpred
  have hK := congrArg (Rat.castHom K) hQ
  simp only [map_add, map_sum, map_mul, map_zero, Rat.coe_castHom, Rat.cast_intCast] at hK
  rw [case7BridgeWithTopSum]
  simp only [case7SourceRowEntry] at hK
  simp only [plus, one_mul, case7FieldWeight]
  rw [add_comm]
  exact hK

variable [DecidableEq K]

theorem case7Jets_of_normalized (h : Case7RowChecks case7Weight) :
    jets 6 3 (withTop (Finset.univ : Finset (Fin case7LowList.length)))
      (plus (1 : K) case7FieldWeight) (plus case7Top case7LowCol) := by
  apply jets_of_scaledRows_parity 6 3 5 1 0
  · intro k _
    cases k with
    | none =>
      change case7Top.v / 2 ≤ 5 ∧ case7Top.v = 1 + 2 * (case7Top.v / 2)
      decide
    | some k =>
      change (case7LowCol k).v / 2 ≤ 5 ∧ (case7LowCol k).v = 1 + 2 * ((case7LowCol k).v / 2)
      have h := case7ColumnOK k
      unfold Case7ColumnOK at h
      omega
  · intro k _
    cases k with
    | none => exact case7TopParity.2.2.1
    | some k => exact (case7ColumnOK k).2.2.1
  exact case7ScaledRows_of_normalized h

theorem case7Case_of_normalized [IsAlgClosed K] (h : Case7RowChecks case7Weight)
    (F G : InfinityPoleMap K) (hp : F.poles = G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M : ℤ) - G.Q) * F.M = (G.M : ℤ) * ((F.M : ℤ) - F.Q))
    (hfin : ∀ a ∈ F.poles, (pole G a : ℤ) * F.M = (G.M : ℤ) * pole F a)
    (hl : 3*(F.M:ℤ)<2*(G.M:ℤ)) (hr : (G.M:ℤ)<2*(F.M:ℤ)) : False :=
  slopeCriterion F G hp hj hinf hfin 6 3 Finset.univ case7FieldWeight case7LowCol
    case7Top (by decide) case7TopParity.2.2.2 (case7Jets_of_normalized h)
    (case7Admissible F.M G.M hl hr)

#print axioms case7ScaledRows_of_normalized
#print axioms case7Jets_of_normalized
#print axioms case7Case_of_normalized

end Conjectures.Erdos.P931.FourThree
