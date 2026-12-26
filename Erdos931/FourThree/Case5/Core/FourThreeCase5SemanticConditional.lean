module
public import Erdos931.FourThree.FourThreeParityGlue
public import Erdos931.FourThree.Case5.Core.FourThreeCase5Conditional
public import Erdos931.FourThree.Case5.Support.FourThreeCase5Support
public import Erdos931.FourThree.FourThreeZoom

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Finset
variable {K : Type*} [Field K] [CharZero K]

def case5FieldWeight (k : Fin case5LowList.length) : K := ((case5Weight k : ℚ) : K)

theorem case5BridgeWithTopSum {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (v : Option ι → R) :
    (∑ i ∈ withTop s, v i) = v none + ∑ i ∈ s, v (some i) := by
  simp only [withTop, Finset.sum, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_map, Function.comp_def]

theorem case5ScaledRows_of_normalized (h : Case5RowChecks case5Weight) :
    BridgeScaledRows 4 3 6 0 (withTop (Finset.univ : Finset (Fin case5LowList.length)))
      (plus (1 : K) case5FieldWeight) (plus case5Top case5LowCol) := by
  intro i hi r m hm mid x y hx hy cp c f hwt
  have hwt' : c + 2*f + (4+r)*x + (3+(if mid then 2*m else 6-m))*y < 18 := by
    simpa only [Nat.zero_add] using hwt
  have h1 : (4 + r) ≤ (4 + r) * x := by
    have hx1 : 1 ≤ x := by omega
    have := Nat.mul_le_mul_left (4 + r) hx1
    simpa using this
  have h2 : 3 ≤ (3 + (if mid then 2 * m else 6 - m)) * y := by
    have hy1 : 1 ≤ y := by omega
    have hh := Nat.mul_le_mul_left (3 + (if mid then 2 * m else 6 - m)) hy1
    omega
  have hr : r < 11 := by omega
  have hpred : case5SourceRowPred i r m mid x y c f :=
    ⟨hi, hr, by omega, hx, hy, cp, hwt'⟩
  have hQ := h i r m mid x y c f hpred
  have hK := congrArg (Rat.castHom K) hQ
  simp only [map_add, map_sum, map_mul, map_zero, Rat.coe_castHom, Rat.cast_intCast] at hK
  rw [case5BridgeWithTopSum]
  simp only [case5SourceRowEntry] at hK
  simp only [plus, one_mul, case5FieldWeight]
  rw [add_comm]
  exact hK

variable [DecidableEq K]

theorem case5Jets_of_normalized (h : Case5RowChecks case5Weight) :
    jets 4 3 (withTop (Finset.univ : Finset (Fin case5LowList.length)))
      (plus (1 : K) case5FieldWeight) (plus case5Top case5LowCol) := by
  apply jets_of_scaledRows_parity 4 3 6 0 0
  · intro k _
    cases k with
    | none =>
      change case5Top.v / 2 ≤ 6 ∧ case5Top.v = 0 + 2 * (case5Top.v / 2)
      decide
    | some k =>
      change (case5LowCol k).v / 2 ≤ 6 ∧ (case5LowCol k).v = 0 + 2 * ((case5LowCol k).v / 2)
      have h := case5ColumnOK k
      unfold Case5ColumnOK at h
      omega
  · intro k _
    cases k with
    | none => exact case5TopParity.2.2.1
    | some k => exact (case5ColumnOK k).2.2.1
  exact case5ScaledRows_of_normalized h

theorem case5Case_of_normalized [IsAlgClosed K] (h : Case5RowChecks case5Weight)
    (F G : InfinityPoleMap K) (hp : F.poles = G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M : ℤ) - G.Q) * F.M = (G.M : ℤ) * ((F.M : ℤ) - F.Q))
    (hfin : ∀ a ∈ F.poles, (pole G a : ℤ) * F.M = (G.M : ℤ) * pole F a)
    (hl : 4*(F.M:ℤ)<3*(G.M:ℤ)) (hr : 2*(G.M:ℤ)<3*(F.M:ℤ)) : False :=
  slopeCriterion F G hp hj hinf hfin 4 3 Finset.univ case5FieldWeight case5LowCol
    case5Top (by decide) case5TopParity.2.2.2 (case5Jets_of_normalized h)
    (case5Admissible F.M G.M hl hr)

#print axioms case5ScaledRows_of_normalized
#print axioms case5Jets_of_normalized
#print axioms case5Case_of_normalized

end Conjectures.Erdos.P931.FourThree
