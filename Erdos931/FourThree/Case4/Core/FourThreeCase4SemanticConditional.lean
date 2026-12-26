module
public import Erdos931.FourThree.FourThreeParityGlue
public import Erdos931.FourThree.Case4.Core.FourThreeCase4Conditional
public import Erdos931.FourThree.Case4.Support.FourThreeCase4Support
public import Erdos931.FourThree.FourThreeZoom

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Finset
variable {K : Type*} [Field K] [CharZero K]

def case4FieldWeight (k : Fin case4LowList.length) : K := ((case4Weight k : ℚ) : K)

theorem case4BridgeWithTopSum {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (v : Option ι → R) :
    (∑ i ∈ withTop s, v i) = v none + ∑ i ∈ s, v (some i) := by
  simp only [withTop, Finset.sum, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_map, Function.comp_def]

theorem case4ScaledRows_of_normalized (h : Case4RowChecks case4Weight) :
    BridgeScaledRows 5 4 5 1 (withTop (Finset.univ : Finset (Fin case4LowList.length)))
      (plus (1 : K) case4FieldWeight) (plus case4Top case4LowCol) := by
  intro i hi r m hm mid x y hx hy cp c f hwt
  rw [Nat.add_comm 1 (2*m)] at hwt
  have h1 : (5 + r) ≤ (5 + r) * x := by
    have hx1 : 1 ≤ x := by omega
    have := Nat.mul_le_mul_left (5 + r) hx1
    simpa using this
  have h2 : 4 ≤ (4 + (if mid then 2 * m + 1 else 5 - m)) * y := by
    have hy1 : 1 ≤ y := by omega
    have hh := Nat.mul_le_mul_left (4 + (if mid then 2 * m + 1 else 5 - m)) hy1
    omega
  have hr : r < 12 := by omega
  have hpred : case4SourceRowPred i r m mid x y c f :=
    ⟨hi, hr, by omega, hx, hy, cp, hwt⟩
  have hQ := h i r m mid x y c f hpred
  have hK := congrArg (Rat.castHom K) hQ
  simp only [map_add, map_sum, map_mul, map_zero, Rat.coe_castHom, Rat.cast_intCast] at hK
  rw [case4BridgeWithTopSum]
  simp only [case4SourceRowEntry] at hK
  simp only [plus, one_mul, case4FieldWeight]
  rw [add_comm]
  exact hK

variable [DecidableEq K]

theorem case4Jets_of_normalized (h : Case4RowChecks case4Weight) :
    jets 5 4 (withTop (Finset.univ : Finset (Fin case4LowList.length)))
      (plus (1 : K) case4FieldWeight) (plus case4Top case4LowCol) := by
  apply jets_of_scaledRows_parity 5 4 5 1 0
  · intro k _
    cases k with
    | none =>
      change case4Top.v / 2 ≤ 5 ∧ case4Top.v = 1 + 2 * (case4Top.v / 2)
      decide
    | some k =>
      change (case4LowCol k).v / 2 ≤ 5 ∧ (case4LowCol k).v = 1 + 2 * ((case4LowCol k).v / 2)
      have h := case4ColumnOK k
      unfold Case4ColumnOK at h
      omega
  · intro k _
    cases k with
    | none => exact case4TopParity.2.2.1
    | some k => exact (case4ColumnOK k).2.2.1
  exact case4ScaledRows_of_normalized h

theorem case4Case_of_normalized [IsAlgClosed K] (h : Case4RowChecks case4Weight)
    (F G : InfinityPoleMap K) (hp : F.poles = G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M : ℤ) - G.Q) * F.M = (G.M : ℤ) * ((F.M : ℤ) - F.Q))
    (hfin : ∀ a ∈ F.poles, (pole G a : ℤ) * F.M = (G.M : ℤ) * pole F a)
    (hd : 3*(G.M:ℤ)=4*(F.M:ℤ)) : False :=
  slopeCriterion F G hp hj hinf hfin 5 4 Finset.univ case4FieldWeight case4LowCol
    case4Top (by decide) case4TopParity.2.2.2 (case4Jets_of_normalized h)
    (case4Admissible F.M G.M (by exact_mod_cast F.M_pos) hd)

#print axioms case4ScaledRows_of_normalized
#print axioms case4Jets_of_normalized
#print axioms case4Case_of_normalized

end Conjectures.Erdos.P931.FourThree
