module
public import Erdos931.FourThree.FourThreeParityGlue
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Conditional
public import Erdos931.FourThree.Case3.Support.FourThreeCase3Support
public import Erdos931.FourThree.FourThreeZoom

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Finset
variable {K : Type*} [Field K] [CharZero K]

/-- Normalized source weights, viewed in the characteristic-zero field. -/
def case3FieldWeight (k : Fin case3LowList.length) : K := ((case3Weight k : ℚ):K)

theorem case3BridgeWithTopSum {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (v : Option ι → R) :
    (∑ i ∈ withTop s, v i) = v none + ∑ i∈s, v (some i) := by
  simp only [withTop,Finset.sum,Multiset.map_cons,Multiset.sum_cons,
    Multiset.map_map,Function.comp_def]

theorem case3ScaledRows_of_normalized (h : Case3RowChecks case3Weight) :
    BridgeScaledRows 4 5 5 0 (withTop (Finset.univ : Finset (Fin case3LowList.length)))
      (plus (1:K) case3FieldWeight) (plus case3Top case3LowCol) := by
  intro i hi r m hm mid x y hx hy cp c f hwt
  have hwt' : c + 2*f + (4+r)*x + (5+(if mid then 2*m else 5-m))*y < 20 := by
    simpa only [Nat.zero_add] using hwt
  have h1 : (4+r) ≤ (4+r)*x := by
    have hy1 : 1 ≤ x := by omega
    have := Nat.mul_le_mul_left (4+r) hy1
    simpa using this
  have h2 : 5 ≤ (5+(if mid then 2*m else 5-m))*y := by
    have hy1 : 1 ≤ y := by omega
    have hh := Nat.mul_le_mul_left (5+(if mid then 2*m else 5-m)) hy1
    omega
  have hr : r<11 := by omega
  have hpred : case3SourceRowPred i r m mid x y c f :=
    ⟨hi,hr,by omega,hx,hy,cp,hwt'⟩
  have hQ := h i r m mid x y c f hpred
  have hK := congrArg (Rat.castHom K) hQ
  simp only [map_add,map_sum,map_mul,map_zero,Rat.coe_castHom,Rat.cast_intCast] at hK
  rw [case3BridgeWithTopSum]
  simp only [case3SourceRowEntry] at hK
  simp only [plus,one_mul,case3FieldWeight]
  rw [add_comm]
  exact hK

variable [DecidableEq K]

theorem case3Jets_of_normalized (h : Case3RowChecks case3Weight) :
    jets 4 5 (withTop (Finset.univ : Finset (Fin case3LowList.length)))
      (plus (1:K) case3FieldWeight) (plus case3Top case3LowCol) := by
  apply jets_of_scaledRows_parity 4 5 5 0 0
  · intro k _
    cases k with
    | none =>
      change case3Top.v/2≤5 ∧ case3Top.v=0+2*(case3Top.v/2)
      decide
    | some k =>
      change (case3LowCol k).v/2≤5 ∧ (case3LowCol k).v=0+2*((case3LowCol k).v/2)
      have h := case3ColumnOK k
      unfold Case3ColumnOK at h
      omega
  · intro k _
    cases k with
    | none => exact case3TopParity.2.2.1
    | some k => exact (case3ColumnOK k).2.2.1
  exact case3ScaledRows_of_normalized h

theorem case3Case_of_normalized [IsAlgClosed K] (h : Case3RowChecks case3Weight)
    (F G : InfinityPoleMap K) (hp : F.poles=G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M = (G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles, (pole G a:ℤ)*F.M = (G.M:ℤ)*pole F a)
    (hl : 6*(F.M:ℤ)<5*(G.M:ℤ)) (hr : 3*(G.M:ℤ)<4*(F.M:ℤ)) : False :=
  slopeCriterion F G hp hj hinf hfin 4 5 Finset.univ case3FieldWeight case3LowCol
    case3Top (by decide) case3TopParity.2.2.2 (case3Jets_of_normalized h)
    (case3Admissible F.M G.M hl hr)

#print axioms case3ScaledRows_of_normalized
#print axioms case3Jets_of_normalized
#print axioms case3Case_of_normalized
end Conjectures.Erdos.P931.FourThree
