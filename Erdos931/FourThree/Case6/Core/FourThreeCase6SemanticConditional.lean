module
public import Erdos931.FourThree.FourThreeParityGlue
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Conditional
public import Erdos931.FourThree.Case6.Support.FourThreeCase6Support
public import Erdos931.FourThree.FourThreeZoom

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Finset
variable {K : Type*} [Field K] [CharZero K]

/-- Normalized source weights, viewed in the characteristic-zero field. -/
def case6FieldWeight (k : Fin case6LowList.length) : K := ((case6Weight k : ℚ):K)

theorem case6BridgeWithTopSum {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (v : Option ι → R) :
    (∑ i ∈ withTop s, v i) = v none + ∑ i∈s, v (some i) := by
  simp only [withTop,Finset.sum,Multiset.map_cons,Multiset.sum_cons,
    Multiset.map_map,Function.comp_def]

theorem case6ScaledRows_of_normalized (h : Case6RowChecks case6Weight) :
    BridgeScaledRows 6 3 4 0 (withTop (Finset.univ : Finset (Fin case6LowList.length)))
      (plus (1:K) case6FieldWeight) (plus case6Top case6LowCol) := by
  intro i hi r m hm mid x y hx hy cp c f hwt
  have hwt' : c + 2*f + (6+r)*x + (3+(if mid then 2*m else 4-m))*y < 19 := by
    simpa only [Nat.zero_add] using hwt
  have h1 : (6+r) ≤ (6+r)*x := by
    have hy1 : 1 ≤ x := by omega
    have := Nat.mul_le_mul_left (6+r) hy1
    simpa using this
  have h2 : 3 ≤ (3+(if mid then 2*m else 4-m))*y := by
    have hy1 : 1 ≤ y := by omega
    have hh := Nat.mul_le_mul_left (3+(if mid then 2*m else 4-m)) hy1
    omega
  have hr : r<10 := by omega
  have hpred : case6SourceRowPred i r m mid x y c f :=
    ⟨hi,hr,by omega,hx,hy,cp,hwt'⟩
  have hQ := h i r m mid x y c f hpred
  have hK := congrArg (Rat.castHom K) hQ
  simp only [map_add,map_sum,map_mul,map_zero,Rat.coe_castHom,Rat.cast_intCast] at hK
  rw [case6BridgeWithTopSum]
  simp only [case6SourceRowEntry] at hK
  simp only [plus,one_mul,case6FieldWeight]
  rw [add_comm]
  exact hK

variable [DecidableEq K]

theorem case6Jets_of_normalized (h : Case6RowChecks case6Weight) :
    jets 6 3 (withTop (Finset.univ : Finset (Fin case6LowList.length)))
      (plus (1:K) case6FieldWeight) (plus case6Top case6LowCol) := by
  apply jets_of_scaledRows_parity 6 3 4 0 0
  · intro k _
    cases k with
    | none =>
      change case6Top.v/2≤4 ∧ case6Top.v=0+2*(case6Top.v/2)
      decide
    | some k =>
      change (case6LowCol k).v/2≤4 ∧ (case6LowCol k).v=0+2*((case6LowCol k).v/2)
      have h := case6ColumnOK k
      unfold Case6ColumnOK at h
      omega
  · intro k _
    cases k with
    | none => exact case6TopParity.2.2.1
    | some k => exact (case6ColumnOK k).2.2.1
  exact case6ScaledRows_of_normalized h

theorem case6Case_of_normalized [IsAlgClosed K] (h : Case6RowChecks case6Weight)
    (F G : InfinityPoleMap K) (hp : F.poles=G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M = (G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles, (pole G a:ℤ)*F.M = (G.M:ℤ)*pole F a)
    (hd : 2*(G.M:ℤ)=3*(F.M:ℤ)) : False :=
  slopeCriterion F G hp hj hinf hfin 6 3 Finset.univ case6FieldWeight case6LowCol
    case6Top (by decide) case6TopParity.2.2.2 (case6Jets_of_normalized h)
    (case6Admissible F.M G.M (by exact_mod_cast F.M_pos) hd)

#print axioms case6ScaledRows_of_normalized
#print axioms case6Jets_of_normalized
#print axioms case6Case_of_normalized
end Conjectures.Erdos.P931.FourThree
