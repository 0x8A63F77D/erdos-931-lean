module
public import Erdos931.FourThree.FourThreeParityGlue
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Conditional
public import Erdos931.FourThree.Case2.Support.FourThreeCase2Support
public import Erdos931.FourThree.FourThreeZoom

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Finset
variable {K : Type*} [Field K] [CharZero K]

/-- Normalized source weights, viewed in the characteristic-zero field. -/
def case2FieldWeight (k : Fin case2LowList.length) : K := ((case2Weight k : ℚ):K)

theorem case2BridgeWithTopSum {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (v : Option ι → R) :
    (∑ i ∈ withTop s, v i) = v none + ∑ i∈s, v (some i) := by
  simp only [withTop,Finset.sum,Multiset.map_cons,Multiset.sum_cons,
    Multiset.map_map,Function.comp_def]

theorem case2ScaledRows_of_normalized (h : Case2RowChecks case2Weight) :
    BridgeScaledRows 3 4 6 0 (withTop (Finset.univ : Finset (Fin case2LowList.length)))
      (plus (1:K) case2FieldWeight) (plus case2Top case2LowCol) := by
  intro i hi r m hm mid x y hx hy cp c f hwt
  have hwt' : c + 2*f + (3+r)*x + (4+(if mid then 2*m else 6-m))*y < 16 := by
    simpa only [Nat.zero_add] using hwt
  have h1 : (3+r) ≤ (3+r)*x := by
    have hy1 : 1 ≤ x := by omega
    have := Nat.mul_le_mul_left (3+r) hy1
    simpa using this
  have h2 : 4 ≤ (4+(if mid then 2*m else 6-m))*y := by
    have hy1 : 1 ≤ y := by omega
    have hh := Nat.mul_le_mul_left (4+(if mid then 2*m else 6-m)) hy1
    omega
  have hr : r<9 := by omega
  have hpred : case2SourceRowPred i r m mid x y c f :=
    ⟨hi,hr,by omega,hx,hy,cp,hwt'⟩
  have hQ := h i r m mid x y c f hpred
  have hK := congrArg (Rat.castHom K) hQ
  simp only [map_add,map_sum,map_mul,map_zero,Rat.coe_castHom,Rat.cast_intCast] at hK
  rw [case2BridgeWithTopSum]
  simp only [case2SourceRowEntry] at hK
  simp only [plus,one_mul,case2FieldWeight]
  rw [add_comm]
  exact hK

variable [DecidableEq K]

theorem case2Jets_of_normalized (h : Case2RowChecks case2Weight) :
    jets 3 4 (withTop (Finset.univ : Finset (Fin case2LowList.length)))
      (plus (1:K) case2FieldWeight) (plus case2Top case2LowCol) := by
  apply jets_of_scaledRows_parity 3 4 6 0 1
  · intro k _
    cases k with
    | none =>
      change case2Top.v/2≤6 ∧ case2Top.v=0+2*(case2Top.v/2)
      decide
    | some k =>
      change (case2LowCol k).v/2≤6 ∧ (case2LowCol k).v=0+2*((case2LowCol k).v/2)
      have h := case2ColumnOK k
      unfold Case2ColumnOK at h
      omega
  · intro k _
    cases k with
    | none => exact case2TopParity.2.2.1
    | some k => exact (case2ColumnOK k).2.2.1
  exact case2ScaledRows_of_normalized h

theorem case2Case_of_normalized [IsAlgClosed K] (h : Case2RowChecks case2Weight)
    (F G : InfinityPoleMap K) (hp : F.poles=G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M = (G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles, (pole G a:ℤ)*F.M = (G.M:ℤ)*pole F a)
    (hd : 5*(G.M:ℤ)=6*(F.M:ℤ)) : False :=
  slopeCriterion F G hp hj hinf hfin 3 4 Finset.univ case2FieldWeight case2LowCol
    case2Top (by decide) case2TopParity.2.2.2 (case2Jets_of_normalized h)
    (case2Admissible F.M G.M (by exact_mod_cast F.M_pos) hd)

#print axioms case2ScaledRows_of_normalized
#print axioms case2Jets_of_normalized
#print axioms case2Case_of_normalized
end Conjectures.Erdos.P931.FourThree
