module
public import Erdos931.FourThree.FourThreeJetsGlue
public import Erdos931.FourThree.First.Core.FourThreeFirstConditional
public import Erdos931.FourThree.First.Support.FourThreeFirstSupport
public import Erdos931.FourThree.FourThreeZoom

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Finset
variable {K : Type*} [Field K] [CharZero K]

/-- Normalized source weights, viewed in the characteristic-zero field. -/
def firstFieldWeight (k : Fin firstLowList.length) : K := ((firstWeight k : ℚ):K)

theorem bridgeWithTopSum {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (v : Option ι → R) :
    (∑ i ∈ withTop s, v i) = v none + ∑ i∈s, v (some i) := by
  simp only [withTop,Finset.sum,Multiset.map_cons,Multiset.sum_cons,
    Multiset.map_map,Function.comp_def]

theorem firstScaledRows_of_normalized (h : FirstRowChecks firstWeight) :
    BridgeScaledRows 2 4 6 1 (withTop (Finset.univ : Finset (Fin firstLowList.length)))
      (plus (1:K) firstFieldWeight) (plus firstTop firstLowCol) := by
  intro i hi r m hm mid x y hx hy cp c f hwt
  rw [Nat.add_comm 1 (2*m)] at hwt
  have h1 : (2+r) ≤ (2+r)*x := by
    have hy1 : 1 ≤ x := by omega
    have := Nat.mul_le_mul_left (2+r) hy1
    simpa using this
  have h2 : 4 ≤ (4+(if mid then 2*m+1 else 6-m))*y := by
    have hy1 : 1 ≤ y := by omega
    have hh := Nat.mul_le_mul_left (4+(if mid then 2*m+1 else 6-m)) hy1
    omega
  have hr : r<9 := by omega
  have hpred : firstSourceRowPred i r m mid x y c f :=
    ⟨hi,hr,by omega,hx,hy,cp,hwt⟩
  have hQ := h i r m mid x y c f hpred
  have hK := congrArg (Rat.castHom K) hQ
  simp only [map_add,map_sum,map_mul,map_zero,Rat.coe_castHom,Rat.cast_intCast] at hK
  rw [bridgeWithTopSum]
  simp only [firstSourceRowEntry] at hK
  simp only [plus,one_mul,firstFieldWeight]
  rw [add_comm]
  exact hK

variable [DecidableEq K]

theorem firstJets_of_normalized (h : FirstRowChecks firstWeight) :
    jets 2 4 (withTop (Finset.univ : Finset (Fin firstLowList.length)))
      (plus (1:K) firstFieldWeight) (plus firstTop firstLowCol) := by
  apply jets_of_scaledRows 2 4 6 1
  · intro k _
    cases k with
    | none =>
      change firstTop.v/2≤6 ∧ firstTop.v=1+2*(firstTop.v/2)
      decide
    | some k =>
      change (firstLowCol k).v/2≤6 ∧ (firstLowCol k).v=1+2*((firstLowCol k).v/2)
      have h := firstColumnOK k
      unfold FirstColumnOK at h
      omega
  · intro k _
    cases k with
    | none => exact firstTopParity.2.2.1
    | some k => exact (firstColumnOK k).2.2.1
  exact firstScaledRows_of_normalized h

theorem firstCase_of_normalized [IsAlgClosed K] (h : FirstRowChecks firstWeight)
    (F G : InfinityPoleMap K) (hp : F.poles=G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M = (G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles, (pole G a:ℤ)*F.M = (G.M:ℤ)*pole F a)
    (hm : (F.M:ℤ)<G.M) (hd : 5*(G.M:ℤ)<6*(F.M:ℤ)) : False :=
  slopeCriterion F G hp hj hinf hfin 2 4 Finset.univ firstFieldWeight firstLowCol
    firstTop (by decide) firstTopParity.2.2.2 (firstJets_of_normalized h)
    (firstAdmissible F.M G.M hm hd)

#print axioms firstScaledRows_of_normalized
#print axioms firstJets_of_normalized
#print axioms firstCase_of_normalized
end Conjectures.Erdos.P931.FourThree
