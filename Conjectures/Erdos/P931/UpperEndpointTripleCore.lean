module
public import Conjectures.Erdos.P931.UpperEndpointTripleScalar

/-!
# Actual real 3+3 upper endpoint

Keep the single endpoint constant and the true sets of roots.
The signed h=2W²−W trace is strictly convex. The additional
charge is choose(2,j) times true late multiplicity plus the
indicator W=1; its total is bounded by 4D+M=7M. Both outer
fibres consume at least 2M charge and have h-sum at most M.
The middle fibre then has h-sum at least M, a contradiction.
-/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

def tripleOne (F : RatFunc ℂ) (c a : ℂ) : ℝ :=
  if endpointNormalizedW 2 3 c F a=1 then 1 else 0

def tripleCharge (F G : RatFunc ℂ) (c a : ℂ) : ℝ :=
  (∑ j∈Finset.range 3,lateCharge G 2 j a)+tripleOne F c a

def tripleVal (F : RatFunc ℂ) (c a : ℂ) : ℝ :=
  tripleH (endpointNormalizedW 2 3 c F a).re

theorem actualTripleLocalGeometry
    (F G : RatFunc ℂ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hFreal : F.num.leadingCoeff.im=0) (hGreal : G.num.leadingCoeff.im=0)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 3, a∈(G.num-C j*G.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3, a∈(F.num-C i*F.denom).roots)
    (hend : 3*G.num.natDegree=3*F.num.natDegree+G.num.natDegree) :
    ∃ c : ℂ, c≠0 ∧ c.im=0 ∧
      (∀ i≤2, ∀ a∈markedFibre F i,a≠0 ∧ markedMultiplicity F i a=1 ∧
        ∃ j≤2,a∈markedFibre G j) ∧
      (∀ i≤2, ∀ a∈markedFibre F i,
        ∃ j≤2, a∈markedFibre G j ∧ 0<markedMultiplicity G j a ∧
          endpointNormalizedW 2 3 c F a=(tripleW i j (markedMultiplicity G j a):ℂ)) := by
  have hmode' : (G.denom.natDegree=0 ∧ F.denom.natDegree=0) ∨
      (G.num.natDegree=2*G.denom.natDegree ∧ F.num.natDegree=2*F.denom.natDegree) :=
    hmode.elim (fun h => Or.inl ⟨h.2,h.1⟩) (fun h => Or.inr ⟨h.2,h.1⟩)
  obtain ⟨c,hc,hID,_,hEarly,_⟩ := actualEndpointMarkerGeometry G F 2 3
    (by decide) hGroots hFroots hG hF hmode' hshare hend
  have hnum := endpointNumerator_of_ratFunc_identity G F
    (consecutiveLabels (K:=ℂ) 3) (consecutiveLabels (K:=ℂ) 3) c
    hGroots hFroots hmode' (by simpa only [consecutiveLabels_card] using hend) hID
  have hcReal := upperNumeratorConstant_real G.num F.num G.denom.natDegree F.denom.natDegree
    hG hF _ _ c hGreal hFreal hnum
  have hE : ∀ i≤2, ∀ a∈markedFibre F i,a≠0 ∧ markedMultiplicity F i a=1 ∧
      ∃ j≤2,a∈markedFibre G j := by
    simp only [markedFibre,Multiset.mem_toFinset,markedMultiplicity]
    intro i hi a ha
    exact hEarly i (by omega) a ha
  refine ⟨c,hc,hcReal,hE,?_⟩
  intro i hi a ha
  obtain ⟨hne,_,j,hj,hja⟩ := hE i hi a ha
  have hG0 : G.num-C (j:ℂ)*G.denom≠0 := by
    rw [ratFunc_denom_eq_X_pow G hGroots,← fibrePolynomial]
    exact fibrePolynomial_nonzero G.num G.denom.natDegree hG _
  have hm : 0<markedMultiplicity G j a := by
    exact (rootMultiplicity_pos hG0).mpr ((mem_roots hG0).mp (Multiset.mem_toFinset.mp hja))
  have hs := actualUpperSignedResidue_fromIdentity F G 2 2 c hFroots hGroots hF hG hmode
    hend hID i j hi hj a hne ha hja
  refine ⟨j,hj,hja,hm,?_⟩
  simpa only [tripleW,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_neg,Complex.ofReal_one] using hs

theorem tripleCharge_capacity
    (F G : RatFunc ℂ) (c : ℂ) (hc : c≠0)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hEarly : ∀ i≤2,∀ a∈markedFibre F i,a≠0) :
    (∑ i∈Finset.range 3, ∑ a∈markedFibre F i,tripleCharge F G c a)≤
      4*(G.num.natDegree:ℝ)+(F.num.natDegree:ℝ) := by
  classical
  let U := (Finset.range 3).biUnion (markedFibre F)
  have hdisj := markedFibre_disjoint F 2 hFroots hF hEarly
  have hlate : (∑ a∈U,∑ j∈Finset.range 3,lateCharge G 2 j a)≤
      4*(G.num.natDegree:ℝ) := by
    calc
      _ = ∑ j∈Finset.range 3,∑ a∈U,lateCharge G 2 j a := Finset.sum_comm
      _ ≤ ∑ j∈Finset.range 3,(G.num.natDegree:ℝ)*(Nat.choose 2 j:ℝ) :=
        Finset.sum_le_sum (fun j _ => lateCharge_capacity G 2 j U hGroots hG)
      _ = _ := by rw [← Finset.mul_sum,realChooseSum 2]; ring
  let Uone := U.filter (fun a => endpointNormalizedW 2 3 c F a=1)
  have hUone : Uone.card≤F.num.natDegree := by
    apply upperW_value_count F 2 2 c 1 hc hF
    · intro a ha
      have hU := (Finset.mem_filter.mp ha).1
      obtain ⟨i,hi,hia⟩ := Finset.mem_biUnion.mp hU
      exact pow_ne_zero _ (hEarly i (by have := Finset.mem_range.mp hi; omega) a hia)
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
  have hone : (∑ a∈U,tripleOne F c a)≤(F.num.natDegree:ℝ) := by
    unfold tripleOne
    rw [← Finset.sum_filter]
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Uone] using
      (by exact_mod_cast hUone : (Uone.card:ℝ)≤(F.num.natDegree:ℝ))
  calc
    _ = ∑ a∈U,tripleCharge F G c a := (Finset.sum_biUnion hdisj).symm
    _ = (∑ a∈U,∑ j∈Finset.range 3,lateCharge G 2 j a)+(∑ a∈U,tripleOne F c a) := by
      simp only [tripleCharge,Finset.sum_add_distrib]
    _≤_ := add_le_add hlate hone

/-- The local scalar bounds transfer to the actual points, with the
charge majorized by its full late-fibre sum and the actual W=1
indicator. The selected late label need not be chosen globally. -/
theorem triplePoint_actual
    (F G : RatFunc ℂ) (c : ℂ) (i j : ℕ) (hi : i≤2) (hj : j≤2)
    (a : ℂ) (hja : a∈markedFibre G j) (he : 0<markedMultiplicity G j a)
    (hs : endpointNormalizedW 2 3 c F a=(tripleW i j (markedMultiplicity G j a):ℂ)) :
    ((i=0 ∨ i=2)→tripleVal F c a≤1 ∧ 2≤tripleCharge F G c a) ∧
      (i=1→4≤tripleVal F c a+tripleCharge F G c a) := by
  let e := markedMultiplicity G j a
  let w := tripleW i j e
  have hh : tripleVal F c a=tripleH w := by simp only [tripleVal,hs,Complex.ofReal_re,w,e]
  have ho : tripleOne F c a=(if w=1 then 1 else 0) := by
    simp [tripleOne,hs,w,e]
  have hterm : lateCharge G 2 j a≤∑ j∈Finset.range 3,lateCharge G 2 j a :=
    Finset.single_le_sum (fun j _=>lateCharge_nonneg G 2 j a)
      (Finset.mem_range.mpr (by omega))
  have hb : tripleB j e w≤tripleCharge F G c a := by
    unfold tripleB tripleCharge
    rw [← ho]
    apply add_le_add_left
    simpa only [lateCharge,ite_eq_left hja,e] using hterm
  obtain ⟨houter,hinner⟩ := tripleLocal_bound i j e hi hj he
  refine ⟨?_ ,?_⟩
  · intro hi'
    obtain ⟨hv,hc⟩ := houter hi'
    exact ⟨by rw [hh]; exact hv,hc.trans hb⟩
  · intro hi'
    rw [hh]
    exact (hinner hi').trans (add_le_add_right hb _)

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.actualTripleLocalGeometry
#print axioms Conjectures.Erdos.P931.UpperEndpoint.tripleCharge_capacity
#print axioms Conjectures.Erdos.P931.UpperEndpoint.triplePoint_actual
