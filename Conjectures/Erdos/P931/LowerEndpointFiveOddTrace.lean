module
public import Conjectures.Erdos.P931.LowerEndpointFiveOddLayers
public import Conjectures.Erdos.P931.LowerEndpointThirdTraceFull
public import Conjectures.Erdos.P931.UpperEndpointRealTransport

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators

/-- Summed L5 on actual fibres, in the orientation where the exclusive
row is 1. The L4 discriminant upper bound remains a separate task. -/
theorem actualFiveOdd_weight_bound
    (F G : RatFunc ℂ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 5,a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3,a∈(G.num-C i*G.denom).roots)
    (hend : 5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree)
    (hhole : ∀ j≤4,∀ a∈endpointExclusiveCell F G 3 j,j=1)
    (he0 : 0<∑ a∈endpointExclusiveCell F G 3 1,endpointMultiplicity F 1 a) :
    28025*(F.num.natDegree:ℤ)+17488≤
      ∑ a : FiveOddIndex, fiveOddWeight a*fiveOddCounts F G a := by
  obtain ⟨d⟩ := actualEndpointGridData F G 4 3 (by decide)
    hFroots hGroots hF hG hmode hshare hend
  have hM : 0<F.num.natDegree := by omega
  have heq : 4*F.num.natDegree=3*G.num.natDegree := by omega
  let A : ℚ[X] := C (-1581)+C (45/2)*X+C (1359/4)*X^2
  let P : ℚ[X] := C (-9194)+C (147/2)*X
  let R : ℂ[X] := C 261*X-C 261
  have hA : A.natDegree≤2 := by
    have h1 : (C (-1581:ℚ)+C (45/2)*X).natDegree≤2 := by
      simpa only [max_self] using natDegree_add_le_of_le
        (show (C (-1581:ℚ)).natDegree≤2 by simp)
        ((natDegree_C_mul_le _ _).trans (show (X:ℚ[X]).natDegree≤2 by simp))
    simpa only [A,max_self] using natDegree_add_le_of_le h1
      (natDegree_C_mul_X_pow_le (1359/4:ℚ) 2)
  have hP : P.natDegree≤1 := by
    simpa only [P,max_self] using natDegree_add_le_of_le
      (show (C (-9194:ℚ)).natDegree≤1 by simp)
      ((natDegree_C_mul_le _ _).trans (show (X:ℚ[X]).natDegree≤1 by simp))
  have hR : R.natDegree≤1 := by
    simpa only [R,max_self] using natDegree_sub_le_of_le
      ((natDegree_C_mul_le _ _).trans (show (X:ℂ[X]).natDegree≤1 by simp))
      (show (C (261:ℂ)).natDegree≤1 by simp)
  have hAe (j : ℕ) : A.eval (4-2*(j:ℚ))=fiveOddA j := by
    simp [A,fiveOddA]
    ring
  have hPe (j : ℕ) : P.eval (4-2*(j:ℚ))=fiveOddB j := by
    simp [P,fiveOddB]
    ring
  have hT := endpointDegreeRatio_trace F.num.natDegree G.num.natDegree 4 3
    d.trace.natDegree hM (by decide) heq d.trace_degree
  have hTraceA := endpointSecondTrace_rational d A
    ((Nat.mul_le_mul_right _ hA).trans_lt (by omega : 2*F.num.natDegree<2*G.num.natDegree))
  have hTraceP := endpointDifferenceTrace_rational d P (by omega)
  change endpointSharedSum F G 4 3 (fun j i _ => A.eval (4-2*(j:ℚ))*(binomialWeight (K:=ℚ) 3 i-(Nat.choose 4 2:ℚ)/3))=0 at hTraceA
  have hm' : (Nat.choose 4 2:ℚ)/3=2 := by decide +kernel
  simp only [hAe,binomialWeight_eq_lateWeight,hm',Rat.cast_id] at hTraceA
  change endpointSharedSum F G 4 3 (fun j i a =>
      ((-1:ℚ)^j*P.eval (4-2*(j:ℚ))*binomialWeight (K:=ℚ) 3 i/(Nat.choose 4 j:ℚ))/(endpointMultiplicity F j a:ℚ))=0 at hTraceP
  simp only [hPe,binomialWeight_eq_lateWeight,Rat.cast_id] at hTraceP
  have hTraceP' : endpointSharedSum F G 4 3 (fun j i a =>
      fiveOddCoeff j i.val/(endpointMultiplicity F j a:ℚ))=0 := by
    simpa only [fiveOddCoeff,binom_eq_choose] using hTraceP
  let sharedK : ℚ := endpointSharedSum F G 4 3 (fun j i a =>
    (endpointMultiplicity F j a:ℚ)*((-1:ℚ)^j*(binom 4 j:ℚ)*fiveOddK j*(lateWeight 3 i.val-1)))
  have hThird := actualEndpointThirdTrace_full F G 4 3 (Or.inl rfl)
    hFroots hGroots hF hG hmode hshare hend R (by omega)
  have hExc : (∑ j∈Finset.range 5, ∑ a∈endpointExclusiveCell F G 3 j,
      (-1:ℂ)^j*(Nat.choose 4 j:ℂ)*R.eval (j:ℂ)*
        (endpointMultiplicity F j a:ℂ)*
        ((endpointLateQuadraticNum G 3).eval a/a^(2*G.denom.natDegree)))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro a ha
    have hj1 := hhole j (by have := Finset.mem_range.mp hj; omega) a ha
    subst j
    norm_num [R]
  rw [hExc,add_zero] at hThird
  have hSharedCast : (algebraMap ℚ ℂ) sharedK =
      endpointSharedSum F G 4 3 (fun j i a=>
      (-1:ℂ)^j*(Nat.choose 4 j:ℂ)*R.eval (j:ℂ)*(endpointMultiplicity F j a:ℂ)*
        (algebraMap ℚ ℂ (lateWeight 3 i.val-1))) := by
    unfold sharedK endpointSharedSum
    simp only [map_sum,map_mul,map_pow,map_neg,map_one,map_natCast,binom_eq_choose,fiveOddK,map_sub,map_ofNat]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    simp [R]
    ring
  have hK : sharedK=0 := by
    apply (algebraMap ℚ ℂ).injective
    rw [hSharedCast,map_zero,hThird]
  let e0 : ℚ := ∑ a∈endpointExclusiveCell F G 3 1,(endpointMultiplicity F 1 a:ℚ)
  have he0' : 1≤e0 := by
    unfold e0
    exact_mod_cast (show 1≤∑ a∈endpointExclusiveCell F G 3 1,endpointMultiplicity F 1 a by omega)
  let cap : ℚ := endpointSharedSum F G 4 3 (fun j _ a=> (endpointMultiplicity F j a:ℚ)*fiveOddH j)
  have hCap : cap+17488*e0=50495*(F.num.natDegree:ℚ) := by
    have hEx : (∑ j∈Finset.range 5,∑ a∈endpointExclusiveCell F G 3 j,
      (endpointMultiplicity F j a:ℚ)*fiveOddH j)=17488*e0 := by
      rw [Finset.sum_eq_single 1]
      · unfold e0
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        norm_num [fiveOddH]
        ring
      · intro j hj hne
        apply Finset.sum_eq_zero
        intro a ha
        exact (hne (hhole j (by have := Finset.mem_range.mp hj; omega) a ha)).elim
      · intro h
        exact (h (by decide)).elim
    rw [← hEx]
    unfold cap endpointSharedSum
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ j∈Finset.range 5,(F.num.natDegree:ℚ)*fiveOddH j := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [← Finset.sum_mul,← add_mul]
        congr 1
        exact_mod_cast d.row_budget j
      _ = _ := by rw [← Finset.mul_sum,fiveOddH_sum]; ring
  have hPointSum : endpointSharedSum F G 4 3 (fun j i a =>
      19630+fiveOddA j*(lateWeight 3 i.val-2)+fiveOddCoeff j i.val/(endpointMultiplicity F j a:ℚ)
      +(endpointMultiplicity F j a:ℚ)*((-1:ℚ)^j*(binom 4 j:ℚ)*fiveOddK j*(lateWeight 3 i.val-1))
      -(endpointMultiplicity F j a:ℚ)*fiveOddH j)
      ≤ endpointSharedSum F G 4 3 (fun j i a=>fiveOddPrefix j i.val (endpointMultiplicity F j a)) := by
    unfold endpointSharedSum
    apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro a ha
    exact fiveOddPoint_bound j i.val (endpointMultiplicity F j a)
      (by have := Finset.mem_range.mp hj; omega) i.isLt (d.multiplicity_pos _ _ _ ha)
  have hcount : endpointSharedSum F G 4 3 (fun _ _ _ => (19630:ℚ))=78520*(F.num.natDegree:ℚ) := by
    have hc := congrArg (fun n : ℕ => (n:ℚ)) d.shared_count
    simp only [endpointSharedSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_one] at hc
    have hc' : (∑ j∈Finset.range 5,∑ i : Fin 3,∑ a∈endpointSharedCell F G j i.val,(1:ℚ)) =
        4*(F.num.natDegree:ℚ) := by simpa using hc
    unfold endpointSharedSum
    rw [show 78520*(F.num.natDegree:ℚ)=19630*(4*(F.num.natDegree:ℚ)) by ring,← hc']
    simp only [Finset.mul_sum,mul_one]
  unfold endpointSharedSum at hPointSum hcount hTraceA hTraceP' hK
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hPointSum
  unfold sharedK endpointSharedSum at hK
  unfold cap endpointSharedSum at hCap
  rw [hcount,hTraceA,hTraceP',hK,add_zero,add_zero,add_zero] at hPointSum
  have hlayer := fiveOddLayer_weight_sum F G
  unfold endpointSharedSum at hlayer
  have hout : 28025*(F.num.natDegree:ℚ)+17488≤
       ∑ a : FiveOddIndex,(fiveOddWeight a:ℚ)*(fiveOddCounts F G a:ℚ) := by
    linarith only [hPointSum,hCap,he0',hlayer]
  exact_mod_cast hout

/-- The exact remaining geometric input is now an upper bound on the
literal first five layers. This combines the traced weight inequality and
integer square-distance proof without any free certificate witness. -/
theorem actualFiveOdd_excludes_of_discriminant_bound
    (F G : RatFunc ℂ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 5,a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3,a∈(G.num-C i*G.denom).roots)
    (hend : 5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree)
    (hhole : ∀ j≤4,∀ a∈endpointExclusiveCell F G 3 j,j=1)
    (he0 : 0<∑ a∈endpointExclusiveCell F G 3 1,endpointMultiplicity F 1 a)
    (hL4 : 3*(∑ a : FiveOddIndex,(fiveOddCounts F G a)^2)≤
      4*(F.num.natDegree:ℤ)^2+7*(F.num.natDegree:ℤ)+3) : False := by
  have hM : (0:ℤ)<(F.num.natDegree:ℤ) := by omega
  have hdiv : 3∣(F.num.natDegree:ℤ) := by
    refine ⟨(G.num.natDegree:ℤ)-(F.num.natDegree:ℤ),?_⟩
    omega
  exact fiveOddSquare_excludes _ _ hM hdiv
    (actualFiveOdd_weight_bound F G hFroots hGroots hF hG hmode hshare hend hhole he0) hL4

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualFiveOdd_weight_bound

#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualFiveOdd_excludes_of_discriminant_bound
