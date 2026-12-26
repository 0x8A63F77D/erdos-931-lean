module
public import Conjectures.Erdos.P931.LowerEndpointThirdTrace
public import Conjectures.Erdos.P931.LowerEndpointSixArithmetic

/-!
# Actual lower-endpoint exclusions for six early labels

The exact rational row data define actual polynomials A, P and K.
Their verified degree bounds feed the first two trace cancellations
and the actual third quadratic trace, chosen at the unique possible
exclusive row. This joins the original RatFunc model to the discrete
pointwise contradiction without adding a trace or label assumption.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section

def sixAPolynomial (r : SixRow) : ℚ[X] :=
  C (r.a:ℚ)+C (r.b:ℚ)*X^1+C (r.c:ℚ)*X^2+C (r.d:ℚ)*X^3

def sixPPolynomial (r : SixRow) : ℚ[X] :=
  C (r.f:ℚ)+C (r.g:ℚ)*X^1+C (r.m:ℚ)*X^2

def sixKPolynomial (r : SixRow) : ℚ[X] :=
  (X-C (r.h:ℚ))*(C ((r.u:ℚ)+5*(r.v:ℚ))-C (2*(r.v:ℚ))*X^1)

theorem sixAPolynomial_degree (r : SixRow) :
    (sixAPolynomial r).natDegree≤sixDegreeA r := by
  have ha : (C (r.a:ℚ)).natDegree≤1 := by rw [natDegree_C]; omega
  have hb : (C (r.b:ℚ)*X^1).natDegree≤1 := natDegree_C_mul_X_pow_le _ _
  have hc : (C (r.c:ℚ)*X^2).natDegree≤2 := natDegree_C_mul_X_pow_le _ _
  have hd : (C (r.d:ℚ)*X^3).natDegree≤3 := natDegree_C_mul_X_pow_le _ _
  have hab : (C (r.a:ℚ)+C (r.b:ℚ)*X^1).natDegree≤1 :=
    (natDegree_add_le _ _).trans (max_le ha hb)
  have habc : (C (r.a:ℚ)+C (r.b:ℚ)*X^1+C (r.c:ℚ)*X^2).natDegree≤2 :=
    (natDegree_add_le _ _).trans (max_le (hab.trans (by decide)) hc)
  unfold sixDegreeA
  by_cases h : r.d=0
  · rw [ite_eq_right (fun hn=>hn h)]
    simpa only [sixAPolynomial,h,Int.cast_zero,map_zero,zero_mul,add_zero] using habc
  · rw [ite_eq_left h]
    exact (natDegree_add_le _ _).trans (max_le (habc.trans (by decide)) hd)

theorem sixPPolynomial_degree (r : SixRow) :
    (sixPPolynomial r).natDegree≤sixDegreeP r := by
  have hf : (C (r.f:ℚ)).natDegree≤1 := by rw [natDegree_C]; omega
  have hg : (C (r.g:ℚ)*X^1).natDegree≤1 := natDegree_C_mul_X_pow_le _ _
  have hm : (C (r.m:ℚ)*X^2).natDegree≤2 := natDegree_C_mul_X_pow_le _ _
  have hfg : (C (r.f:ℚ)+C (r.g:ℚ)*X^1).natDegree≤1 :=
    (natDegree_add_le _ _).trans (max_le hf hg)
  unfold sixDegreeP
  by_cases h : r.m=0
  · rw [ite_eq_right (fun hn=>hn h)]
    simpa only [sixPPolynomial,h,Int.cast_zero,map_zero,zero_mul,add_zero] using hfg
  · rw [ite_eq_left h]
    exact (natDegree_add_le _ _).trans (max_le (hfg.trans (by decide)) hm)

theorem sixKPolynomial_degree (r : SixRow) :
    (sixKPolynomial r).natDegree≤sixDegreeK r := by
  have hx0 : (X:ℚ[X]).natDegree≤1 := natDegree_X_le
  have hh : (C (r.h:ℚ)).natDegree≤1 := by rw [natDegree_C]; omega
  have hx : (X-C (r.h:ℚ)).natDegree≤1 := by
    simpa only [max_self] using natDegree_sub_le_of_le hx0 hh
  have hu : (C ((r.u:ℚ)+5*(r.v:ℚ))).natDegree≤1 := by rw [natDegree_C]; omega
  have hv : (C (2*(r.v:ℚ))*X^1).natDegree≤1 := natDegree_C_mul_X_pow_le _ _
  have huv : (C ((r.u:ℚ)+5*(r.v:ℚ))-C (2*(r.v:ℚ))*X^1).natDegree≤1 :=
    natDegree_sub_le_of_le hu hv
  unfold sixDegreeK
  by_cases h : r.v=0
  · rw [ite_eq_right (fun hn=>hn h)]
    have huc : (C (r.u:ℚ)).natDegree≤0 := by simp
    have hdeg : ((X-C (r.h:ℚ))*C (r.u:ℚ)).natDegree≤1 :=
      natDegree_mul_le.trans (by simpa only [Nat.add_zero] using Nat.add_le_add hx huc)
    simpa [sixKPolynomial,h] using hdeg
  · rw [ite_eq_left h]
    exact natDegree_mul_le.trans (Nat.add_le_add hx huv)

theorem sixAPolynomial_eval (r : SixRow) (j : ℕ) :
    (sixAPolynomial r).eval (((5:ℕ):ℚ)-2*(j:ℚ))=sixA r j := by
  simp [sixAPolynomial,sixA,sixX]

theorem sixPPolynomial_eval (r : SixRow) (j : ℕ) :
    (sixPPolynomial r).eval (((5:ℕ):ℚ)-2*(j:ℚ))=sixP r j := by
  simp [sixPPolynomial,sixP,sixX]

theorem sixKPolynomial_eval (r : SixRow) (j : ℕ) :
    (sixKPolynomial r).eval (j:ℚ)=((j:ℚ)-(r.h:ℚ))*((r.u:ℚ)+(r.v:ℚ)*sixX j) := by
  simp only [sixKPolynomial,eval_mul,eval_sub,eval_C,eval_X,pow_one,sixX]
  ring

theorem sixKPolynomial_at_h (r : SixRow) :
    (sixKPolynomial r).eval (r.h:ℚ)=0 := by
  rw [sixKPolynomial_eval,sub_self,zero_mul]

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/- Actual third trace of the row polynomial, transported to the literal
grid point weights used by the discrete arithmetic proof. -/
omit [CharZero K] in
theorem sixKTrace_transport {F G : RatFunc K} (r : SixRow)
    (hTrace : endpointSharedSum F G 5 r.q (fun j i a=>
      (-1:ℚ)^j*(Nat.choose 5 j:ℚ)*(sixKPolynomial r).eval (j:ℚ)*
        (endpointMultiplicity F j a:ℚ)*(lateWeight r.q i.val-1))=0) :
    endpointSharedSum F G 5 r.q (fun j i a=>
      (endpointMultiplicity F j a:ℚ)*sixK r j*(lateWeight r.q i.val-1))=0 := by
  rw [← hTrace]
  unfold endpointSharedSum
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  change (endpointMultiplicity F j a:ℚ)*sixK r j*(lateWeight r.q i.val-1)=
    (-1:ℚ)^j*(Nat.choose 5 j:ℚ)*(sixKPolynomial r).eval (j:ℚ)*
      (endpointMultiplicity F j a:ℚ)*(lateWeight r.q i.val-1)
  rw [sixKPolynomial_eval,sixK,binom_eq_choose]
  ring

/-- Close the two remaining six-early-label cases (L,q)=(5,3),(5,4)
directly from the original normalized rational maps and marked-fibre
sharing. The possible exclusive label is selected by the actual
third trace theorem, not passed as an additional hypothesis. -/
theorem actualRatFunc_lowerEndpoint_six [IsAlgClosed K]
    (F G : RatFunc K) (q : ℕ) (hq : q=3 ∨ q=4)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=K) 6,a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=K) q,a∈(G.num-C i*G.denom).roots)
    (hend : 6*F.num.natDegree=q*G.num.natDegree+F.num.natDegree) : False := by
  obtain ⟨h,hh,hThird⟩ := actualEndpointThirdTrace F G 5 q hq
    hFroots hGroots hF hG hmode hshare hend
  obtain ⟨r,hr,hrq,hrh⟩ := sixRow_exists q h hq hh
  subst q
  subst h
  obtain ⟨_,_,hA,hP,hK,_,_⟩ := sixRow_facts r hr
  have hq' : 0<r.q := by rcases hq with h|h <;> omega
  have hM : 0<F.num.natDegree := by omega
  have heq : 5*F.num.natDegree=r.q*G.num.natDegree := by omega
  obtain ⟨data⟩ := actualEndpointGridData F G 5 r.q hq'
    hFroots hGroots hF hG hmode hshare hend
  have hT := endpointDegreeRatio_trace F.num.natDegree G.num.natDegree 5 r.q
    data.trace.natDegree hM hq' heq data.trace_degree
  let A := sixAPolynomial r
  let P := sixPPolynomial r
  have hdA : A.natDegree*F.num.natDegree<2*G.num.natDegree := by
    apply endpointDegreeRatio_strict F.num.natDegree G.num.natDegree 5 r.q _ hM heq
    exact (Nat.mul_le_mul_right _ (sixAPolynomial_degree r)).trans_lt hA
  have hdP : P.natDegree+data.trace.natDegree<5 :=
    (Nat.add_le_add (sixPPolynomial_degree r) hT).trans_lt hP
  have hdK : (sixKPolynomial r).natDegree+2*5/r.q<5 :=
    (Nat.add_le_add_right (sixKPolynomial_degree r) _).trans_lt hK
  have hTraceA := endpointSecondTrace_rational data A hdA
  simp only [A,sixAPolynomial_eval,binomialWeight_eq_lateWeight,mean_eq_lateMean,
    Rat.cast_id] at hTraceA
  have hTraceP := endpointDifferenceTrace_rational data P hdP
  simp only [P,sixPPolynomial_eval,binomialWeight_eq_lateWeight,Rat.cast_id] at hTraceP
  have hTraceK := sixKTrace_transport r (hThird (sixKPolynomial r) (sixKPolynomial_at_h r) hdK)
  obtain ⟨hCard,hMult,hRows⟩ := endpointGridPoints_arithmetic data
  refine sixCase_contradiction r hr (endpointGridPoints F G 5 r.q)
    (fun p=>p.1) (fun p=>p.2.1.val) (fun p=>endpointMultiplicity F p.1 p.2.2)
    (F.num.natDegree:ℚ) (by exact_mod_cast hM) ?_ ?_ hMult ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact (endpointGridPoints_mem F G 5 r.q p hp).1
  · intro p _
    exact p.2.1.isLt
  · exact_mod_cast hCard
  · intro j hj
    exact_mod_cast hRows j hj
  · rw [endpointGridPoints_sum F G 5 r.q
      (fun j i _=>sixA r j*(lateWeight r.q i.val-lateMean r.q))]
    exact hTraceA
  · rw [endpointGridPoints_sum F G 5 r.q
      (fun j i a=>sixV r j (lateWeight r.q i.val)/(endpointMultiplicity F j a:ℚ))]
    simpa only [sixV,binom_eq_choose] using hTraceP
  · rw [endpointGridPoints_sum F G 5 r.q
      (fun j i a=>(endpointMultiplicity F j a:ℚ)*sixK r j*(lateWeight r.q i.val-1))]
    exact hTraceK

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.sixAPolynomial_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sixPPolynomial_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sixKPolynomial_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sixKPolynomial_at_h
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sixKTrace_transport
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualRatFunc_lowerEndpoint_six
