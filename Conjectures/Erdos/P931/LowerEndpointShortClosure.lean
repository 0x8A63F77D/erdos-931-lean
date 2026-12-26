module
public import Conjectures.Erdos.P931.LowerEndpointRationalTrace
public import Conjectures.Erdos.P931.LowerEndpointArithmetic

/-!
# Actual lower-endpoint exclusion for seventeen short rows

The already checked short-row coefficients define literal rational
polynomials. Their degree bounds are derived, not assumed. Both
trace cancellations, the cardinality and the multiplicity budget
come from the same actual normalized rational maps. They feed the
previously verified pointwise arithmetic inequality directly.

This module closes exactly 6≤L≤9, 3≤q<L, except (6,3).
The four special shorter cases and the large-length proof remain
separate.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section

def shortEvenPolynomial (a b c : ℤ) : ℚ[X] :=
  C (a:ℚ)+C (b:ℚ)*X^2+C (c:ℚ)*X^4

def shortEvenDegree (b c : ℤ) : ℕ :=
  if c≠0 then 4 else if b≠0 then 2 else 0

theorem shortEvenPolynomial_degree (a b c : ℤ) :
    (shortEvenPolynomial a b c).natDegree≤shortEvenDegree b c := by
  have ha : (C (a:ℚ)).natDegree≤2 := by rw [natDegree_C]; omega
  have hb : (C (b:ℚ)*X^2).natDegree≤2 := natDegree_C_mul_X_pow_le _ _
  have hc : (C (c:ℚ)*X^4).natDegree≤4 := natDegree_C_mul_X_pow_le _ _
  have htwo : (C (a:ℚ)+C (b:ℚ)*X^2).natDegree≤2 :=
    (natDegree_add_le _ _).trans (max_le ha hb)
  rw [shortEvenDegree]
  by_cases hC : c=0
  · rw [ite_eq_right (fun h=>h hC)]
    by_cases hB : b=0
    · rw [ite_eq_right (fun h=>h hB)]
      simp [shortEvenPolynomial,hC,hB]
    · rw [ite_eq_left hB]
      simpa only [shortEvenPolynomial,hC,Int.cast_zero,map_zero,zero_mul,add_zero] using htwo
  · rw [ite_eq_left hC]
    exact (natDegree_add_le _ _).trans (max_le (htwo.trans (by decide)) hc)

def shortAPolynomial (r : ShortRow) : ℚ[X] :=
  shortEvenPolynomial r.a r.b r.c

def shortPPolynomial (r : ShortRow) : ℚ[X] :=
  X^(r.L%2)*shortEvenPolynomial r.d r.f r.g

theorem shortAPolynomial_degree (r : ShortRow) :
    (shortAPolynomial r).natDegree≤shortDegreeA r := by
  apply (shortEvenPolynomial_degree r.a r.b r.c).trans
  unfold shortEvenDegree shortDegreeA
  split_ifs <;> omega

theorem shortPPolynomial_degree (r : ShortRow) :
    (shortPPolynomial r).natDegree≤shortDegreeP r := by
  unfold shortPPolynomial shortDegreeP
  exact natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_X_pow_le _) (shortEvenPolynomial_degree _ _ _))

theorem shortAPolynomial_eval (r : ShortRow) (j : ℕ) :
    (shortAPolynomial r).eval ((r.L:ℚ)-2*(j:ℚ))=shortA r j := by
  simp [shortAPolynomial,shortEvenPolynomial,shortA,shortX]

theorem shortPPolynomial_eval (r : ShortRow) (j : ℕ) :
    (shortPPolynomial r).eval ((r.L:ℚ)-2*(j:ℚ))=shortP r j := by
  simp [shortPPolynomial,shortEvenPolynomial,shortP,shortX]

/-- Convert the actual lower-endpoint degree bound to its quotient
form, using the exact equality LM=qD and positivity M,q>0. -/
theorem endpointDegreeRatio_trace (M D L q n : ℕ)
    (hM : 0<M) (hq : 0<q) (heq : L*M=q*D) (hn : M*n≤2*D) :
    n≤2*L/q := by
  apply (Nat.le_div_iff_mul_le hq).2
  have h : (n*q)*M≤(2*L)*M := by
    calc
      _ = q*(M*n) := by ring
      _ ≤ q*(2*D) := Nat.mul_le_mul_left q hn
      _ = 2*(q*D) := by ring
      _ = (2*L)*M := by rw [← heq]; ring
  by_contra! hn'
  exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right hn' hM)

/-- Convert a strict polynomial degree bound measured in L,q to
the genuine degree ratio in M,D. -/
theorem endpointDegreeRatio_strict (M D L q n : ℕ)
    (hM : 0<M) (heq : L*M=q*D) (hn : n*q<2*L) :
    n*M<2*D := by
  have h : q*(n*M)<q*(2*D) := by
    calc
      _ = (n*q)*M := by ring
      _ < (2*L)*M := Nat.mul_lt_mul_of_pos_right hn hM
      _ = 2*(q*D) := by rw [← heq]; ring
      _ = _ := by ring
  by_contra! hn'
  exact (not_le_of_gt h) (Nat.mul_le_mul_left q hn')

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- For each *checked* row, the actual grid data give the two
cancellations required by shortCase_contradiction, as well as its
finite point set and row budgets. No abstract compatibility table
is postulated. -/
theorem endpointGridData_shortContradiction (r : ShortRow) (hr : r∈shortRows)
    {F G : RatFunc K} (d : EndpointGridData F G r.L r.q)
    (hM : 0<F.num.natDegree)
    (heq : r.L*F.num.natDegree=r.q*G.num.natDegree) : False := by
  obtain ⟨hq,hql,hA,hP,hgap,hpos⟩ := shortRow_facts r hr
  have hq' : 0<r.q := by omega
  have hT := endpointDegreeRatio_trace F.num.natDegree G.num.natDegree
    r.L r.q d.trace.natDegree hM hq' heq d.trace_degree
  let A := shortAPolynomial r
  let P := shortPPolynomial r
  have hdA : A.natDegree*F.num.natDegree<2*G.num.natDegree := by
    apply endpointDegreeRatio_strict F.num.natDegree G.num.natDegree r.L r.q _ hM heq
    exact (Nat.mul_le_mul_right _ (shortAPolynomial_degree r)).trans_lt hA
  have hdP : P.natDegree+d.trace.natDegree<r.L :=
    (Nat.add_le_add (shortPPolynomial_degree r) hT).trans_lt hP
  have hTraceA := endpointSecondTrace_rational d A hdA
  simp only [A,shortAPolynomial_eval,binomialWeight_eq_lateWeight,mean_eq_lateMean,
    Rat.cast_id] at hTraceA
  have hTraceP := endpointDifferenceTrace_rational d P hdP
  simp only [P,shortPPolynomial_eval,binomialWeight_eq_lateWeight,Rat.cast_id] at hTraceP
  obtain ⟨hCard,hMult,hRows⟩ := endpointGridPoints_arithmetic d
  refine shortCase_contradiction r hr (endpointGridPoints F G r.L r.q)
    (fun p=>p.1) (fun p=>p.2.1.val) (fun p=>endpointMultiplicity F p.1 p.2.2)
    (F.num.natDegree:ℚ) (by exact_mod_cast hM) ?_ ?_ hMult ?_ ?_ ?_ ?_
  · intro p hp
    exact (endpointGridPoints_mem F G r.L r.q p hp).1
  · intro p _
    exact p.2.1.isLt
  · exact_mod_cast hCard
  · intro j hj
    exact_mod_cast hRows j hj
  · rw [endpointGridPoints_sum F G r.L r.q
      (fun j i _=>shortA r j*(lateWeight r.q i.val-lateMean r.q))]
    exact hTraceA
  · rw [endpointGridPoints_sum F G r.L r.q
      (fun j i a=>shortV r j (lateWeight r.q i.val)/(endpointMultiplicity F j a:ℚ))]
    simpa only [shortV,binom_eq_choose] using hTraceP

/-- Actual normalized RatFunc lower-endpoint exclusion for exactly
the seventeen lengths in the verified short-row table. This theorem
does not assume trace relations, marked multiplicities, or a
preselected grid: all are deduced from the original endpoint sharing
and pole hypotheses. -/
theorem actualRatFunc_lowerEndpoint_shortRows [IsAlgClosed K]
    (F G : RatFunc K) (L q : ℕ)
    (hL6 : 6≤L) (hL9 : L≤9) (hq3 : 3≤q) (hql : q<L) (hne : (L,q)≠(6,3))
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=K) (L+1), a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=K) q, a∈(G.num-C i*G.denom).roots)
    (hend : (L+1)*F.num.natDegree=q*G.num.natDegree+F.num.natDegree) :
    False := by
  obtain ⟨r,hr,hL,hq⟩ := shortRow_exists L q hL6 hL9 hq3 hql hne
  subst L
  subst q
  obtain ⟨data⟩ := actualEndpointGridData F G r.L r.q (by omega)
    hFroots hGroots hF hG hmode hshare hend
  have heq : r.L*F.num.natDegree=r.q*G.num.natDegree := by
    rw [Nat.add_mul,one_mul] at hend
    omega
  exact endpointGridData_shortContradiction r hr data (by omega) heq

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.shortEvenPolynomial_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.shortAPolynomial_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.shortPPolynomial_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.shortAPolynomial_eval
#print axioms Conjectures.Erdos.P931.LowerEndpoint.shortPPolynomial_eval
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointDegreeRatio_trace
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointDegreeRatio_strict
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointGridData_shortContradiction
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualRatFunc_lowerEndpoint_shortRows
