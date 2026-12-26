module
public import Conjectures.Erdos.P931.LowerEndpointRFIdentity
public import Mathlib.Algebra.BigOperators.Field

/-!
# Laurent splitting and the actual lower-endpoint W² trace

For the normalized polynomial or double-pole rational maps, a polynomial
numerator divided by a coordinate power splits into its positive and
negative parameter parts.  Their actual degrees, not declared pole
budgets, give the two Newton trace estimates.  In particular this proves
the degree bound for the first lower-endpoint trace of the actual
Euler derivative of G.  It does not yet identify the summands at a mark
with binomial residues; that further local comparison is separate.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def laurentPositive (p : K[X]) (d : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (p.natDegree+1),
    if d ≤ i then C (p.coeff i)*X^(i-d) else 0

def laurentNegative (p : K[X]) (d : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (p.natDegree+1),
    if i<d then C (p.coeff i)*X^(d-i) else 0

theorem laurentPositive_degree (p : K[X]) (d : ℕ) :
    (laurentPositive p d).natDegree ≤ p.natDegree-d := by
  unfold laurentPositive
  apply natDegree_sum_le_of_forall_le
  intro i hi
  by_cases h : d ≤ i
  · rw [ite_eq_left h]
    exact (natDegree_C_mul_X_pow_le (p.coeff i) (i-d)).trans
      (by have := Finset.mem_range.mp hi; omega)
  · rw [ite_eq_right h,natDegree_zero]
    exact Nat.zero_le _

theorem laurentNegative_degree (p : K[X]) (d : ℕ) :
    (laurentNegative p d).natDegree ≤ d := by
  unfold laurentNegative
  apply natDegree_sum_le_of_forall_le
  intro i _
  by_cases h : i<d
  · rw [ite_eq_left h]
    exact (natDegree_C_mul_X_pow_le (p.coeff i) (d-i)).trans (Nat.sub_le _ _)
  · rw [ite_eq_right h,natDegree_zero]
    exact Nat.zero_le _

/-- Exact splitting at every nonzero point, including every finite
fibre of a genuine double-pole normalized map. -/
theorem laurentSplit_eval (p : K[X]) (d : ℕ) (a : K) (ha : a≠0) :
    p.eval a/a^d =
      (laurentPositive p d).eval a+(laurentNegative p d).eval a⁻¹ := by
  unfold laurentPositive laurentNegative
  simp only [eval_finsetSum]
  rw [← Finset.sum_add_distrib,eval_eq_sum_range (p:=p),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d ≤ i
  · simp only [ite_eq_left h,ite_eq_right (not_lt_of_ge h),
      eval_mul,eval_C,eval_pow,eval_X,eval_zero,add_zero]
    have hp : a^i=a^(i-d)*a^d := by rw [← pow_add,Nat.sub_add_cancel h]
    rw [hp,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]
  · simp only [ite_eq_right h,ite_eq_left (Nat.lt_of_not_ge h),
      eval_mul,eval_C,eval_pow,eval_X,eval_zero,zero_add,inv_pow]
    have hp : a^d=a^(d-i)*a^i := by rw [← pow_add,Nat.sub_add_cancel (by omega : i ≤ d)]
    rw [hp]
    field_simp [ha]

/-- The trace of the actual fraction P(t)/t^(k*g) along an actual
normalized rational map F.  Here g is the finite pole order of G and
the numerator bound is k*deg G.  Both normalized pole modes are
handled, and the trace retains the actual multiplicity of each root. -/
theorem normalizedFractionTrace_degree [IsAlgClosed K] [DecidableEq K]
    (F G : RatFunc K) (P : K[X]) (k : ℕ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hP : P.natDegree ≤ k*G.num.natDegree) :
    ∃ T : K[X], F.num.natDegree*T.natDegree ≤ k*G.num.natDegree ∧
      ∀ v, T.eval v=
        ∑ a∈(F.num-C v*F.denom).roots.toFinset,
          (rootMultiplicity a (F.num-C v*F.denom):K)*
            (P.eval a/a^(k*G.denom.natDegree)) := by
  classical
  let d := F.denom.natDegree
  let g := G.denom.natDegree
  have hden : F.denom=X^d := ratFunc_denom_eq_X_pow F hFroots
  change d<F.num.natDegree at hF
  change g<G.num.natDegree at hG
  change (d=0 ∧ g=0) ∨ (F.num.natDegree=2*d ∧ G.num.natDegree=2*g) at hmode
  rcases hmode with ⟨hd,hg⟩|⟨hM,hD⟩
  · have hden' : F.denom=1 := by rw [hden,hd,pow_zero]
    have hg' : G.denom.natDegree=0 := hg
    obtain ⟨T,hT,hEval⟩ := actualFibreTrace_degree F.num P 0 (by omega)
    refine ⟨T,(by simpa only [Nat.sub_zero] using hT.trans hP),?_⟩
    intro v
    have hv := hEval v
    rw [actualFibreTrace_eq_sum] at hv
    simpa only [fibrePolynomial,hden',pow_zero,hg',Nat.mul_zero,div_one] using hv
  · have hd : 0<d := by omega
    let U := laurentPositive P (k*g)
    let V := laurentNegative P (k*g)
    have hP' : P.natDegree ≤ k*g+k*g := by
      simpa only [hD,two_mul,Nat.mul_add] using hP
    have hU : U.natDegree ≤ k*g :=
      (laurentPositive_degree P (k*g)).trans (by omega)
    have hV : V.natDegree ≤ k*g := laurentNegative_degree P (k*g)
    have hd' : F.num.natDegree-d=d := by omega
    have hcross : d*g=(F.num.natDegree-d)*g := by rw [hd']
    obtain ⟨T,hT,hEval⟩ := actualRatFunc_bipolar_trace F U V g g k hFroots hd hF
      hcross hU hV
    refine ⟨T,(by simpa only [hD,two_mul] using hT),?_⟩
    intro v
    have hv := hEval v
    simp only [Finset.sum_multiset_map_count,count_roots,nsmul_eq_mul] at hv
    rw [hv]
    apply Finset.sum_congr rfl
    intro a ha
    have hroot : a∈(fibrePolynomial F.num d v).roots := by
      rw [fibrePolynomial,← hden]
      exact Multiset.mem_toFinset.mp ha
    have hne := fibre_root_nonzero F.num d
      (ratFunc_num_constant_ne_zero F hFroots hd) hd v a hroot
    rw [laurentSplit_eval P (k*g) a hne]

/-- Actual value of the Euler derivative tG' at a nonpolar parameter,
expressed using the normalized quotient from endpointRFEuler_fraction. -/
def endpointEulerAt (G : RatFunc K) (a : K) : K :=
  (endpointEuler G.num G.denom.natDegree).eval a/a^G.denom.natDegree

/-- The first lower-endpoint trace of W², with W=c·tG', is a true
polynomial of degree at most floor(2D/M).  This uses the actual reduced
numerator and denominator, and makes no assumption of a trace identity. -/
theorem actualWTrace_degree [IsAlgClosed K] [CharZero K] [DecidableEq K]
    (F G : RatFunc K) (c : K)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree)) :
    ∃ T : K[X], F.num.natDegree*T.natDegree ≤ 2*G.num.natDegree ∧
      ∀ v, T.eval v =
        ∑ a∈(F.num-C v*F.denom).roots.toFinset,
          (rootMultiplicity a (F.num-C v*F.denom):K)*(c*endpointEulerAt G a)^2 := by
  let P : K[X] := (C c*endpointEuler G.num G.denom.natDegree)^2
  have hp₁ : (C c*endpointEuler G.num G.denom.natDegree).natDegree ≤ G.num.natDegree :=
    (natDegree_C_mul_le _ _).trans (by rw [endpointEuler_degree _ _ hG])
  have hp : P.natDegree ≤ 2*G.num.natDegree := by
    unfold P
    rw [pow_two,two_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add hp₁ hp₁)
  obtain ⟨T,hT,hEval⟩ := normalizedFractionTrace_degree F G P 2 hFroots hF hG hmode hp
  refine ⟨T,hT,?_⟩
  intro v
  rw [hEval]
  apply Finset.sum_congr rfl
  intro a _
  simp only [P,eval_pow,eval_mul,eval_C,endpointEulerAt]
  rw [show a^(2*G.denom.natDegree)=(a^G.denom.natDegree)^2 by rw [← pow_mul,Nat.mul_comm]]
  rw [← div_pow,mul_div_assoc]

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.laurentPositive_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.laurentNegative_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.laurentSplit_eval
#print axioms Conjectures.Erdos.P931.LowerEndpoint.normalizedFractionTrace_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualWTrace_degree
