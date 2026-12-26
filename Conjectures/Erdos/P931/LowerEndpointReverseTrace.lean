module
public import Conjectures.Erdos.P931.LowerEndpointLaurentEval

/-!
# Actual reverse polynomial trace in both pole modes

This is the second lower-endpoint trace before regrouping over shared
marks. The weight polynomial evaluated at L-2F is represented by a
literal common-denominator numerator. Its degree bound is derived
from the degree of A and the actual map F. All late fibre roots
retain their multiplicities. The affine weighted sum then vanishes
by the already verified binomial-square symmetry.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Compare the normalized Euler value with the actual quotient-rule
value at a nonpolar parameter. No Laurent expansion is assumed. -/
theorem endpointEulerAt_eval_quotient [IsAlgClosed K]
    (G : RatFunc K) (a : K)
    (hGroots : ∀ z∈G.denom.roots,z=0)
    (ha : a^G.denom.natDegree≠0) :
    endpointEulerAt G a =
      (a*(G.num.derivative*G.denom-G.num*G.denom.derivative).eval a)/
        (G.denom.eval a)^2 := by
  have hden : G.denom=X^G.denom.natDegree := ratFunc_denom_eq_X_pow G hGroots
  have h := congrArg (Polynomial.eval a)
    (endpointEuler_quotient_numerator G.num G.denom.natDegree)
  simp only [eval_mul,eval_X,eval_pow] at h
  rw [endpointEulerAt]
  conv_rhs => rw [hden,eval_pow,eval_X,h,pow_two]
  exact (mul_div_mul_left _ _ ha).symm

/-- Every actual early fibre has a nonpolar parameter for the other
map in the normalized common-pole modes. Therefore the W² trace
above is precisely the trace of the genuine rational Euler derivative. -/
theorem actualEulerTrace_degree [IsAlgClosed K] [CharZero K] [DecidableEq K]
    (F G : RatFunc K) (c : K)
    (hFroots : ∀ z∈F.denom.roots,z=0)
    (hGroots : ∀ z∈G.denom.roots,z=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree)) :
    ∃ T : K[X], F.num.natDegree*T.natDegree ≤ 2*G.num.natDegree ∧
      ∀ v, T.eval v =
        ∑ a∈(F.num-C v*F.denom).roots.toFinset,
          (rootMultiplicity a (F.num-C v*F.denom):K)*
          (c*((a*(G.num.derivative*G.denom-G.num*G.denom.derivative).eval a)/
            (G.denom.eval a)^2))^2 := by
  obtain ⟨T,hT,hEval⟩ := actualWTrace_degree F G c hFroots hF hG hmode
  refine ⟨T,hT,?_⟩
  intro v
  rw [hEval]
  classical
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a^G.denom.natDegree≠0 := by
    rcases hmode with ⟨_,hg⟩|⟨hd,_⟩
    · rw [hg,pow_zero]
      exact one_ne_zero
    · have hd' : 0<F.denom.natDegree := by omega
      have hr : a∈(fibrePolynomial F.num F.denom.natDegree v).roots := by
        rw [fibrePolynomial,← ratFunc_denom_eq_X_pow F hFroots]
        exact Multiset.mem_toFinset.mp ha
      exact pow_ne_zero _ (fibre_root_nonzero F.num F.denom.natDegree
        (ratFunc_num_constant_ne_zero F hFroots hd') hd' v a hr)
  rw [endpointEulerAt_eval_quotient G a hGroots ha']

def composedFractionNumerator (A P : K[X]) (d : ℕ) : K[X] :=
  ∑ n ∈ Finset.range (A.natDegree+1),
    (C (A.coeff n)*P^n)*X^(d*(A.natDegree-n))

theorem composedFractionNumerator_degree (A P : K[X]) (d M : ℕ)
    (hP : P.natDegree ≤ M) (hd : d ≤ M) :
    (composedFractionNumerator A P d).natDegree ≤ A.natDegree*M := by
  unfold composedFractionNumerator
  apply natDegree_sum_le_of_forall_le
  intro n hn
  have hn' : n ≤ A.natDegree := by have := Finset.mem_range.mp hn; omega
  calc
    _ ≤ (C (A.coeff n)*P^n).natDegree+(X^(d*(A.natDegree-n)):K[X]).natDegree :=
      natDegree_mul_le
    _ ≤ n*P.natDegree+d*(A.natDegree-n) :=
      Nat.add_le_add ((natDegree_C_mul_le _ _).trans natDegree_pow_le)
        (natDegree_X_pow_le _)
    _ ≤ n*M+M*(A.natDegree-n) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_right _ hd)
    _ = A.natDegree*M := by
      rw [Nat.mul_comm M (A.natDegree-n),← Nat.add_mul,Nat.add_sub_of_le hn']

theorem composedFractionNumerator_eval (A P : K[X]) (d : ℕ) (a : K)
    (ha : a^d≠0) :
    (composedFractionNumerator A P d).eval a/a^(d*A.natDegree) =
      A.eval (P.eval a/a^d) := by
  unfold composedFractionNumerator
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [Finset.sum_div,eval_eq_sum_range (p:=A)]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n ≤ A.natDegree := by have := Finset.mem_range.mp hn; omega
  rw [pow_mul a d (A.natDegree-n),pow_mul a d A.natDegree,div_pow]
  have h : (a^d)^A.natDegree=(a^d)^(A.natDegree-n)*(a^d)^n := by
    rw [← pow_add,Nat.sub_add_cancel hn']
  rw [h]
  field_simp [ha]

/-- Value of a true reduced fraction at a nonpolar finite point. -/
def normalizedMapAt (F : RatFunc K) (a : K) : K :=
  F.num.eval a/F.denom.eval a

/-- The actual affine reverse trace of a polynomial in L-2F has
degree at most one whenever deg A * deg F < 2 * deg G, including
both normalized common-pole modes. -/
theorem actualReverseTrace_polynomial [IsAlgClosed K] [DecidableEq K]
    (F G : RatFunc K) (A : K[X]) (L : ℕ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hdeg : A.natDegree*F.num.natDegree<2*G.num.natDegree) :
    ∃ T : K[X], T.natDegree ≤ 1 ∧
      ∀ v, T.eval v=
        ∑ a∈(G.num-C v*G.denom).roots.toFinset,
          (rootMultiplicity a (G.num-C v*G.denom):K)*
            A.eval ((L:K)-2*normalizedMapAt F a) := by
  classical
  let d := F.denom.natDegree
  let g := G.denom.natDegree
  have hdenF : F.denom=X^d := ratFunc_denom_eq_X_pow F hFroots
  have hdenG : G.denom=X^g := ratFunc_denom_eq_X_pow G hGroots
  let P := C (L:K)*X^d-C (2:K)*F.num
  have hP : P.natDegree ≤ F.num.natDegree := by
    have h₁ : (C (L:K)*X^d).natDegree ≤ F.num.natDegree :=
      (natDegree_C_mul_X_pow_le (L:K) d).trans (Nat.le_of_lt hF)
    have h₂ : (C (2:K)*F.num).natDegree ≤ F.num.natDegree := natDegree_C_mul_le _ _
    simpa only [P,max_self] using natDegree_sub_le_of_le h₁ h₂
  let N := composedFractionNumerator A P d
  have hN : N.natDegree ≤ A.natDegree*F.num.natDegree :=
    composedFractionNumerator_degree A P d _ hP (Nat.le_of_lt hF)
  have hmode' : (G.denom.natDegree=0 ∧ F.denom.natDegree=0) ∨
      (G.num.natDegree=2*G.denom.natDegree ∧ F.num.natDegree=2*F.denom.natDegree) :=
    hmode.elim (fun h => Or.inl ⟨h.2,h.1⟩) (fun h => Or.inr ⟨h.2,h.1⟩)
  obtain ⟨T,hT,hEval⟩ := normalizedFractionTrace_degree G F N A.natDegree
    hGroots hG hF hmode' hN
  have ht : T.natDegree ≤ 1 := by
    by_contra! h
    have hn := Nat.mul_le_mul_left G.num.natDegree (show 2 ≤ T.natDegree by omega)
    rw [Nat.mul_comm G.num.natDegree 2] at hn
    exact (not_le_of_gt (hT.trans_lt hdeg)) hn
  refine ⟨T,ht,?_⟩
  intro v
  rw [hEval]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a^d≠0 := by
    rcases hmode with ⟨hd,_⟩|⟨_,hg⟩
    · change d=0 at hd
      rw [hd,pow_zero]
      exact one_ne_zero
    · have hg' : 0<g := by change g<G.num.natDegree at hG; change G.num.natDegree=2*g at hg; omega
      have hr : a∈(fibrePolynomial G.num g v).roots := by
        rw [fibrePolynomial,← hdenG]
        exact Multiset.mem_toFinset.mp ha
      exact pow_ne_zero _ (fibre_root_nonzero G.num g
        (ratFunc_num_constant_ne_zero G hGroots hg') hg' v a hr)
  have hv : P.eval a/a^d=(L:K)-2*normalizedMapAt F a := by
    simp only [P,normalizedMapAt,hdenF,eval_sub,eval_mul,eval_C,eval_X,eval_pow]
    field_simp [ha']
  rw [show A.natDegree*F.denom.natDegree=d*A.natDegree by exact Nat.mul_comm _ _,
    composedFractionNumerator_eval A P d a ha',hv]

/-- Second trace relation, with the exact binomial-square weights on
all genuine late fibres. In the endpoint model each late fibre is
simple and shared; regrouping its points then gives the paper's sum
over shared marks. This theorem does not assume that regrouping. -/
theorem actualReverseTrace_cancellation [IsAlgClosed K] [CharZero K] [DecidableEq K]
    (F G : RatFunc K) (A : K[X]) (L q : ℕ)
    (hq : 0<q)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hdeg : A.natDegree*F.num.natDegree<2*G.num.natDegree) :
    ∑ i : Fin q,
      (binomialWeight (K:=K) q i-
        (Nat.choose (2*(q-1)) (q-1):K)/(q:K))*
        (∑ a∈(G.num-C (i.val:K)*G.denom).roots.toFinset,
          (rootMultiplicity a (G.num-C (i.val:K)*G.denom):K)*
            A.eval ((L:K)-2*normalizedMapAt F a))=0 := by
  obtain ⟨T,ht,hEval⟩ := actualReverseTrace_polynomial F G A L hFroots
    hGroots hF hG hmode hdeg
  have hc := symmetricAffineCancellation q hq (binomialWeight (K:=K) q)
    (binomialWeight_rev q) T ht
  rw [binomialWeight_sum q hq] at hc
  simp_rw [hEval] at hc
  exact hc

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointEulerAt_eval_quotient
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualEulerTrace_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.composedFractionNumerator_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.composedFractionNumerator_eval
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualReverseTrace_polynomial
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualReverseTrace_cancellation
