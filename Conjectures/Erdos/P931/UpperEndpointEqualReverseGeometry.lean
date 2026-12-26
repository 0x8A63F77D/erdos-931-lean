module
public import Conjectures.Erdos.P931.UpperEndpointEqualSmallOdd

/-! Reverse trace for the remaining equal upper endpoints. The real
polynomial coefficient at zero is essential for a possible late-only
mark on the single-pole line. No assumption on the sizes of real
coefficients is used. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

def reverseRho (n : ℕ) (x : ℝ) : ℝ := ((n:ℝ)-2*x)^2/(n:ℝ)^2

def lateRho (F : RatFunc ℂ) (n : ℕ) (a : ℂ) : ℝ :=
  reverseRho n (normalizedMapAt F a).re

theorem reverseRho_nonneg (n : ℕ) (x : ℝ) : 0≤reverseRho n x := by
  unfold reverseRho
  positivity

theorem reverseRho_label_bound (n i : ℕ) (hn : 0<n) (hi : i≤n) :
    reverseRho n (i:ℝ)≤1 := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hiR : (i:ℝ)≤(n:ℝ) := by exact_mod_cast hi
  have hprod := mul_nonneg (show 0≤(i:ℝ) by positivity) (sub_nonneg.mpr hiR)
  unfold reverseRho
  apply (div_le_iff₀ (sq_pos_of_ne_zero hnR.ne')).mpr
  nlinarith only [hprod]

theorem realSumId (n : ℕ) :
    2*(∑ i∈Finset.range (n+1),(i:ℝ))=(n:ℝ)*((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n.succ+1=n+1+1 by omega,Finset.sum_range_succ]
    push_cast
    linarith only [ih]

theorem realSumSq (n : ℕ) :
    6*(∑ i∈Finset.range (n+1),(i:ℝ)^2)=(n:ℝ)*((n:ℝ)+1)*(2*(n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n.succ+1=n+1+1 by omega,Finset.sum_range_succ]
    push_cast
    linarith only [ih]

theorem reverseRho_sum (n : ℕ) (hn : 0<n) :
    (∑ i∈Finset.range (n+1),reverseRho n (i:ℝ))=
      ((n:ℝ)+1)*((n:ℝ)+2)/(3*(n:ℝ)) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  unfold reverseRho
  rw [← Finset.sum_div]
  apply (div_eq_iff (sq_pos_of_ne_zero hnR.ne').ne').2
  have hs : (∑ i∈Finset.range (n+1),((n:ℝ)-2*(i:ℝ))^2)=
      (n:ℝ)^2*((n:ℝ)+1)-4*(n:ℝ)*(∑ i∈Finset.range (n+1),(i:ℝ))+
        4*(∑ i∈Finset.range (n+1),(i:ℝ)^2) := by
    calc
      _ = ∑ i∈Finset.range (n+1),((n:ℝ)^2-4*(n:ℝ)*(i:ℝ)+4*(i:ℝ)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
          nsmul_eq_mul,Finset.card_range,← Finset.mul_sum,← Finset.mul_sum]
        push_cast
        ring
  rw [hs]
  have hi := realSumId n
  have hsq := realSumSq n
  have hi' : (∑ i∈Finset.range (n+1),(i:ℝ))=(n:ℝ)*((n:ℝ)+1)/2 := by linarith only [hi]
  have hs' : (∑ i∈Finset.range (n+1),(i:ℝ)^2)=(n:ℝ)*((n:ℝ)+1)*(2*(n:ℝ)+1)/6 := by linarith only [hsq]
  rw [hi',hs']
  field_simp [hnR.ne']
  ring

theorem markedFibre_normalizedValue
    (F : RatFunc ℂ) (i : ℕ) (a : ℂ) (ha : a∈markedFibre F i)
    (hroots : ∀ b∈F.denom.roots,b=0) (hF : F.denom.natDegree<F.num.natDegree) :
    normalizedMapAt F a=(i:ℂ) := by
  have hd := ratFunc_denom_eq_X_pow F hroots
  have hp : F.num-C (i:ℂ)*F.denom≠0 := by
    rw [hd,← fibrePolynomial]
    exact fibrePolynomial_nonzero F.num F.denom.natDegree hF _
  have hroot := (mem_roots hp).mp (Multiset.mem_toFinset.mp ha)
  have hden : F.denom.eval a≠0 := by
    rw [hd,eval_pow,eval_X]
    by_cases hzero : F.denom.natDegree=0
    · simp [hzero]
    · apply pow_ne_zero
      have hr : a∈(fibrePolynomial F.num F.denom.natDegree (i:ℂ)).roots := by
        rw [fibrePolynomial,← hd]
        exact Multiset.mem_toFinset.mp ha
      exact fibre_root_nonzero F.num _ (ratFunc_num_constant_ne_zero F hroots (by omega))
        (by omega) _ _ hr
  unfold normalizedMapAt
  apply (div_eq_iff hden).2
  simpa only [IsRoot,eval_sub,eval_mul,eval_C,sub_eq_zero] using hroot

theorem allMarkedFibre_disjoint
    (G : RatFunc ℂ) (n : ℕ)
    (hroots : ∀ a∈G.denom.roots,a=0)
    (hG : G.denom.natDegree<G.num.natDegree) :
    Set.PairwiseDisjoint (↑(Finset.range (n+1)):Set ℕ) (markedFibre G) := by
  classical
  intro i hi j hj hij
  change Disjoint (markedFibre G i) (markedFibre G j)
  rw [Finset.disjoint_left]
  intro a ha hb
  exact hij (Nat.cast_injective ((markedFibre_normalizedValue G i a ha hroots hG).symm.trans
    (markedFibre_normalizedValue G j a hb hroots hG)))

theorem lateSharedReal
    (F G : RatFunc ℂ) (n : ℕ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hFzeroReal : (F.num.coeff 0).im=0)
    (hExclusive : ∀ j≤n,∀ a∈markedFibre G j,
      (¬∃ i≤n,a∈markedFibre F i)→a=0) :
    ∀ j≤n,∀ a∈markedFibre G j,(normalizedMapAt F a).im=0 := by
  intro j hj a ha
  by_cases hshared : ∃ i≤n,a∈markedFibre F i
  · obtain ⟨i,_,hia⟩ := hshared
    rw [markedFibre_normalizedValue F i a hia hFroots hF]
    exact Complex.natCast_im i
  · have hzero := hExclusive j hj a ha hshared
    subst a
    have hGd : G.denom.natDegree=0 := by
      by_contra! hh
      have hd := ratFunc_denom_eq_X_pow G hGroots
      have hr : (0:ℂ)∈(fibrePolynomial G.num G.denom.natDegree (j:ℂ)).roots := by
        rw [fibrePolynomial,← hd]
        exact Multiset.mem_toFinset.mp ha
      exact (fibre_root_nonzero G.num _ (ratFunc_num_constant_ne_zero G hGroots (by omega))
        (by omega) _ _ hr) rfl
    have hFd : F.denom.natDegree=0 := by rcases hmode with h|h <;> omega
    have hd := ratFunc_denom_eq_X_pow F hFroots
    have hd1 : F.denom=(1:ℂ[X]) := by rw [hd,hFd,pow_zero]
    rw [Polynomial.coeff_zero_eq_eval_zero] at hFzeroReal
    simpa only [normalizedMapAt,hd1,eval_one,div_one] using hFzeroReal

theorem actualLateRhoAffine
    (F G : RatFunc ℂ) (n : ℕ) (_hn : 0<n)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hdegree : F.num.natDegree<G.num.natDegree)
    (hReal : ∀ j≤n,∀ a∈markedFibre G j,(normalizedMapAt F a).im=0) :
    ∃ E C₀ : ℝ, ∀ j≤n,
      (∑ a∈markedFibre G j,(markedMultiplicity G j a:ℝ)*lateRho F n a)=E*(j:ℝ)+C₀ := by
  let A : ℂ[X] := C (1/(n:ℂ)^2)*X^2
  have hA : A.natDegree≤2 := by
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hD : A.natDegree*F.num.natDegree<2*G.num.natDegree :=
    (Nat.mul_le_mul_right F.num.natDegree hA).trans_lt (Nat.mul_lt_mul_of_pos_left hdegree (by decide))
  obtain ⟨T,ht,hEval⟩ := actualReverseTrace_polynomial F G A n hFroots hGroots hF hG hmode hD
  refine ⟨(T.coeff 1).re,(T.coeff 0).re,?_⟩
  intro j hj
  have hh := congrArg Complex.reAddGroupHom (hEval (j:ℂ))
  simp only [map_sum,Complex.coe_reAddGroupHom] at hh
  have hp := Polynomial.eq_X_add_C_of_natDegree_le_one ht
  have hTreal : (T.eval (j:ℂ)).re=(T.coeff 1).re*(j:ℝ)+(T.coeff 0).re := by
    conv_lhs => rw [hp]
    simp only [eval_add,eval_mul,eval_C,eval_X,Complex.add_re,Complex.mul_re,
      Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero]
  rw [hTreal] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro a ha
  have hre : ((normalizedMapAt F a).re:ℂ)=normalizedMapAt F a := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using (hReal j hj a ha).symm
  have hcast : (((markedMultiplicity G j a:ℝ)*lateRho F n a:ℝ):ℂ)=
      (markedMultiplicity G j a:ℂ)*A.eval ((n:ℂ)-2*normalizedMapAt F a) := by
    unfold A lateRho reverseRho
    rw [← hre]
    simp only [eval_mul,eval_C,eval_pow,eval_X,Complex.ofReal_re]
    push_cast
    ring
  simpa only [Complex.ofReal_re,markedMultiplicity] using congrArg Complex.re hcast

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.reverseRho_sum
#print axioms Conjectures.Erdos.P931.UpperEndpoint.markedFibre_normalizedValue
#print axioms Conjectures.Erdos.P931.UpperEndpoint.lateSharedReal
#print axioms Conjectures.Erdos.P931.UpperEndpoint.actualLateRhoAffine
