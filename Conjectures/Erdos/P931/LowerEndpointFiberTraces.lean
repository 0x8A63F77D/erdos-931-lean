module
public import Conjectures.Erdos.P931.FiberNewtonTrace
public import Mathlib.Data.Rat.Cast.Lemmas
public import Conjectures.Erdos.P931.LowerEndpointTables
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Actual polynomial-fibre trace and symmetric affine cancellation

The trace is the sum of U over the roots of p-v, including multiplicity.
The second trace identity arises from the degree-one bound and the
symmetry of the binomial-square weights. The first degree estimate is
also a genuine trace polynomial of W². The conversion of the local
endpoint residue formula into the first trace's reciprocal-e summands
and the Laurent (two-pole) transport are separate from this module.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def actualFibreTrace (p : K[X]) (d : ℕ) (U : K[X]) (v : K) : K :=
  ((fibrePolynomial p d v).roots.map fun a => U.eval a).sum

/-- The exact root sum counts each finite point with its true root
multiplicity, including ramified points. -/
theorem actualFibreTrace_eq_sum [DecidableEq K] (p : K[X]) (d : ℕ) (U : K[X]) (v : K) :
    actualFibreTrace p d U v =
      ∑ a ∈ (fibrePolynomial p d v).roots.toFinset,
        (rootMultiplicity a (fibrePolynomial p d v):K)*U.eval a := by
  classical
  simp only [actualFibreTrace,Finset.sum_multiset_map_count,count_roots,nsmul_eq_mul]

/-- Degree of the actual trace, for any polynomial U and rational
parameter p/X^d. This handles the single-pole model at d=0 and the
nonnegative parameter powers for the double-pole model. -/
theorem actualFibreTrace_degree [IsAlgClosed K] (p U : K[X]) (d : ℕ)
    (hp : d<p.natDegree) :
    ∃ T : K[X], (p.natDegree-d)*T.natDegree≤U.natDegree ∧
      ∀ v, T.eval v=actualFibreTrace p d U v := by
  classical
  choose P hd he using fun n => fibrePowerTrace p d n hp
  let T : K[X] := ∑ n∈Finset.range (U.natDegree+1), C (U.coeff n)*P n
  refine ⟨T,?_ ,?_⟩
  · apply weightedSum_le _ _ _ _ (by omega : 0<p.natDegree-d)
    intro n hn
    have hh := (Nat.mul_le_mul_left (p.natDegree-d) (natDegree_C_mul_le (U.coeff n) (P n))).trans (hd n)
    exact hh.trans (by have := Finset.mem_range.mp hn; omega)
  · intro v
    unfold T actualFibreTrace
    simp only [eval_finsetSum,eval_mul,eval_C,he]
    simp_rw [eval_eq_sum_range (p:=U)]
    rw [Multiset.sum_map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Multiset.sum_map_mul_left]
    rfl

/-- First lower-endpoint trace polynomial, retaining actual ramification
multiplicities. Here W is proportional to tG'; its degree bound is the
only information needed for this trace-degree conclusion. -/
theorem firstTrace_polynomial [IsAlgClosed K] [DecidableEq K] (F W : K[X]) (D : ℕ)
    (hF : 0<F.natDegree) (hW : W.natDegree≤D) :
    ∃ T : K[X], F.natDegree*T.natDegree≤2*D ∧
      ∀ v, T.eval v =
        ∑ a ∈ (F-C v).roots.toFinset,
          (rootMultiplicity a (F-C v):K)*(W.eval a)^2 := by
  obtain ⟨T,hT,hEval⟩ := actualFibreTrace_degree F (W^2) 0 hF
  have hpow : (W^2).natDegree≤2*D := by
    calc
      _ ≤ 2*W.natDegree := by
        rw [pow_two,two_mul]
        exact natDegree_mul_le
      _ ≤ _ := Nat.mul_le_mul_left 2 hW
  refine ⟨T,(by simpa only [Nat.sub_zero] using hT.trans hpow),?_⟩
  intro v
  rw [hEval,actualFibreTrace_eq_sum]
  simp only [fibrePolynomial,pow_zero,mul_one,eval_pow]

/-- Binomial-square weights on actual consecutive late labels. -/
def binomialWeight (q : ℕ) (i : Fin q) : K :=
  ((Nat.choose (q-1) i.val : K))^2

theorem binomialWeight_rev (q : ℕ) (i : Fin q) :
    binomialWeight (K:=K) q i.rev=binomialWeight q i := by
  unfold binomialWeight
  rw [show i.rev.val=q-1-i.val by rw [Fin.val_rev]; omega,
    Nat.choose_symm (by have := i.isLt; omega)]

theorem binomialWeight_sum (q : ℕ) (hq : 0<q) :
    ∑ i : Fin q, binomialWeight (K:=K) q i =
      (Nat.choose (2*(q-1)) (q-1) : K) := by
  unfold binomialWeight
  simp only [← Nat.cast_pow,← Nat.cast_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => ((q-1).choose i)^2)]
  simpa only [show q-1+1=q by omega] using Nat.sum_range_choose_sq (q-1)

/-- The field-valued weights agree exactly with the arithmetic checker. -/
theorem binomialWeight_eq_lateWeight (q : ℕ) (i : Fin q) :
    binomialWeight (K:=K) q i=(lateWeight q i.val:K) := by
  unfold binomialWeight lateWeight
  rw [binom_eq_choose]
  simp only [Rat.cast_pow,Rat.cast_natCast]

variable [CharZero K]

theorem mean_eq_lateMean (q : ℕ) :
    (Nat.choose (2*(q-1)) (q-1):K)/(q:K)=(lateMean q:K) := by
  unfold lateMean lateZ
  rw [binom_eq_choose,show 2*(q-1)=2*q-2 by omega]
  simp only [Rat.cast_div,Rat.cast_natCast]

/-- For any polynomial of degree at most one, the symmetric weighted mean
agrees with the ordinary mean on consecutive labels. We prove the
cancellation directly, using the same reversal permutation for every
term rather than an independent trace per point. -/
theorem symmetricAffineCancellation (q : ℕ) (hq : 0<q)
    (w : Fin q → K) (hw : ∀ i, w i.rev=w i)
    (T : K[X]) (hT : T.natDegree≤1) :
    ∑ i : Fin q, (w i-(∑ j : Fin q,w j)/(q:K))*T.eval (i.val:K)=0 := by
  classical
  let A : Fin q→K := fun i => w i-(∑ j : Fin q,w j)/(q:K)
  have hqK : (q:K)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hA : ∑ i : Fin q,A i=0 := by
    unfold A
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hqK]
    simp
  have hAr (i : Fin q) : A i.rev=A i := by unfold A; rw [hw]
  have hpair (i : Fin q) :
      T.eval (i.val:K)+T.eval (i.rev.val:K) =
        T.coeff 1*((q-1:ℕ):K)+2*T.coeff 0 := by
    have hp := Polynomial.eq_X_add_C_of_natDegree_le_one hT
    have hval : (i.val:K)+(i.rev.val:K)=((q-1:ℕ):K) := by
      rw [← Nat.cast_add]
      congr 1
      rw [Fin.val_rev]
      have := i.isLt
      omega
    conv_lhs => rw [hp]
    simp only [eval_add,eval_mul,eval_C,eval_X]
    rw [show T.coeff 1*(i.val:K)+T.coeff 0+
      (T.coeff 1*(i.rev.val:K)+T.coeff 0) =
      T.coeff 1*((i.val:K)+(i.rev.val:K))+2*T.coeff 0 by ring,hval]
  let B := T.coeff 1*((q-1:ℕ):K)+2*T.coeff 0
  have hsum : (∑ i : Fin q,A i*T.eval (i.rev.val:K)) =
      ∑ i : Fin q,A i*T.eval (i.val:K) := by
    have h := Equiv.sum_comp (Fin.revPerm (n:=q)) (fun i => A i*T.eval (i.val:K))
    simpa only [Function.comp_apply,Fin.revPerm_apply,hAr] using h
  have hzero : (2:K)*(∑ i : Fin q,A i*T.eval (i.val:K))=0 := by
    calc
      _ = (∑ i : Fin q,A i*T.eval (i.val:K))+
          (∑ i : Fin q,A i*T.eval (i.rev.val:K)) := by rw [hsum,two_mul]
      _ = ∑ i : Fin q,A i*(T.eval (i.val:K)+T.eval (i.rev.val:K)) := by
        simp only [mul_add,Finset.sum_add_distrib]
      _ = ∑ i : Fin q,A i*B := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hpair]
      _ = 0 := by rw [← Finset.sum_mul,hA,zero_mul]
  exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

/-- Second lower-endpoint trace for a polynomial pair.  At any ratio
with the strict inequality deg A · deg F < 2 · deg G, the trace of
A(L-2F) over G is affine, so the exact binomial weights cancel. -/
theorem secondTrace_polynomial [IsAlgClosed K] [DecidableEq K] (F G A : K[X]) (L q : ℕ)
    (hq : 0<q) (hG : 0<G.natDegree)
    (hdeg : A.natDegree*F.natDegree<2*G.natDegree) :
    ∑ i : Fin q,
      (binomialWeight (K:=K) q i-
        (Nat.choose (2*(q-1)) (q-1):K)/(q:K))*
        (∑ a∈(G-C (i.val:K)).roots.toFinset,
          (rootMultiplicity a (G-C (i.val:K)):K)*A.eval ((L:K)-2*F.eval a))=0 := by
  let U := A.comp (C (L:K)-C (2:K)*F)
  have hu : U.natDegree≤A.natDegree*F.natDegree := by
    apply natDegree_comp_le.trans
    apply Nat.mul_le_mul_left
    have h₀ : (C (L:K)).natDegree≤F.natDegree := by
      rw [natDegree_C]
      exact Nat.zero_le _
    have h₁ : (C (2:K)*F).natDegree≤F.natDegree := natDegree_C_mul_le _ _
    simpa only [max_self] using natDegree_sub_le_of_le h₀ h₁
  obtain ⟨T,hT,hEval⟩ := actualFibreTrace_degree G U 0 hG
  have ht : T.natDegree≤1 := by
    have hh := hT.trans hu
    rw [Nat.sub_zero] at hh
    have hh' := hh.trans_lt hdeg
    by_contra! h
    have hn := Nat.mul_le_mul_left G.natDegree (show 2≤T.natDegree by omega)
    rw [Nat.mul_comm G.natDegree 2] at hn
    exact (not_le_of_gt hh') hn
  have hc := symmetricAffineCancellation q hq (binomialWeight (K:=K) q)
    (binomialWeight_rev q) T ht
  rw [binomialWeight_sum q hq] at hc
  simp_rw [hEval,actualFibreTrace_eq_sum, fibrePolynomial,pow_zero,mul_one,
    U,eval_comp,eval_sub,eval_mul,eval_C] at hc
  exact hc

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualFibreTrace_eq_sum
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualFibreTrace_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.firstTrace_polynomial
#print axioms Conjectures.Erdos.P931.LowerEndpoint.binomialWeight_sum
#print axioms Conjectures.Erdos.P931.LowerEndpoint.secondTrace_polynomial
