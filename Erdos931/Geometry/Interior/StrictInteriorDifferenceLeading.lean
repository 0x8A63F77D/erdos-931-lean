module
public import Erdos931.Geometry.Interior.StrictInteriorTwoSidedRank
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# The leading coefficients of genuine consecutive additive differences
Weighted by X^j, the j-th difference has the original degree cap, and
its top coefficient is the leading coefficient times h^j and the
falling-factorial polynomial evaluated at the original degree.
-/
public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K]

@[expose] def strictDifference (h : K) (p : K[X]) : K[X] := taylor h p-p

theorem strictDifference_zero (h : K) : strictDifference h (0:K[X])=0 := by simp [strictDifference]

theorem strictDifference_constant (h : K) (p : K[X]) (hp : p.natDegree=0) :
    strictDifference h p=0 := by
  rw [eq_C_of_natDegree_eq_zero hp]
  simp [strictDifference]

theorem strictDifference_natDegree_le (h : K) (p : K[X]) (d : ℕ)
    (hp : p.natDegree≤d+1) : (strictDifference h p).natDegree≤d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro r hr
  unfold strictDifference
  rw [coeff_sub]
  by_cases he : r=p.natDegree
  · rw [he,coeff_taylor_natDegree,coeff_natDegree,sub_self]
  · have hlt : p.natDegree<r := by omega
    rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]),coeff_eq_zero_of_natDegree_lt hlt,sub_self]

/-- If degree ≤ d+1, the d-th coefficient of the first difference
is exactly h(d+1) times the (d+1)-st original coefficient. -/
theorem strictDifference_top (h : K) (p : K[X]) (d : ℕ)
    (hp : p.natDegree≤d+1) :
    (strictDifference h p).coeff d=(d+1:ℕ)*h*p.coeff (d+1) := by
  have he : hasseDeriv d p=
      C (p.coeff d)+C (((d+1:ℕ):K)*p.coeff (d+1))*X := by
    ext r
    rw [hasseDeriv_coeff,coeff_add,coeff_C,coeff_C_mul_X]
    by_cases hx : r=0
    · subst r
      simp
    · by_cases hy : r=1
      · subst r
        rw [show 1+d=d+1 by omega,Nat.choose_succ_self_right]
        simp
      · have hlt : p.natDegree<r+d := by omega
        rw [coeff_eq_zero_of_natDegree_lt hlt]
        simp [hx,hy]
  rw [strictDifference,coeff_sub,taylor_coeff,he]
  simp only [eval_add,eval_C,eval_mul,eval_X]
  push_cast
  ring

/-- Monic polynomial x(x-1)...(x-(j-1)). -/
@[expose] def strictFallingPoly (j : ℕ) : K[X] :=
  ∏ i∈Finset.range j,(X-C (i:K))

theorem strictFallingPoly_monic (j : ℕ) : (strictFallingPoly (K:=K) j).Monic :=
  monic_prod_of_monic _ _ (fun _i _=>monic_X_sub_C _)

theorem strictFallingPoly_degree (j : ℕ) : (strictFallingPoly (K:=K) j).natDegree=j := by
  unfold strictFallingPoly
  rw [natDegree_prod_of_monic _ _ (fun _i _=>monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  rfl

theorem strictFallingPoly_eval_succ (x : K) (j : ℕ) :
    (strictFallingPoly (K:=K) (j+1)).eval x=
      (strictFallingPoly (K:=K) j).eval x*(x-j) := by
  unfold strictFallingPoly
  rw [Finset.prod_range_succ,eval_mul]
  simp

theorem strictFallingPoly_eval_zero (d j : ℕ) (hd : d<j) :
    (strictFallingPoly (K:=K) j).eval (d:K)=0 := by
  rw [strictFallingPoly,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hd) (by simp)

/-- Simultaneous degree and leading coefficient estimates, including
vanishing of all differences beyond the degree. -/
theorem strictDifference_iter_data (h : K) (p : K[X]) (d : ℕ) (hp : p.natDegree≤d) :
    ∀ j,
      ((strictDifference h)^[j] p).natDegree≤d-j ∧
      (j≤d→((strictDifference h)^[j] p).coeff (d-j)=
        p.coeff d*h^j*(strictFallingPoly j).eval (d:K)) ∧
      (d<j→(strictDifference h)^[j] p=0) := by
  intro j
  induction j with
  | zero => simp [strictFallingPoly,hp]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    by_cases hj : j+1≤d
    · have he : d-j=(d-(j+1))+1 := by omega
      have hprev := ih.1
      rw [he] at hprev
      refine ⟨strictDifference_natDegree_le h _ _ hprev,?_ ,?_⟩
      · intro _
        rw [strictDifference_top h _ _ hprev,← he,ih.2.1 (by omega),strictFallingPoly_eval_succ,
          pow_succ]
        have hcast : ((d-j:ℕ):K)=(d:K)-j := Nat.cast_sub (by omega)
        rw [hcast]
        ring
      · omega
    · have hdj : d≤j := by omega
      have h0 : strictDifference h ((strictDifference h)^[j] p)=0 :=
        strictDifference_constant h _ (by have := ih.1; omega)
      rw [h0]
      simp
      omega

@[expose] def strictWeightedDifference (h : K) (j : ℕ) (p : K[X]) : K[X] :=
  X^j*((strictDifference h)^[j] p)

theorem strictWeightedDifference_degree (h : K) (p : K[X]) (d j : ℕ)
    (hp : p.natDegree≤d) : (strictWeightedDifference h j p).natDegree≤d := by
  have hi := strictDifference_iter_data h p d hp j
  unfold strictWeightedDifference
  by_cases he : j≤d
  · have hmul := natDegree_mul_le (p:=(X^j:K[X])) (q:=((strictDifference h)^[j] p))
    rw [natDegree_X_pow] at hmul
    omega
  · rw [hi.2.2 (by omega),mul_zero,natDegree_zero]
    omega

theorem strictWeightedDifference_top (h : K) (p : K[X]) (d j : ℕ)
    (hp : p.natDegree≤d) :
    (strictWeightedDifference h j p).coeff d=
      p.coeff d*h^j*(strictFallingPoly j).eval (d:K) := by
  have hi := strictDifference_iter_data h p d hp j
  unfold strictWeightedDifference
  by_cases he : j≤d
  · rw [coeff_X_pow_mul',ite_eq_left he]
    exact hi.2.1 he
  · rw [hi.2.2 (by omega),mul_zero,coeff_zero,strictFallingPoly_eval_zero _ _ (by omega),mul_zero]

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDifference_top
#print axioms Conjectures.Erdos.P931.strictDifference_iter_data
#print axioms Conjectures.Erdos.P931.strictWeightedDifference_degree
#print axioms Conjectures.Erdos.P931.strictWeightedDifference_top
#print axioms Conjectures.Erdos.P931.strictFallingPoly_monic
#print axioms Conjectures.Erdos.P931.strictFallingPoly_degree
