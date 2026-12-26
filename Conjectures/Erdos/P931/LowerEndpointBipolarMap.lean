module
public import Conjectures.Erdos.P931.LowerEndpointReciprocal
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Actual normalized double-pole rational map
A reduced fraction whose finite poles are all at zero really has a monomial
denominator. Its numerator has nonzero constant coefficient by coprimality;
these conditions in the reciprocal trace theorem are consequences, not
extra geometric assertions. The final theorem applies directly to the
actual reduced numerator and denominator.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem monic_eq_X_pow_of_roots_zero [IsAlgClosed K] (p : K[X])
    (hm : p.Monic) (hroots : ∀ a∈p.roots, a=0) :
    p=X^p.natDegree := by
  classical
  have hr := Multiset.eq_replicate_card.mpr hroots
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (show p.roots.card=p.natDegree from IsAlgClosed.card_roots_eq_natDegree)
  rw [hm.leadingCoeff,map_one,one_mul] at hfac
  calc
    p = (p.roots.map fun a => X-C a).prod := hfac.symm
    _ = X^p.natDegree := by
      rw [hr,Multiset.map_replicate,Multiset.prod_replicate,
        C_0,sub_zero,IsAlgClosed.card_roots_eq_natDegree]

/-- Roots of the actual reduced denominator are the finite poles. If
all finite poles are zero, this gives the monomial denominator. -/
theorem ratFunc_denom_eq_X_pow [IsAlgClosed K] (f : RatFunc K)
    (hroots : ∀ a∈f.denom.roots, a=0) :
    f.denom=X^f.denom.natDegree :=
  monic_eq_X_pow_of_roots_zero _ (RatFunc.monic_denom f) hroots

theorem ratFunc_num_constant_ne_zero [IsAlgClosed K] (f : RatFunc K)
    (hroots : ∀ a∈f.denom.roots, a=0) (hd : 0<f.denom.natDegree) :
    f.num.coeff 0≠0 := by
  intro hnum
  obtain ⟨u,v,hbez⟩ := RatFunc.isCoprime_num_denom f
  have hn : f.num.eval 0=0 := by rwa [← coeff_zero_eq_eval_zero]
  have hn' : f.denom.eval 0=0 := by
    rw [ratFunc_denom_eq_X_pow f hroots,eval_pow,eval_X,zero_pow (Nat.ne_of_gt hd)]
  have hh := congrArg (Polynomial.eval 0) hbez
  simp only [eval_add,eval_mul,hn,hn',mul_zero,add_zero,eval_one] at hh
  exact zero_ne_one hh

theorem ratFunc_bipolar_fraction [IsAlgClosed K] (f : RatFunc K)
    (hroots : ∀ a∈f.denom.roots, a=0) :
    f = algebraMap K[X] (RatFunc K) f.num /
      algebraMap K[X] (RatFunc K) (X^f.denom.natDegree) := by
  rw [← ratFunc_denom_eq_X_pow f hroots,RatFunc.num_div_denom]

/-- A genuine two-pole RatFunc, using its reduced numerator and denominator,
has the proportional trace bound. No monomial-denominator assertion or
numerator nonvanishing assumption is imposed on the caller. -/
theorem actualRatFunc_bipolar_trace [IsAlgClosed K]
    (f : RatFunc K) (U V : K[X]) (e g k : ℕ)
    (hroots : ∀ a∈f.denom.roots, a=0)
    (hd : 0<f.denom.natDegree) (hp : f.denom.natDegree<f.num.natDegree)
    (hcross : f.denom.natDegree*e=(f.num.natDegree-f.denom.natDegree)*g)
    (hU : U.natDegree≤k*e) (hV : V.natDegree≤k*g) :
    ∃ T : K[X], f.num.natDegree*T.natDegree≤k*(e+g) ∧
      ∀ v, T.eval v=
        ((f.num-C v*f.denom).roots.map fun a => U.eval a+V.eval a⁻¹).sum := by
  obtain ⟨T,hT,hEval⟩ := proportionalLaurentTrace_degree f.num U V f.denom.natDegree
    e g k (ratFunc_num_constant_ne_zero f hroots hd) hd hp hcross hU hV
  refine ⟨T,hT,?_⟩
  intro v
  rw [hEval,actualLaurentTrace,fibrePolynomial,← ratFunc_denom_eq_X_pow f hroots]

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.monic_eq_X_pow_of_roots_zero
#print axioms Conjectures.Erdos.P931.LowerEndpoint.ratFunc_num_constant_ne_zero
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualRatFunc_bipolar_trace
