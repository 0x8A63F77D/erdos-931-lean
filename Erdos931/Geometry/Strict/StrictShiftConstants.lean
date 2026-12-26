module
public import Erdos931.Geometry.Strict.StrictPeriodicRelationDegree
public import Erdos931.Geometry.Interior.StrictInteriorDifferenceLeading
public import Mathlib.Algebra.Polynomial.Eval.Subring

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A nonzero additive translation fixes only constant polynomials. -/
theorem strictShift_poly_constant (h : K) (hh : h≠0) (p : K[X])
    (hp : taylor h p=p) : p.natDegree=0 := by
  by_contra hz
  have htop := strictDifference_top h p (p.natDegree-1) (by omega)
  unfold strictDifference at htop
  rw [hp,sub_self,coeff_zero,show p.natDegree-1+1=p.natDegree by omega,coeff_natDegree] at htop
  have hc : (p.natDegree:K)≠0 := by exact_mod_cast hz
  have hne : p.leadingCoeff≠0 := by
    intro he
    have hp0 := leadingCoeff_eq_zero.mp he
    simp [hp0] at hz
  exact (mul_ne_zero (mul_ne_zero hc hh) hne) htop.symm

/-- A nonzero additive translation fixes only base constants in K(X).
The reduced denominator argument avoids any algebraic-closedness
assumption or counting of finite poles. -/
theorem strictShift_rat_constant (h : K) (hh : h≠0) (f : RatFunc K)
    (hf : strictRatShift h f=f) : ∃ c : K,f=algebraMap K (RatFunc K) c := by
  have he : algebraMap K[X] (RatFunc K) (taylor h f.num)/
      algebraMap K[X] (RatFunc K) (taylor h f.denom)=f := by
    rw [← strictRatShift_poly,← strictRatShift_poly,← map_div₀,RatFunc.num_div_denom,hf]
  have hd : f.denom∣taylor h f.denom := by
    have hd := RatFunc.denom_div_dvd (taylor h f.num) (taylor h f.denom)
    rwa [he] at hd
  have hm : (taylor h f.denom).Monic := by
    unfold Monic
    rw [leadingCoeff_taylor,RatFunc.monic_denom f]
  have hden : taylor h f.denom=f.denom :=
    eq_of_monic_of_dvd_of_natDegree_le (RatFunc.monic_denom f) hm hd (by rw [natDegree_taylor])
  have hnum : taylor h f.num=f.num := by
    rw [hden] at he
    have hc := (RatFunc.num_mul_eq_mul_denom_iff f.denom_ne_zero).mpr he.symm
    exact mul_right_cancel₀ f.denom_ne_zero hc.symm
  have hd0 := strictShift_poly_constant h hh f.denom hden
  have hn0 := strictShift_poly_constant h hh f.num hnum
  have hd1 : f.denom=1 := by
    have hc : f.denom.coeff 0=1 := by
      rw [← hd0,coeff_natDegree,RatFunc.monic_denom]
    exact (eq_C_of_natDegree_eq_zero hd0).trans (by rw [hc,C_1])
  refine ⟨f.num.coeff 0,?_⟩
  calc
    f = algebraMap K[X] (RatFunc K) f.num/algebraMap K[X] (RatFunc K) f.denom :=
      (RatFunc.num_div_denom f).symm
    _ = _ := by rw [hd1,eq_C_of_natDegree_eq_zero hn0,map_one,div_one,coeff_C_zero]; rfl

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictShift_poly_constant
#print axioms Conjectures.Erdos.P931.strictShift_rat_constant
