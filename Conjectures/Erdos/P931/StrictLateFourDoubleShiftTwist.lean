module
public import Conjectures.Erdos.P931.StrictLateFourDoubleShiftGrid
public import Conjectures.Erdos.P931.StrictLateFourFactorUpper

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem strictLateFour_doubleShift_twisted (k e : ℕ) (he : 6≤e) (h a b : K)
    (hH : taylor h (strictAPRootPoly k)*(X-C b)=strictAPRootPoly k*(X-C a))
    (p : Fin 14→K[X]) :
    strictLateFourTwistedFactorRow k (strictLateFourDoubleShift e h a b p)=
      C (C ((algebraMap K[X] (RatFunc K) (X-C b))^e))*
        (strictFactorShift h (strictLateFourTwistedFactorRow k p)-
          strictLateFourTwistedFactorRow k p) := by
  ext s v
  rw [coeff_C_mul,coeff_C_mul,coeff_sub,coeff_sub,strictFactorShift_coeff]
  unfold strictLateFourTwistedFactorRow strictLateFourRow
  simp only [finsetSum_coeff]
  rw [map_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : s=strictLateFourS i
  · by_cases hv : v=strictLateFourV i
    · simp only [coeff_monomial_apply,hs,hv,ite_true]
      have hsi : strictLateFourS i≤e := by unfold strictLateFourS; have := i.isLt; omega
      change algebraMap K[X] (RatFunc K)
        (strictShiftLayer e (strictLateFourS i) h a b (p i)*strictAPRootPoly k^strictLateFourS i)=_
      rw [mul_comm (strictShiftLayer e (strictLateFourS i) h a b (p i)),
        strictShiftLayer_twist e (strictLateFourS i) hsi h a b (strictAPRootPoly k) (p i) hH,
        map_mul,map_pow,map_sub,strictRatShift_poly]
      rw [mul_comm (p i) (strictAPRootPoly k^strictLateFourS i),map_sub]
    · simp [hs,Ne.symm hv]
  · simp [Ne.symm hs]

variable [DecidableEq K]

theorem strictLateFourShiftTransport_actual (k M D : ℕ) :
    strictLateFourShiftTransport (K:=K) k M D := by
  constructor
  · intro j p h hh
    rcases hh with rfl|rfl
    · refine ⟨⟨_,strictLateFour_Nshift_pos k M D j p⟩,
        (algebraMap K[X] (RatFunc K) (X-C ((k:K)-1)))^8,?_,?_⟩
      · exact pow_ne_zero _ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
          (X_sub_C_ne_zero _))
      · exact strictLateFour_doubleShift_twisted k 8 (by decide) _ _ _
          (strictAPRootPoly_shift_pos k) p.val
    · refine ⟨⟨_,strictLateFour_Nshift_neg k M D j p⟩,
        (algebraMap K[X] (RatFunc K) (X-C (1-(k:K))))^8,?_,?_⟩
      · exact pow_ne_zero _ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
          (X_sub_C_ne_zero _))
      · exact strictLateFour_doubleShift_twisted k 8 (by decide) _ _ _
          (strictAPRootPoly_shift_neg k) p.val
  · intro j p h hh
    rcases hh with rfl|rfl
    · refine ⟨⟨_,strictLateFour_Ushift_pos k M D j p⟩,
        (algebraMap K[X] (RatFunc K) (X-C ((k:K)-1)))^7,?_,?_⟩
      · exact pow_ne_zero _ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
          (X_sub_C_ne_zero _))
      · exact strictLateFour_doubleShift_twisted k 7 (by decide) _ _ _
          (strictAPRootPoly_shift_pos k) p.val
    · refine ⟨⟨_,strictLateFour_Ushift_neg k M D j p⟩,
        (algebraMap K[X] (RatFunc K) (X-C (1-(k:K))))^7,?_,?_⟩
      · exact pow_ne_zero _ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
          (X_sub_C_ne_zero _))
      · exact strictLateFour_doubleShift_twisted k 7 (by decide) _ _ _
          (strictAPRootPoly_shift_neg k) p.val

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFour_doubleShift_twisted
#print axioms Conjectures.Erdos.P931.strictLateFourShiftTransport_actual
