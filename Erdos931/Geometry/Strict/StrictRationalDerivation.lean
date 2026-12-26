module
public import Erdos931.Geometry.Late.StrictLateFourVanishing
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped LaurentSeries
noncomputable section
variable {K : Type*} [Field K]

/-- The actual reduced-fraction derivative is a derivation over K.
All identities use the already verified local Laurent transport. -/
def strictRationalDerivation : Derivation K (RatFunc K) (RatFunc K) where
  toFun := rationalDerivative
  map_add' f g := by
    apply localRatAlg_injective (0:K)
    simp only [localRatDerivative_commutes,map_add]
  map_smul' c f := by
    apply localRatAlg_injective (0:K)
    change localRatAlg (0:K) (rationalDerivative (c•f))=
      localRatAlg (0:K) (c•rationalDerivative f)
    have ht (g : RatFunc K) : localRatAlg (0:K) (c•g)=c•localRatAlg (0:K) g := by
      rw [Algebra.smul_def,map_mul,localRatAlg_constant,seriesConstant,HahnSeries.single_zero_mul_eq_smul]
    rw [localRatDerivative_commutes,ht,LinearMap.map_smul,ht,localRatDerivative_commutes]
  map_one_eq_zero' := by
    apply localRatAlg_injective (0:K)
    change localRatAlg (0:K) (rationalDerivative 1)=localRatAlg (0:K) 0
    rw [localRatDerivative_commutes,map_one,map_zero]
    ext j
    rw [coeff_derivative_laurent]
    by_cases h : j+1=0
    · simp [h]
    · simp [HahnSeries.coeff_one,h]
  leibniz' f g := by
    apply localRatAlg_injective (0:K)
    change localRatAlg (0:K) (rationalDerivative (f*g))=localRatAlg (0:K) (f*rationalDerivative g+g*rationalDerivative f)
    rw [localRatDerivative_commutes,map_mul,laurent_derivative_mul]
    simp only [map_add,map_mul,localRatDerivative_commutes]
    ring

/-- In characteristic zero the only rational functions killed by the
actual derivation are base-field constants. -/
theorem strictRationalDerivation_constants [CharZero K] (f : RatFunc K)
    (h : strictRationalDerivation (K:=K) f=0) : ∃ c : K,f=algebraMap K (RatFunc K) c := by
  let s := localRatAlg (0:K) f
  let c := s.coeff 0
  have hs : LaurentSeries.derivative K s=0 := by
    change rationalDerivative f=0 at h
    rw [← localRatDerivative_commutes,h,map_zero]
  have hform : s=seriesConstant c := by
    ext j
    by_cases hj : j=0
    · subst j
      exact (seriesConstant_coeff c).symm
    · have hh := congrArg (fun g : LS K=>g.coeff (j-1)) hs
      rw [coeff_derivative_laurent,show j-1+1=j by omega,HahnSeries.coeff_zero] at hh
      have hne : (j:K)≠0 := by exact_mod_cast hj
      have hz := (mul_eq_zero.mp hh).resolve_left hne
      simp [seriesConstant,hj,hz]
  refine ⟨c,?_⟩
  apply localRatAlg_injective (0:K)
  rw [localRatAlg_constant]
  exact hform

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRationalDerivation
#print axioms Conjectures.Erdos.P931.strictRationalDerivation_constants
