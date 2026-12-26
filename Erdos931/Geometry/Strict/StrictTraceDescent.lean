module
public import Erdos931.Geometry.Strict.StrictTraceNonzero
public import Erdos931.Geometry.Strict.StrictMultiplicativeDifferential

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial IntermediateField
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- F^{-1} belongs to every intermediate field containing F.
The actual extension has finite dimension. -/
theorem strictTrace_finite (W : RatFunc K) (hW : ¬∃ c : K,W=RatFunc.C c) :
    FiniteDimensional (IntermediateField.adjoin K {W}) (RatFunc K) := by
  let _ := IntermediateField.adjoin.finiteDimensional (W.isAlgebraic_adjoin_simple_X hW).isIntegral
  exact FiniteDimensional.of_injective (RatFunc.IntermediateField.adjoinXEquiv (IntermediateField.adjoin K {W})).symm.toLinearMap (RatFunc.IntermediateField.adjoinXEquiv (IntermediateField.adjoin K {W})).symm.injective

/-- Actual pole-fibre trace descends a multiplicative solution to any
stable intermediate field containing F; the nonzero trace is proved
by the exact padded resultant, rather than postulated. -/
theorem strictTracePole_descent (F : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c)
    (hdeg : F.denom.natDegree<F.num.natDegree)
    (U V : K[X]) (Q n : ℕ) (hQ : F.denom=(X:K[X])^Q)
    (hqm : Q≤F.num.natDegree) (hU : U.natDegree=n) (hV : V.natDegree=n)
    (hlead : U.leadingCoeff=V.leadingCoeff) (hV0 : V≠0)
    (hval : Q≠0 → U.coeff 0=V.coeff 0 ∧ V.coeff 0≠0)
    (E : IntermediateField K (RatFunc K)) (hFE : F∈E)
    (δ : Derivation K (RatFunc K) (RatFunc K)) (hc : ∀ x∈E,δ x∈E)
    (hconst : ∀ x,δ x=0→x∈E)
    (a : E)
    (hd : δ (algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) V)
      =(a:RatFunc K)*(algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) V)) :
    algebraMap K[X] (RatFunc K) U/algebraMap K[X] (RatFunc K) V∈E := by
  let W := F⁻¹
  let B := IntermediateField.adjoin K {W}
  let x := algebraMap K[X] (RatFunc K) U/algebraMap K[X] (RatFunc K) V
  have hW : ¬∃ c : K,W=RatFunc.C c := by
    rintro ⟨c,hc⟩
    exact hF ⟨c⁻¹,by rw [← inv_inv F,show F⁻¹=W from rfl,hc,map_inv₀]⟩
  let _ : FiniteDimensional B (RatFunc K) := strictTrace_finite W hW
  have hBE : B≤E := IntermediateField.adjoin_le_iff.mpr (by intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact E.inv_mem hFE)
  let _ := (IntermediateField.inclusion hBE).toAlgebra
  have : IsScalarTower B E (RatFunc K) := .of_algebraMap_eq' rfl
  let _ : FiniteDimensional B E := FiniteDimensional.of_injective
    (IsScalarTower.toAlgHom B E (RatFunc K)).toLinearMap (IsScalarTower.toAlgHom B E (RatFunc K)).injective
  let _ : FiniteDimensional E (RatFunc K) := Module.Finite.of_restrictScalars_finite B E (RatFunc K)
  have ht : Algebra.trace B (RatFunc K) x≠0 := strictTracePole_nonzero F hF hdeg U V Q n hQ hqm hU hV hlead hV0 hval
  have htrace : (minpoly E x).nextCoeff≠0 := by
    intro hz
    have he : Algebra.trace E (RatFunc K) x=0 := by rw [trace_eq_finrank_mul_minpoly_nextCoeff,hz,neg_zero,mul_zero]
    apply ht
    rw [← Algebra.trace_trace (S:=E),he,map_zero]
  have hi : IsIntegral E x := IsIntegral.of_finite E x
  exact strictMultiplicative_integral_mem δ E hc hconst x hi a hd
    (by rwa [← nextCoeff_of_natDegree_pos (minpoly.natDegree_pos hi)])

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictTrace_finite
#print axioms Conjectures.Erdos.P931.strictTracePole_descent
