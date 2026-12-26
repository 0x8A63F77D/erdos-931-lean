module
public import Conjectures.Erdos.P931.LowerEndpointRamifiedDivisibility

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- The critical-value polynomial divides the genuine collision
resultant. The generic integral factor descends to the parameter
ring by integral closedness of the polynomial ring over the field. -/
theorem ramificationValuePolynomial_dvd (f g : K[X]) (hg : 0<g.natDegree) :
    ramificationValuePolynomial g ∣ fibreCollisionResultant f g := by
  classical
  let R := K[X]
  let Q := FractionRing R
  let L := AlgebraicClosure Q
  let i : R→ₐ[K] L := IsScalarTower.toAlgHom K R L
  have hI : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R Q L]
    exact (algebraMap Q L).injective.comp (IsFractionRing.injective R Q)
  have hchar : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let y : L := algebraMap R L X
  have hy : ∀ p : R, aeval y p=algebraMap R L p := by
    intro p
    change aeval (i (X:K[X])) p=i p
    rw [aeval_algHom_apply,aeval_X_left_apply]
  have hyi : Function.Injective (aeval y : K[X]→ₐ[K] L) := by
    intro a b hab
    apply hI
    rwa [← hy,← hy]
  obtain ⟨z,hz,h⟩ := generic_collision_integral_factor f g hg y rfl hyi
  rw [hy,hy] at h
  let r := ramificationValuePolynomial g
  let d := fibreCollisionResultant f g
  have hr : r≠0 := (ramificationValuePolynomial_monic g).ne_zero
  have hrQ : algebraMap R Q r≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective R Q).ne hr
  have hrL : algebraMap R L r≠0 := by
    simpa only [map_zero] using hI.ne hr
  let q := algebraMap R Q d / algebraMap R Q r
  have hq : algebraMap Q L q=z := by
    dsimp only [q]
    rw [map_div₀,← IsScalarTower.algebraMap_apply R Q L,← IsScalarTower.algebraMap_apply R Q L,
      div_eq_iff hrL,mul_comm]
    exact h
  have hiq : IsIntegral R q :=
    (isIntegral_algebraMap_iff (R:=R) (A:=Q) (B:=L)).mp (hq.symm ▸ hz)
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hiq
  refine ⟨w,IsFractionRing.injective R Q ?_⟩
  rw [map_mul,hw]
  dsimp only [q]
  rw [mul_div_cancel₀ _ hrQ]

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.ramificationValuePolynomial_dvd
