module
public import Conjectures.Erdos.P931.LowerEndpointSeriesDiscriminant
public import Mathlib.Algebra.Polynomial.Taylor

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial

variable {K : Type*} [Field K]

/-- Formal-series valuation at y equals the multiplicity of the
same polynomial at y. This uses Taylor translation and coefficient
comparison, not analytic complex valuation. -/
theorem rootMultiplicity_ge_of_series_dvd
    (p : K[X]) (hp : p≠0) (y : K) (n : ℕ)
    (h : PowerSeries.X^n ∣ Polynomial.aeval (PowerSeries.C y+PowerSeries.X) p) :
    n≤rootMultiplicity y p := by
  have ht : ((Polynomial.taylor y p : K[X]) : PowerSeries K) =
      Polynomial.aeval (PowerSeries.C y+PowerSeries.X) p := by
    rw [← Polynomial.eval₂_C_X_eq_coe,taylor_apply,eval₂_comp]
    simp only [eval₂_add,eval₂_X,eval₂_C,aeval_def,PowerSeries.algebraMap_eq,add_comm]
  rw [← ht,PowerSeries.X_pow_dvd_iff] at h
  have hd : X^n ∣ Polynomial.taylor y p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    simpa only [Polynomial.coeff_coe] using h j hj
  rw [le_rootMultiplicity_iff hp]
  obtain ⟨q,hq⟩ := hd
  refine ⟨Polynomial.taylor (-y) q,?_⟩
  have e := congrArg (Polynomial.taylor (-y)) hq
  rw [taylor_taylor,taylor_mul,taylor_X_pow] at e
  simpa only [neg_add_cancel,taylor_zero,map_neg,sub_eq_add_neg] using e

variable [DecidableEq K]

/-- On every simple marked late fibre, the ordered collision charge
is a lower bound on the actual root multiplicity of the nonzero
global collision polynomial. -/
theorem simple_fibre_collision_multiplicity [CharZero K] [IsAlgClosed K]
    (f g : K[X]) (y : K) (hg : 0<g.natDegree)
    (hnez : fibreCollisionResultant f g≠0)
    (hsimple : ∀ a∈(g-C y).roots,rootMultiplicity a (g-C y)=1) :
    branchCollisionWeight f (g-C y).roots.toFinset≤
      rootMultiplicity y (fibreCollisionResultant f g) :=
  rootMultiplicity_ge_of_series_dvd _ hnez y _
    (simple_fibre_collision_resultant_dvd f g y hg hsimple)

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.rootMultiplicity_ge_of_series_dvd
#print axioms Conjectures.Erdos.P931.LowerEndpoint.simple_fibre_collision_multiplicity
