module
public import Conjectures.Erdos.P931.LowerEndpointLabelledDiscriminant

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

/-- Specialize the same actual discriminant in a power-series ring.
Pass through the fraction field's algebraic closure and descend the
identity by injectivity; no independent discriminant is introduced. -/
theorem fibreCollisionResultant_series_of_embedding
    {E : Type*} [Field E] [Algebra K E] [IsAlgClosed E] [CharZero E]
    (i : PowerSeries K→ₐ[K] E) (hinj : Function.Injective i)
    (f g : K[X]) (y : PowerSeries K) (hg : 0<g.natDegree)
    (s : Finset K) (lift : K→PowerSeries K)
    (hp : (g.map PowerSeries.C-C y).Splits)
    (hr : (g.map PowerSeries.C-C y).roots=s.val.map lift) :
    let c := PowerSeries.C g.leadingCoeff ^ f.natDegree
    Polynomial.aeval y (fibreCollisionResultant f g) =
      (c^(g.natDegree-1)*c^s.card)*branchCollisionProduct f s lift := by
  classical
  intro c
  have hrE : (g.map (algebraMap K E)-C (i y)).roots=s.val.map (i ∘ lift) := by
    have h := hp.roots_map_of_injective (i := i.toRingHom) hinj
    rw [hr,Multiset.map_map] at h
    have hi : i.toRingHom.comp PowerSeries.C = algebraMap K E := by
      ext x
      exact i.commutes x
    rw [Polynomial.map_sub,Polynomial.map_map,Polynomial.map_C, hi] at h
    exact h
  have e := fibreCollisionResultant_labelled f g (i y) hg s (i ∘ lift) hrE
  apply hinj
  rw [← Polynomial.aeval_algHom_apply i, e]
  simp only [branchCollisionProduct, map_mul, map_pow, map_prod, map_sub,
    Function.comp_apply, Polynomial.aeval_algHom_apply, c]
  have hc : i (PowerSeries.C g.leadingCoeff) = algebraMap K E g.leadingCoeff :=
    i.commutes _
  rw [hc]
  simp only [aeval_def, eval₂_eq_eval_map, PowerSeries.algebraMap_eq]

variable [CharZero K]

theorem fibreCollisionResultant_series
    (f g : K[X]) (y : PowerSeries K) (hg : 0<g.natDegree)
    (s : Finset K) (lift : K→PowerSeries K)
    (hp : (g.map PowerSeries.C-C y).Splits)
    (hr : (g.map PowerSeries.C-C y).roots=s.val.map lift) :
    let c := PowerSeries.C g.leadingCoeff ^ f.natDegree
    Polynomial.aeval y (fibreCollisionResultant f g) =
      (c^(g.natDegree-1)*c^s.card)*branchCollisionProduct f s lift := by
  let Q := FractionRing (PowerSeries K)
  let E := AlgebraicClosure Q
  let i : PowerSeries K→ₐ[K] E := IsScalarTower.toAlgHom K (PowerSeries K) E
  have hinj : Function.Injective i := by
    change Function.Injective (algebraMap (PowerSeries K) E)
    rw [IsScalarTower.algebraMap_eq (PowerSeries K) Q E]
    exact (algebraMap Q E).injective.comp (IsFractionRing.injective (PowerSeries K) Q)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  exact fibreCollisionResultant_series_of_embedding i hinj f g y hg s lift hp hr

/-- Actual marked-fibre collision weight divides the actual global
resultant specialized at the marked value plus the formal parameter. -/
theorem simple_fibre_collision_resultant_dvd [IsAlgClosed K]
    (f g : K[X]) (y : K) (hg : 0<g.natDegree)
    (hsimple : ∀ a∈(g-C y).roots,rootMultiplicity a (g-C y)=1) :
    PowerSeries.X^(branchCollisionWeight f (g-C y).roots.toFinset) ∣
      Polynomial.aeval (PowerSeries.C y+PowerSeries.X) (fibreCollisionResultant f g) := by
  classical
  obtain ⟨lift,hc,hr,he,hsplit,hdvd⟩ := simple_fibre_actual_collision_product f g y hg hsimple
  rw [fibreCollisionResultant_series f g _ hg _ lift hsplit he]
  exact dvd_mul_of_dvd_right hdvd _

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fibreCollisionResultant_series_of_embedding
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fibreCollisionResultant_series
#print axioms Conjectures.Erdos.P931.LowerEndpoint.simple_fibre_collision_resultant_dvd
