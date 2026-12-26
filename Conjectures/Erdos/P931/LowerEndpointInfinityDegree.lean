module
public import Conjectures.Erdos.P931.LowerEndpointInfinityCollisionRelation

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

/-- The leading coefficient of the cleared polynomial witnesses that
no power higher than u^A can divide u^A times that polynomial. -/
theorem infinity_cleared_dvd_bound (p : ℂ[X]) (hp : p≠0) (D : ℕ) (hD : 0<D)
    (A B : ℕ) (h : (PowerSeries.X : PowerSeries ℂ)^B ∣
      (PowerSeries.X : PowerSeries ℂ)^A * infinityCleared p D) : B≤A := by
  by_contra hn
  have hb : A<B := by omega
  have hz := (PowerSeries.X_pow_dvd_iff.mp h) A hb
  have hc : PowerSeries.coeff A ((PowerSeries.X : PowerSeries ℂ)^A * infinityCleared p D)=
      PowerSeries.constantCoeff (infinityCleared p D) := by
    simpa only [zero_add,PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      PowerSeries.coeff_X_pow_mul (infinityCleared p D) A 0
  rw [hc,infinityCleared,infinity_cleared_polynomial_constant p hp hD] at hz
  exact (leadingCoeff_ne_zero.mpr hp) hz

/-- Actual infinity degree loss in the five-versus-three lower-endpoint
discriminant. All roots and cancellations are constructed in formal
series. The result is the bound in L4, with no unproved degree input. -/
theorem five_infinity_discriminant_degree (r : ℕ) (hr : 0<r)
    (f g : ℂ[X]) (hf : f.natDegree=3*r) (hg : g.natDegree=4*r)
    (hne : fibreCollisionResultant f g≠0) :
    (fibreCollisionResultant f g).natDegree ≤
      f.natDegree*(g.natDegree-1)-(r-1) := by
  classical
  let D := 4*r
  have hD : 0<D := by dsimp only [D]; omega
  let : NeZero D := ⟨Nat.ne_of_gt hD⟩
  let : Fintype (rootsOfUnity D ℂ) := Fintype.ofFinite _
  obtain ⟨lam,hlam,lift,hlc,hlr,_,_⟩ := infinity_complete_branches g (show g.natDegree=D from hg)
  let δ := fibreCollisionResultant f g
  let c := PowerSeries.C g.leadingCoeff ^ f.natDegree
  let A := f.natDegree*(D*(D-1))
  let B := D*δ.natDegree
  let Cn := D*(r-1)
  have he : (PowerSeries.X : PowerSeries ℂ)^A*infinityCleared δ D =
      PowerSeries.X^B*((c^(D-1)*c^D)*infinityValueProduct f lift) :=
    infinity_collision_cleared_eq f g hg lam hlam lift hlc hlr
  have hprod : PowerSeries.X^Cn ∣ infinityValueProduct f lift :=
    infinity_phase_product_dvd hr f hf lam lift hlc
  obtain ⟨q,hq⟩ := hprod
  have hh : PowerSeries.X^(B+Cn) ∣ PowerSeries.X^A*infinityCleared δ D := by
    rw [he,hq,pow_add]
    refine ⟨(c^(D-1)*c^D)*q,?_⟩
    ring
  have hAB := infinity_cleared_dvd_bound δ hne D hD A (B+Cn) hh
  have e : D*(δ.natDegree+(r-1))≤ D*(f.natDegree*(D-1)) := by
    calc
      _=B+Cn := by dsimp only [B,Cn]; ring
      _≤A := hAB
      _=_ := by dsimp only [A]; ring
  have e' := Nat.le_of_mul_le_mul_left e hD
  change δ.natDegree ≤ f.natDegree*(g.natDegree-1)-(r-1)
  rw [show g.natDegree=D from hg]
  omega

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.infinity_cleared_dvd_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.five_infinity_discriminant_degree
