module
public import Conjectures.Erdos.P931.LowerEndpointFormalBranches

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- Scale coordinates t by the infinity parameter X. Unlike a formal
Laurent expression this is a polynomial over the power-series ring. -/
@[expose] def infinityScaled (f : K[X]) : (PowerSeries K)[X] :=
  (f.map PowerSeries.C).scaleRoots PowerSeries.X

theorem infinityScaled_degree (f : K[X]) :
    (infinityScaled f).natDegree=f.natDegree := by
  rw [infinityScaled,natDegree_scaleRoots,natDegree_map_eq_of_injective PowerSeries.C_injective]

theorem infinityScaled_lc (f : K[X]) :
    (infinityScaled f).leadingCoeff=PowerSeries.C f.leadingCoeff := by
  rw [infinityScaled,leadingCoeff_scaleRoots,leadingCoeff_map_of_injective PowerSeries.C_injective]

theorem infinityScaled_reduction (f : K[X]) (hf : f ≠ 0) :
    (infinityScaled f).map PowerSeries.constantCoeff=
      C f.leadingCoeff * X^f.natDegree := by
  rw [infinityScaled,map_scaleRoots]
  · simp [map_map,show (PowerSeries.constantCoeff (R:=K)).comp PowerSeries.C=RingHom.id K by ext; simp,
      scaleRoots_zero,Algebra.smul_def]
  · rw [leadingCoeff_map_of_injective PowerSeries.C_injective,PowerSeries.constantCoeff_C]
    exact leadingCoeff_ne_zero.mpr hf

@[expose] def infinityEquation (g : K[X]) : (PowerSeries K)[X] :=
  infinityScaled g - C 1

theorem infinityEquation_degree (g : K[X]) :
    (infinityEquation g).natDegree=g.natDegree := by
  rw [infinityEquation,natDegree_sub_C,infinityScaled_degree]

theorem infinityEquation_lc (g : K[X]) (hg : 0<g.natDegree) :
    (infinityEquation g).leadingCoeff=PowerSeries.C g.leadingCoeff := by
  rw [infinityEquation,leadingCoeff_sub_of_degree_lt]
  · exact infinityScaled_lc _
  · apply lt_of_le_of_lt degree_C_le
    exact natDegree_pos_iff_degree_pos.mp (by rwa [infinityScaled_degree])

variable [CharZero K]
/-- The simple roots of the leading homogeneous equation lift to
actual formal branches at infinity. -/
theorem infinity_branch_lifts
    (g : K[X]) (hg : 0<g.natDegree) (a : K)
    (ha : g.leadingCoeff * a^g.natDegree=1) :
    ∃ α : PowerSeries K,PowerSeries.constantCoeff α=a ∧
      (infinityEquation g).IsRoot α := by
  let c := g.leadingCoeff
  have hc : c≠0 := leadingCoeff_ne_zero.mpr (by intro h; rw [h,natDegree_zero] at hg; omega)
  let q := infinityEquation g
  let p := C (PowerSeries.C c⁻¹)*q
  have hp : p.Monic := by
    change (C (PowerSeries.C c⁻¹)*q).leadingCoeff=1
    rw [leadingCoeff_mul,leadingCoeff_C,infinityEquation_lc _ hg,← map_mul,inv_mul_cancel₀ hc,map_one]
  have hmap : p.map (PowerSeries.constantCoeff (R:=K))= C c⁻¹*(C c*X^g.natDegree-1) := by
    simp only [p,q,infinityEquation,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,PowerSeries.constantCoeff_C,map_one]
    rw [infinityScaled_reduction _ (leadingCoeff_ne_zero.mp hc)]
    simp [c]
  have hroot : (p.map PowerSeries.constantCoeff).IsRoot a := by
    rw [hmap]
    simp [IsRoot,c,ha]
  have hane : a≠0 := by intro h; rw [h,zero_pow (Nat.ne_of_gt hg),mul_zero] at ha; exact zero_ne_one ha
  have hder : (p.map PowerSeries.constantCoeff).derivative.eval a≠0 := by
    rw [hmap,derivative_C_mul,derivative_sub,derivative_one,sub_zero,
      derivative_C_mul,derivative_X_pow]
    simp only [eval_mul,eval_C,eval_pow,eval_X]
    exact mul_ne_zero (inv_ne_zero hc) (mul_ne_zero hc
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)) (pow_ne_zero _ hane)))
  obtain ⟨α,hα,haα⟩ := simple_powerSeries_root_lifts p hp a hroot hder
  refine ⟨α,haα,?_⟩
  change (C (PowerSeries.C c⁻¹)*q).eval α=0 at hα
  rw [eval_mul,eval_C] at hα
  exact (mul_eq_zero.mp hα).resolve_left (by simpa using PowerSeries.C_injective.ne (inv_ne_zero hc))

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.infinityScaled_reduction
#print axioms Conjectures.Erdos.P931.LowerEndpoint.infinity_branch_lifts
