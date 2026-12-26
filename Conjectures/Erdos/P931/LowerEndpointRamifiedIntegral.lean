module
public import Conjectures.Erdos.P931.LowerEndpointRamifiedProduct
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra K[X] L] [IsScalarTower K K[X] L]

/-- Every root of the generic fibre is integral over K[Y]. -/
theorem generic_fibre_root_integral (g : K[X]) (hg : 0<g.natDegree) (a : L)
    (ha : aeval a g=algebraMap K[X] L X) :
    IsIntegral K[X] a := by
  let q : K[X][X] := g.map Polynomial.C-C X
  have hqc : q.leadingCoeff=C g.leadingCoeff := by
    dsimp only [q]
    rw [leadingCoeff_sub_of_degree_lt]
    · exact leadingCoeff_map_of_injective C_injective _
    · apply lt_of_le_of_lt degree_C_le
      exact natDegree_pos_iff_degree_pos.mp (by rwa [natDegree_map_eq_of_injective C_injective])
  have hgc : g.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (by
    intro h
    rw [h,natDegree_zero] at hg
    omega)
  refine ⟨C (C g.leadingCoeff⁻¹)*q, ?_, ?_⟩
  · rw [Monic,leadingCoeff_mul,leadingCoeff_C,hqc,← map_mul,inv_mul_cancel₀ hgc,map_one]
  · change aeval a (C (C g.leadingCoeff⁻¹)*q)=0
    rw [map_mul]
    have hz : aeval a q=0 := by
      dsimp only [q]
      rw [map_sub,aeval_C,sub_eq_zero]
      rw [← ha,aeval_def,aeval_def,eval₂_map]
      congr 1
      ext x
      exact (IsScalarTower.algebraMap_apply K K[X] L x).symm
    rw [hz,mul_zero]

/-- Polynomial divided differences at integral arguments have an
integral quotient, without requiring distinct arguments. -/
theorem integral_divided_difference (f : K[X]) (a b : L)
    (ha : IsIntegral K[X] a) (hb : IsIntegral K[X] b) :
    ∃ q : L, IsIntegral K[X] q ∧
      aeval a f-aeval b f=(a-b)*q := by
  let I := integralClosure K[X] L
  let aI : I := ⟨a,ha⟩
  let bI : I := ⟨b,hb⟩
  let t : K→+*I := (algebraMap K[X] I).comp Polynomial.C
  have hcomp : I.val.toRingHom.comp t=algebraMap K L := by
    ext x
    exact (IsScalarTower.algebraMap_apply K K[X] L x).symm
  obtain ⟨q,hq⟩ := sub_dvd_eval_sub aI bI (f.map t)
  refine ⟨q.val,q.property,?_⟩
  have h := congrArg I.val hq
  simp only [map_sub,map_mul] at h
  change I.val ((f.map t).eval aI)-I.val ((f.map t).eval bI)=(a-b)*q.val at h
  change I.val.toRingHom ((f.map t).eval aI)-I.val.toRingHom ((f.map t).eval bI)=(a-b)*q.val at h
  rw [← eval_map_apply,← eval_map_apply,map_map,hcomp] at h
  simpa [aI,bI] using h

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.generic_fibre_root_integral
#print axioms Conjectures.Erdos.P931.LowerEndpoint.integral_divided_difference
