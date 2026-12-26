module
public import Erdos931.Assembly.P931DownstreamInterface
public import Erdos931.Geometry.Projective.ProjectiveInfinityMap

public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open Conjectures.Erdos.P931.ProjectiveTransport
open scoped Polynomial

theorem parameterChange_surjective (base : Option K) :
    Function.Surjective (parameterChange base) := by
  have hx : (RatFunc.X : RatFunc K) ∈ (parameterChange base).fieldRange := by
    cases base with
    | none => exact ⟨RatFunc.X,rfl⟩
    | some a =>
      refine ⟨(RatFunc.X - RatFunc.C a)⁻¹,?_⟩
      have hX : chartMap a (RatFunc.X : RatFunc K) = chartParameter a := by
        rw [chartMap_apply]
        simp [chartPoly]
      change chartMap a (RatFunc.X - RatFunc.C a)⁻¹ = RatFunc.X
      rw [map_inv₀,map_sub,hX,show chartMap a (RatFunc.C a) = RatFunc.C a from (chartMap a).commutes a,
        chartLinear_same,one_div,inv_inv]
  have htop : (parameterChange base).fieldRange = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X]
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  intro y
  apply (AlgHom.mem_fieldRange).mp
  rw [htop]
  trivial

theorem parameterChange_generates (base : Option K) (f : Fin 2 → RatFunc K)
    (hf : IntermediateField.adjoin K (Set.range f) = ⊤) :
    IntermediateField.adjoin K (Set.range (fun i => parameterChange base (f i))) = ⊤ := by
  have h : Set.range (fun i => parameterChange base (f i)) =
      parameterChange base '' Set.range f := by
    rw [← Set.range_comp]
    rfl
  rw [h,← IntermediateField.adjoin_map,hf]
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := parameterChange_surjective base y
  exact ⟨x,by trivial,rfl⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.parameterChange_surjective
#print axioms P931.UpstreamCurve.parameterChange_generates
