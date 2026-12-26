module
public import Erdos931.Foundations.P931ComplexBaseChange

public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open scoped Polynomial

theorem complexRat_X : complexRat (RatFunc.X : RatFunc K) = (RatFunc.X : RatFunc ℂ) := by
  rw [complexRat_fraction]
  simp

theorem complexRat_generates (f : Fin 2 → RatFunc K)
    (hgen : IntermediateField.adjoin K (Set.range f) = ⊤) :
    IntermediateField.adjoin ℂ (Set.range (fun i => complexRat (f i))) = ⊤ := by
  let E := IntermediateField.adjoin ℂ (Set.range (fun i => complexRat (f i)))
  let D : IntermediateField K (RatFunc K) := {
    (E.toSubfield.comap complexRat).toSubring with
    algebraMap_mem' := by
      intro r
      change complexRat (RatFunc.C r) ∈ E
      rw [complexRat_C]
      exact E.algebraMap_mem (poleEmbedding r)
    inv_mem' := by
      intro x hx
      change complexRat x⁻¹ ∈ E
      rw [map_inv₀]
      exact inv_mem hx
  }
  have hD : IntermediateField.adjoin K (Set.range f) ≤ D := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change complexRat (f i) ∈ E
    exact IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
  rw [hgen] at hD
  have hx : (RatFunc.X : RatFunc K) ∈ D := hD (by trivial)
  change complexRat (RatFunc.X : RatFunc K) ∈ E at hx
  rw [complexRat_X] at hx
  apply top_unique
  rw [← RatFunc.adjoin_X]
  exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.complexRat_generates
