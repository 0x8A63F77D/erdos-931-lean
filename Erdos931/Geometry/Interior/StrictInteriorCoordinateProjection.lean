module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section
noncomputable section
namespace Conjectures.Erdos.P931
open scoped BigOperators
variable {L κ : Type*} [Field L] [Fintype κ]

/-- Choose precisely dim(V) actual coordinate projections that
distinguish all vectors of V. The chosen coordinates come from the
actual columns of a basis matrix, by equality of row and column ranks. -/
theorem strictRows_selectCoordinates (V : Submodule L (κ→L)) :
    ∃ c : Fin (Module.finrank L V)→κ,∀ v∈V,(∀ i,v (c i)=0)→v=0 := by
  classical
  let d := Module.finrank L V
  let B := Module.finBasis L V
  let M : Matrix (Fin d) κ L := Matrix.of fun i j=>(B i).val j
  have hB : LinearIndependent L M.row :=
    B.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hr : M.rank=d := by
    simpa only [Fintype.card_fin] using hB.rank_matrix
  have hcol : Module.finrank L (Submodule.span L (Set.range M.col))=d :=
    M.rank_eq_finrank_span_cols.symm.trans hr
  obtain ⟨u,hu,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq L (Set.range M.col)
  let e : Fin d ≃ Fin (Module.finrank L (Submodule.span L (Set.range M.col))) :=
    finCongr hcol.symm
  have hv (i : Fin d) : ∃ j,M.col j=u (e i) := hu (e i)
  choose c hc using hv
  refine ⟨c,?_⟩
  intro v hv hzero
  let x : V := ⟨v,hv⟩
  let w := B.repr x
  let φ : (Fin d→L) →ₗ[L] L :=
    { toFun := fun y=>∑ i,w i*y i
      map_add' := by intro y z; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intro r y; simp [Finset.mul_sum,mul_left_comm] }
  have hφ (j : κ) : φ (M.col j)=v j := by
    have he := congrArg (fun z : V=>z.val j) (B.sum_repr x)
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul] at he
    exact he
  have hker : Submodule.span L (Set.range u)≤LinearMap.ker φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he := hc (e.symm i)
    rw [Equiv.apply_symm_apply] at he
    rw [← he]
    change φ (M.col (c (e.symm i)))=0
    rw [hφ,hzero]
  rw [hspan] at hker
  funext j
  have hh : M.col j∈LinearMap.ker φ := hker (Submodule.subset_span ⟨j,rfl⟩)
  rw [LinearMap.mem_ker,hφ] at hh
  exact hh

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRows_selectCoordinates
