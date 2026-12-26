module
public import Erdos931.Geometry.Interior.StrictInteriorGroupedRankBound
public import Erdos931.Geometry.Interior.StrictInteriorTwistedGrowth

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] {n m : ℕ}

/- The coefficient cap is a finite-dimensional space, including zero caps. -/
omit [DecidableEq K] in
theorem strictRows_cap_finite {ι : Type*} [Fintype ι] (d : ι→ℕ) :
    FiniteDimensional K (strictRows_cap (K:=K) d) := by
  let L : strictRows_cap (K:=K) d →ₗ[K] ((Σ i,Fin (d i))→K) :=
    { toFun := fun p i=>(p.val i.1).coeff i.2.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  apply FiniteDimensional.of_injective L
  intro p q h
  apply Subtype.ext
  funext i
  ext r
  by_cases hr : r<d i
  · exact congrFun h ⟨i,⟨r,hr⟩⟩
  · rw [p.property i r (by omega),q.property i r (by omega)]

theorem strictAPKernel_filtration_loss (k l : ℕ) (d : StrictShiftIndex n m→ℕ) (H : K[X])
    (hH : H≠0) :
    Module.finrank K (strictAPKernel (K:=K) k l d) ≤
      Module.finrank K (strictAPKernel (K:=K) k l (fun i=>d i-1))+
      m*Module.finrank (RatFunc (RatFunc K)) (strictTwistedSpan H (strictAPKernel k l d)) := by
  let U := strictAPKernel (K:=K) k l d
  let V := strictAPKernel (K:=K) k l (fun i=>d i-1)
  have hc : U≤strictRows_cap d := fun _ p=>p.1
  have hVU : V≤U := strictAPKernel_cap_mono k l _ _ (fun i=>Nat.sub_le _ _)
  let : FiniteDimensional K (strictRows_cap (K:=K) d) := strictRows_cap_finite d
  let : FiniteDimensional K U := FiniteDimensional.of_injective
    (Submodule.inclusion hc) (Submodule.inclusion_injective hc)
  have he : LinearMap.ker ((strictRows_top d).comp U.subtype)=V.comap U.subtype := by
    ext p
    change strictRows_top d p.val=0 ↔ p.val∈V
    rw [strictRows_cap_next d p.val p.property.1]
    exact ⟨fun h=>⟨h,p.property.2⟩,fun h=>h.1⟩
  have hd := strictRows_filtration_loss d U hc
  rw [he] at hd
  have hdim := (Submodule.comapSubtypeEquivOfLe hVU).finrank_eq
  have hr := strictRows_grouped_rank_bound H hH U
  change Module.finrank K U≤Module.finrank K V+m*Module.finrank (RatFunc (RatFunc K)) (strictTwistedSpan H U) 
  omega

/-- Three-or-more-degree shift transport respects zero caps exactly. -/
theorem strictAPKernel_shift_sub_cap (k l : ℕ) (d : StrictShiftIndex n m→ℕ)
    (j : ℕ) (h a b : K) (p : strictAPKernel (K:=K) k l (fun i=>d i-(j+n)))
    (hgrid : ∀ x∈strictAPLabels k,∀ y∈strictAPLabels l,
      strictGridValue (strictGridShift h a b p.val) x y (strictAPResidue k l x y)=0) :
    strictGridShift h a b p.val∈strictAPKernel k l (fun i=>d i-j) := by
  refine ⟨?_,hgrid⟩
  intro i r hr
  change d i-j≤r at hr
  by_cases hi : d i≤j+n
  · have hz : p.val i=0 := by
      ext t
      exact p.property.1 i t (by change d i-(j+n)≤t; omega)
    simp [strictGridShift,strictShiftLayer,hz]
  · exact strictGridShift_cap h a b _ p.val p.property.1 i r (by change d i-(j+n)+n≤r; omega)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRows_cap_finite
#print axioms Conjectures.Erdos.P931.strictAPKernel_filtration_loss
#print axioms Conjectures.Erdos.P931.strictAPKernel_shift_sub_cap
