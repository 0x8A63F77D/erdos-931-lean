module
public import Erdos931.Geometry.Interior.StrictInteriorCubicUpper

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] {n m : ℕ}

omit [DecidableEq K] in
theorem strictRows_cap_dim_ge {ι : Type*} [Fintype ι] (d : ι→ℕ) :
    (∑ i,d i)≤Module.finrank K (strictRows_cap (K:=K) d) := by
  classical
  let : FiniteDimensional K (strictRows_cap (K:=K) d) := strictRows_cap_finite d
  let L : ((Σ i,Fin (d i))→K) →ₗ[K] strictRows_cap (K:=K) d :=
    { toFun := fun x=>⟨fun i=>∑ r : Fin (d i),monomial r.val (x ⟨i,r⟩),by
        intro i r hr
        rw [finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro a _
        rw [coeff_monomial_apply]
        split
        · omega
        · rfl⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext i
        simp [map_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext i
        simp [Finset.smul_sum,smul_monomial] }
  have hi : Function.Injective L := by
    intro x y h
    funext a
    obtain ⟨i,r⟩ := a
    have he := congrArg (fun p : strictRows_cap (K:=K) d=>(p.val i).coeff r.val) h
    change (∑ a : Fin (d i),monomial a.val (x ⟨i,a⟩)).coeff r.val=
      (∑ a : Fin (d i),monomial a.val (y ⟨i,a⟩)).coeff r.val at he
    have hc (z : (Σ i,Fin (d i))→K) :
        (∑ a : Fin (d i),monomial a.val (z ⟨i,a⟩)).coeff r.val=z ⟨i,r⟩ := by
      rw [finsetSum_coeff,Finset.sum_eq_single r]
      · simp
      · intro a _ ha
        rw [coeff_monomial_apply]
        split
        · exfalso
          exact ha (Fin.ext (by omega))
        · rfl
      · simp
    rwa [hc x,hc y] at he
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Module.finrank_fintype_fun_eq_card,Fintype.card_sigma] using hh

variable [CharZero K]

theorem strictAPKernel_dimension_lower (k l : ℕ) (d : StrictShiftIndex n m→ℕ) :
    (∑ i,d i)≤Module.finrank K (strictAPKernel (K:=K) k l d)+k*l := by
  classical
  let U := strictRows_cap (K:=K) d
  let N := strictAPKernel (K:=K) k l d
  have hnU : N≤U := fun _ hp=>hp.1
  let T := ((strictAPLabels (K:=K) k) × (strictAPLabels (K:=K) l))→K
  let L : U→ₗ[K] T :=
    { toFun := fun p a=>strictGridValue p.val a.1.val a.2.val
        (strictAPResidue k l a.1.val a.2.val)
      map_add' := by
        intros; funext a
        simp [strictGridValue,add_mul,Finset.sum_add_distrib,Pi.add_apply]
        rfl
      map_smul' := by
        intro c p
        funext a
        unfold strictGridValue
        change ∑ i,((c•p.val) i).eval a.1.val*a.2.val^i.2.val*
          strictAPResidue k l a.1.val a.2.val^i.1.val =
          c*(∑ i,(p.val i).eval a.1.val*a.2.val^i.2.val*
            strictAPResidue k l a.1.val a.2.val^i.1.val)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.smul_apply,eval_smul,smul_eq_mul]
        ring }
  have he : LinearMap.ker L=N.comap U.subtype := by
    ext p
    change L p=0 ↔ p.val∈N
    constructor
    · intro h
      exact ⟨p.property,fun x hx y hy=>congrFun h (⟨x,hx⟩,⟨y,hy⟩)⟩
    · intro h
      funext a
      exact h.2 a.1.val a.1.property a.2.val a.2.property
  let : FiniteDimensional K U := strictRows_cap_finite d
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  rw [he] at hdim
  have hk := (Submodule.comapSubtypeEquivOfLe hnU).finrank_eq
  have hr := Submodule.finrank_le (LinearMap.range L)
  have hT : Module.finrank K T=k*l := by
    simp [T,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,strictAPLabels_card]
  rw [hT] at hr
  have hu := strictRows_cap_dim_ge (K:=K) d
  change (∑ i,d i)≤Module.finrank K N+k*l
  change (∑ i,d i)≤Module.finrank K U at hu
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRows_cap_dim_ge
#print axioms Conjectures.Erdos.P931.strictAPKernel_dimension_lower
