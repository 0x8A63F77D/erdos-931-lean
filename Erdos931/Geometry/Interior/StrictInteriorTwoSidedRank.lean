module
public import Erdos931.Geometry.Interior.StrictInteriorAPShift
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
variable {K : Type*} [Field K]

/-- The actual X-translation extends to the rational function field
over any coefficient field, including K(Y). -/
@[expose] def strictRatShift (h : K) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.mapAlgHom (taylorAlgHom h)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (taylorEquiv h).injective)

theorem strictRatShift_poly (h : K) (p : K[X]) :
    strictRatShift h (algebraMap K[X] (RatFunc K) p)=
      algebraMap K[X] (RatFunc K) (taylor h p) := by
  have e : algebraMap K[X] (RatFunc K) p=
      algebraMap K[X] (RatFunc K) p/algebraMap K[X] (RatFunc K) 1 := by simp
  conv_lhs=> rw [e]
  unfold strictRatShift
  rw [RatFunc.coe_mapAlgHom_eq_coe_map,RatFunc.map_apply_div]
  simp

theorem strictRatShift_inverse (h : K) (f : RatFunc K) :
    strictRatShift (-h) (strictRatShift h f)=f := by
  conv_lhs=> rw [← RatFunc.num_div_denom f]
  rw [map_div₀,map_div₀,strictRatShift_poly,strictRatShift_poly,
    strictRatShift_poly,strictRatShift_poly,taylor_taylor,taylor_taylor,neg_add_cancel,
    taylor_zero,taylor_zero,RatFunc.num_div_denom]

@[expose] def strictRatShiftEquiv (h : K) : RatFunc K ≃+* RatFunc K :=
  { toFun := strictRatShift h
    invFun := strictRatShift (-h)
    left_inv := strictRatShift_inverse h
    right_inv := fun f=> by simpa only [neg_neg] using strictRatShift_inverse (-h) f
    map_mul' := fun x y => map_mul (strictRatShift h) x y
    map_add' := fun x y => map_add (strictRatShift h) x y }

variable {κ : Type*}
local instance (σ : K ≃+* K) : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩

/-- The coordinatewise action of a field automorphism is genuinely
semilinear, rather than presumed K-linear. -/
@[expose] def strictSigmaLinear (σ : K ≃+* K) : (κ→K) →ₛₗ[σ.toRingHom] (κ→K) where
  toFun x i := σ (x i)
  map_add' x y := by funext i; simp
  map_smul' r x := by funext i; simp [smul_eq_mul]

@[expose] def strictSigmaSpace (σ : K ≃+* K) (V : Submodule K (κ→K)) : Submodule K (κ→K) :=
  V.map (strictSigmaLinear σ)

theorem strictSigmaSpace_inv (σ : K ≃+* K) (V : Submodule K (κ→K)) :
    strictSigmaSpace σ.symm (strictSigmaSpace σ V)=V := by
  ext x
  unfold strictSigmaSpace
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    have he : strictSigmaLinear σ.symm (strictSigmaLinear σ z)=z := by
      funext i; exact σ.symm_apply_apply _
    rwa [he]
  · intro hx
    exact ⟨strictSigmaLinear σ x,⟨x,hx,rfl⟩,by funext i; exact σ.symm_apply_apply _⟩

theorem strictSigmaSpace_sup (σ : K ≃+* K) (U V : Submodule K (κ→K)) :
    strictSigmaSpace σ (U⊔V)=strictSigmaSpace σ U⊔strictSigmaSpace σ V :=
  Submodule.map_sup U V _

theorem strictSigmaSpace_finrank_le [Fintype κ] (σ : K ≃+* K) (V : Submodule K (κ→K)) :
    Module.finrank K V≤Module.finrank K (strictSigmaSpace σ V) := by
  classical
  let W := strictSigmaSpace σ V
  let j : V →+ W :=
    { toFun := fun x=>⟨strictSigmaLinear σ x.val,by
        change strictSigmaLinear σ x.val∈V.map (strictSigmaLinear σ)
        exact Submodule.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
      map_zero' := by
        apply Subtype.ext
        funext i
        change σ 0=0
        exact map_zero σ
      map_add' := by
        intro x y
        apply Subtype.ext
        funext i
        change σ (x.val i+y.val i)=σ (x.val i)+σ (y.val i)
        exact map_add σ _ _ }
  have hj : Function.Injective j := by
    intro x y he
    apply Subtype.ext
    funext i
    apply σ.injective
    exact congrFun (congrArg Subtype.val he) i
  let B := Module.finBasis K V
  have hB := B.linearIndependent.map_of_surjective_injectiveₛ σ j σ.surjective hj (by
    intro r x
    apply Subtype.ext
    funext i
    change σ (r*x.val i)=σ r*σ (x.val i)
    exact map_mul σ _ _)
  simpa [W] using hB.fintype_card_le_finrank

theorem strictSigmaSpace_finrank [Fintype κ] (σ : K ≃+* K) (V : Submodule K (κ→K)) :
    Module.finrank K (strictSigmaSpace σ V)=Module.finrank K V := by
  apply le_antisymm
  · have h := strictSigmaSpace_finrank_le σ.symm (strictSigmaSpace σ V)
    rwa [strictSigmaSpace_inv] at h
  · exact strictSigmaSpace_finrank_le σ V

/-- A nonstable space containing both neighboring translates of a
nonstable subspace must gain at least two rational row ranks. This is
the exact two-sided dimension step, including semilinear translation. -/
theorem strictSigmaSpace_twoSidedGrowth [Fintype κ] (σ : K ≃+* K)
    (U V : Submodule K (κ→K)) (hU : U≤V)
    (hplus : strictSigmaSpace σ U≤V) (hminus : strictSigmaSpace σ.symm U≤V)
    (hnU : strictSigmaSpace σ U≠U) (hnV : strictSigmaSpace σ V≠V) :
    Module.finrank K U+2≤Module.finrank K V := by
  let Up := strictSigmaSpace σ U
  let Um := strictSigmaSpace σ.symm U
  have hUp : Module.finrank K Up=Module.finrank K U := strictSigmaSpace_finrank σ U
  have hUm : Module.finrank K Um=Module.finrank K U := strictSigmaSpace_finrank σ.symm U
  have hnUp : ¬ Up≤U := fun he=>hnU (Submodule.eq_of_le_of_finrank_le he (le_of_eq hUp.symm))
  have hnUm : ¬ Um≤U := by
    intro h
    have he := Submodule.eq_of_le_of_finrank_le h (le_of_eq hUm.symm)
    have h' := congrArg (strictSigmaSpace σ) he
    change strictSigmaSpace σ (strictSigmaSpace σ.symm U)=strictSigmaSpace σ U at h'
    have hinv : strictSigmaSpace σ (strictSigmaSpace σ.symm U)=U := by
      simpa only [RingEquiv.symm_symm] using strictSigmaSpace_inv σ.symm U
    rw [hinv] at h' 
    exact hnU h'.symm
  have hp : U<U⊔Up := lt_of_le_of_ne le_sup_left (fun he=>hnUp (he.symm ▸ le_sup_right))
  have hm : U<Um⊔U := lt_of_le_of_ne le_sup_right (fun he=>hnUm (he.symm ▸ le_sup_left))
  have hp' := Submodule.finrank_lt_finrank_of_lt hp
  have hm' := Submodule.finrank_lt_finrank_of_lt hm
  by_contra! hsmall
  have ep : U⊔Up=V := Submodule.eq_of_le_of_finrank_le (sup_le hU hplus) (by omega)
  have em : Um⊔U=V := Submodule.eq_of_le_of_finrank_le (sup_le hminus hU) (by omega)
  apply hnV
  calc
    strictSigmaSpace σ V = strictSigmaSpace σ (Um⊔U) := congrArg _ em.symm
    _ = U⊔Up := by
      rw [strictSigmaSpace_sup]
      change strictSigmaSpace σ (strictSigmaSpace σ.symm U)⊔Up=U⊔Up
      have hinv : strictSigmaSpace σ (strictSigmaSpace σ.symm U)=U := by
        simpa only [RingEquiv.symm_symm] using strictSigmaSpace_inv σ.symm U
      rw [hinv]
    _ = V := ep

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRatShift_poly
#print axioms Conjectures.Erdos.P931.strictRatShift_inverse
#print axioms Conjectures.Erdos.P931.strictSigmaSpace_inv
#print axioms Conjectures.Erdos.P931.strictSigmaSpace_sup
#print axioms Conjectures.Erdos.P931.strictSigmaSpace_finrank_le
#print axioms Conjectures.Erdos.P931.strictSigmaSpace_finrank
#print axioms Conjectures.Erdos.P931.strictSigmaSpace_twoSidedGrowth
