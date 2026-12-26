module
public import Erdos931.Geometry.Strict.StrictReflectedFactorParity

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Exact leading-coefficient filtration after intersecting any fixed
linear constraint space, such as the full double-grid and endpoint
constraints. -/
theorem strictRows_intersection_loss {ι : Type*} [Fintype ι]
    (V : Submodule K (ι→K[X])) (d : ι→ℕ) :
    Module.finrank K ↥(strictRows_cap d ⊓ V)≤
      Module.finrank K ↥(strictRows_cap (fun i=>d i-1) ⊓ V)+
      Module.finrank (RatFunc K) (strictRows_ratSpan (strictRows_cap d ⊓ V)) := by
  let U := strictRows_cap d ⊓ V
  let W := strictRows_cap (fun i=>d i-1) ⊓ V
  have hc : U≤strictRows_cap d := inf_le_left
  have hWU : W≤U := fun p hp=>⟨fun i r hr=>hp.1 i r (by change d i-1≤r; omega),hp.2⟩
  let : FiniteDimensional K (strictRows_cap (K:=K) d) := strictRows_cap_finite d
  let : FiniteDimensional K U := FiniteDimensional.of_injective
    (Submodule.inclusion hc) (Submodule.inclusion_injective hc)
  have he : LinearMap.ker ((strictRows_top d).comp U.subtype)=W.comap U.subtype := by
    ext p
    change strictRows_top d p.val=0 ↔ p.val∈W
    rw [strictRows_cap_next d p.val p.property.1]
    exact ⟨fun h=>⟨h,p.property.2⟩,fun h=>h.1⟩
  have hd := strictRows_filtration_loss d U hc
  rw [he] at hd
  have hdim := (Submodule.comapSubtypeEquivOfLe hWU).finrank_eq
  change Module.finrank K U≤Module.finrank K W+Module.finrank (RatFunc K) (strictRows_ratSpan U)
  omega

theorem strictRows_ratSpan_mono {ι : Type*} (U V : Submodule K (ι→K[X])) (h : U≤V) :
    strictRows_ratSpan U≤strictRows_ratSpan V := by
  unfold strictRows_ratSpan
  apply Submodule.span_mono
  rintro _ ⟨p,rfl⟩
  exact ⟨⟨p.val,h p.property⟩,rfl⟩

variable [DecidableEq K]

abbrev strictLateFourN (k M D j : ℕ) : Submodule K (Fin 14→K[X]) :=
  strictLateFourDoubleSpace k (fun i=>strictLateFourCap k M D i-j)

/-- The four extra endpoint conditions in the exact filling case:
two top-layer (s=6) columns, each at the two shifted endpoints. -/
def strictLateFourEndpointMap (k : ℕ) : (Fin 14→K[X])→ₗ[K] (Fin 2×Fin 2→K) :=
  LinearMap.pi fun i=>
    { toFun := fun p=>(p ⟨12+i.1.val,by have := i.1.isLt; omega⟩).eval
        (if i.2=0 then (k:K)+1 else -((k:K)+1))
      map_add' := by intros; simp
      map_smul' := by intros; simp [eval_smul] }

abbrev strictLateFourU (k M D j : ℕ) : Submodule K (Fin 14→K[X]) :=
  strictRows_cap (fun i=>strictLateFourCap k M D i-j) ⊓
    (LinearMap.ker (strictLateFourGridMap k) ⊓ LinearMap.ker (strictLateFourEndpointMap k))

theorem strictLateFourN_loss (k M D j : ℕ) :
    Module.finrank K (strictLateFourN (K:=K) k M D j)≤
      Module.finrank K (strictLateFourN (K:=K) k M D (j+1))+
      Module.finrank (RatFunc K) (strictRows_ratSpan (strictLateFourN (K:=K) k M D j)) := by
  have hh := strictRows_intersection_loss (LinearMap.ker (strictLateFourGridMap (K:=K) k))
    (fun i=>strictLateFourCap k M D i-j)
  have he : (fun i : Fin 14=>strictLateFourCap k M D i-j-1)=
      (fun i=>strictLateFourCap k M D i-(j+1)) := by funext i; omega
  rw [he] at hh
  exact hh

theorem strictLateFourU_loss (k M D j : ℕ) :
    Module.finrank K (strictLateFourU (K:=K) k M D j)≤
      Module.finrank K (strictLateFourU (K:=K) k M D (j+1))+
      Module.finrank (RatFunc K) (strictRows_ratSpan (strictLateFourU (K:=K) k M D j)) := by
  have hh := strictRows_intersection_loss
    (LinearMap.ker (strictLateFourGridMap (K:=K) k) ⊓ LinearMap.ker (strictLateFourEndpointMap k))
    (fun i=>strictLateFourCap k M D i-j)
  have he : (fun i : Fin 14=>strictLateFourCap k M D i-j-1)=
      (fun i=>strictLateFourCap k M D i-(j+1)) := by funext i; omega
  rw [he] at hh
  exact hh

theorem strictLateFourN_mono (k M D j t : ℕ) (h : j≤t) :
    strictLateFourN (K:=K) k M D t≤strictLateFourN (K:=K) k M D j := by
  intro p hp
  exact ⟨fun i r hr=>hp.1 i r ((Nat.sub_le_sub_left h _).trans hr),hp.2⟩

theorem strictLateFourU_mono (k M D j t : ℕ) (h : j≤t) :
    strictLateFourU (K:=K) k M D t≤strictLateFourU (K:=K) k M D j := by
  intro p hp
  exact ⟨fun i r hr=>hp.1 i r ((Nat.sub_le_sub_left h _).trans hr),hp.2⟩

/-- The four genuine endpoint equations cost at most four dimensions. -/
theorem strictLateFourU_codim (k M D j : ℕ) :
    Module.finrank K (strictLateFourN (K:=K) k M D j)≤
      Module.finrank K (strictLateFourU (K:=K) k M D j)+4 := by
  let N := strictLateFourN (K:=K) k M D j
  let U := strictLateFourU (K:=K) k M D j
  have hUN : U≤N := fun _ hp=>⟨hp.1,hp.2.1⟩
  let T := strictRows_cap (K:=K) (fun i=>strictLateFourCap k M D i-j)
  have hNT : N≤T := inf_le_left
  let : FiniteDimensional K T := strictRows_cap_finite _
  let : FiniteDimensional K N := FiniteDimensional.of_injective
    (Submodule.inclusion hNT) (Submodule.inclusion_injective hNT)
  let L := (strictLateFourEndpointMap (K:=K) k).comp N.subtype
  have he : LinearMap.ker L=U.comap N.subtype := by
    ext p
    change strictLateFourEndpointMap k p.val=0 ↔ p.val∈U
    exact ⟨fun h=>⟨p.property.1,p.property.2,h⟩,fun h=>h.2.2⟩
  have hl := LinearMap.finrank_range_add_finrank_ker L
  rw [he] at hl
  have hk := (Submodule.comapSubtypeEquivOfLe hUN).finrank_eq
  have hr := Submodule.finrank_le (LinearMap.range L)
  have hT : Module.finrank K (Fin 2×Fin 2→K)=4 := by simp
  rw [hT] at hr
  change Module.finrank K N≤Module.finrank K U+4
  omega

/-- Actual scalar filtration conclusion for the nonfilling factor case.
The two hypotheses are precisely the rational rank cap and vanishing
of the seven-level actual grid-kernel space. -/
theorem strictLateFour_upper_nonfilling (k M D : ℕ)
    (hrank : Module.finrank (RatFunc K) (strictRows_ratSpan (strictLateFourN (K:=K) k M D 0))≤6)
    (hz : strictLateFourN (K:=K) k M D 7=⊥) :
    Module.finrank K (strictLateFourN (K:=K) k M D 0)≤42 := by
  let d := fun j=>Module.finrank K (strictLateFourN (K:=K) k M D j)
  have hl (j : ℕ) : d j≤d (j+1)+6 := by
    have hr := (Submodule.finrank_mono (strictRows_ratSpan_mono _ _
      (strictLateFourN_mono (K:=K) k M D 0 j (Nat.zero_le _)))).trans hrank
    exact (strictLateFourN_loss (K:=K) k M D j).trans (Nat.add_le_add_left hr _)
  have h7 : d 7=0 := by dsimp [d]; rw [hz,finrank_bot]
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl 2
  have h3 := hl 3
  have h4 := hl 4
  have h5 := hl 5
  have h6 := hl 6
  norm_num only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  change d 0≤42
  omega

/-- Actual scalar filtration conclusion in the exact (1,2) filling
case, including the four endpoint equations and the seven remaining
rank-one steps. -/
theorem strictLateFour_upper_filling (k M D : ℕ)
    (hrank : Module.finrank (RatFunc K) (strictRows_ratSpan (strictLateFourN (K:=K) k M D 0))≤8)
    (hrankU : Module.finrank (RatFunc K) (strictRows_ratSpan (strictLateFourU (K:=K) k M D 6))≤1)
    (hz : strictLateFourU (K:=K) k M D 13=⊥) :
    Module.finrank K (strictLateFourN (K:=K) k M D 0)≤59 := by
  let d := fun j=>Module.finrank K (strictLateFourN (K:=K) k M D j)
  let u := fun j=>Module.finrank K (strictLateFourU (K:=K) k M D j)
  have hl (j : ℕ) : d j≤d (j+1)+8 := by
    have hr := (Submodule.finrank_mono (strictRows_ratSpan_mono _ _
      (strictLateFourN_mono (K:=K) k M D 0 j (Nat.zero_le _)))).trans hrank
    exact (strictLateFourN_loss (K:=K) k M D j).trans (Nat.add_le_add_left hr _)
  have hu (j : ℕ) (hj : 6≤j) : u j≤u (j+1)+1 := by
    have hr := (Submodule.finrank_mono (strictRows_ratSpan_mono _ _
      (strictLateFourU_mono (K:=K) k M D 6 j hj))).trans hrankU
    exact (strictLateFourU_loss (K:=K) k M D j).trans (Nat.add_le_add_left hr _)
  have h13 : u 13=0 := by dsimp [u]; rw [hz,finrank_bot]
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl 2
  have h3 := hl 3
  have h4 := hl 4
  have h5 := hl 5
  have hc : d 6≤u 6+4 := strictLateFourU_codim (K:=K) k M D 6
  have hu6 := hu 6 (by decide)
  have hu7 := hu 7 (by decide)
  have hu8 := hu 8 (by decide)
  have hu9 := hu 9 (by decide)
  have hu10 := hu 10 (by decide)
  have hu11 := hu 11 (by decide)
  have hu12 := hu 12 (by decide)
  norm_num only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 hu6 hu7 hu8 hu9 hu10 hu11 hu12
  change d 0≤59
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRows_intersection_loss
#print axioms Conjectures.Erdos.P931.strictRows_ratSpan_mono
#print axioms Conjectures.Erdos.P931.strictLateFourN_loss
#print axioms Conjectures.Erdos.P931.strictLateFourU_loss
#print axioms Conjectures.Erdos.P931.strictLateFourN_mono
#print axioms Conjectures.Erdos.P931.strictLateFourU_mono
#print axioms Conjectures.Erdos.P931.strictLateFourU_codim
#print axioms Conjectures.Erdos.P931.strictLateFour_upper_nonfilling
#print axioms Conjectures.Erdos.P931.strictLateFour_upper_filling
