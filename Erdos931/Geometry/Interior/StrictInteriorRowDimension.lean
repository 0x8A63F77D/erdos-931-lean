module
public import Erdos931.Geometry.Interior.StrictInteriorRankFiltration
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] {κ : Type*}

/-- Coordinatewise exclusive polynomial degree caps, including exactly
the zero polynomial when a cap is zero. -/
@[expose] def strictRows_cap (d : κ → ℕ) : Submodule K (κ → K[X]) where
  carrier := {p | ∀ j r,d j≤r→(p j).coeff r=0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb j r hr; simp [ha j r hr,hb j r hr]
  smul_mem' := by intro x a ha j r hr; simp [ha j r hr]

/-- The leading-row map takes exactly the currently highest allowed
coefficient in each column. A zero cap is already a zero column. -/
@[expose] def strictRows_top (d : κ → ℕ) : (κ → K[X]) →ₗ[K] (κ → K) where
  toFun p j := (p j).coeff (d j-1)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem strictRows_cap_next (d : κ → ℕ) (p : κ → K[X])
    (hp : p∈strictRows_cap (K:=K) d) :
    strictRows_top d p=0 ↔ p∈strictRows_cap (fun j=>d j-1) := by
  constructor
  · intro h j r hr
    change d j-1≤r at hr
    by_cases he : d j≤r
    · exact hp j r he
    · have er : r=d j-1 := by omega
      rw [er]
      exact congrFun h j
  · intro h
    funext j
    exact h j _ le_rfl

theorem strictRows_cap_natDegree (d : κ → ℕ) (p : κ → K[X])
    (hp : p∈strictRows_cap (K:=K) d) (j : κ) :
    (p j).natDegree≤d j-1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro r hr
  exact hp j r (by omega)

/-- The rational row space of an actual polynomial subspace. -/
@[expose] def strictRows_ratSpan (N : Submodule K (κ → K[X])) :
    Submodule (RatFunc K) (κ → RatFunc K) :=
  Submodule.span _ (Set.range fun p : N => fun j=>algebraMap K[X] (RatFunc K) (p.val j))

/-- For every coordinatewise degree-filtered polynomial row space,
the loss on taking the leading coefficient is bounded by its
dimension over the rational function field. -/
theorem strictRows_top_rank_le [Fintype κ] (d : κ → ℕ)
    (N : Submodule K (κ → K[X])) (hN : N≤strictRows_cap d) :
    Module.finrank K (LinearMap.range ((strictRows_top d).comp N.subtype)) ≤
      Module.finrank (RatFunc K) (strictRows_ratSpan N) := by
  classical
  let L := (strictRows_top d).comp N.subtype
  let R := LinearMap.range L
  let B := Module.finBasis K R
  have hv : ∀ i,∃ p : N,L p=(B i).val := fun i=>(B i).property
  choose p hp using hv
  have hliB : LinearIndependent K (fun i => (B i).val) :=
    B.linearIndependent.map' R.subtype (Submodule.ker_subtype R)
  have he (i : Fin (Module.finrank K R)) :
      (fun j=>((p i).val j).coeff (d j-1))=(B i).val := hp i
  have hli : LinearIndependent K (fun i j=>((p i).val j).coeff (d j-1)) := by
    rw [show (fun i j=>((p i).val j).coeff (d j-1))=(fun i=>(B i).val) from funext he]
    exact hliB
  have hq := strictRows_leading_independent
    (fun i j => (p i).val j) (fun j=>d j-1)
    (fun i j => strictRows_cap_natDegree d _ (hN (p i).property) j) hli
  let q (i : Fin (Module.finrank K R)) : strictRows_ratSpan N :=
    ⟨fun j=>algebraMap K[X] (RatFunc K) ((p i).val j),
      Submodule.subset_span ⟨p i,rfl⟩⟩
  have hq' : LinearIndependent (RatFunc K) q :=
    LinearIndependent.of_comp (strictRows_ratSpan N).subtype hq
  simpa [R,L] using hq'.fintype_card_le_finrank

/-- Exact filtration loss bound; the kernel is precisely the next
coordinatewise degree-cap space, by strictRows_cap_next. -/
theorem strictRows_filtration_loss [Fintype κ] (d : κ→ℕ)
    (N : Submodule K (κ → K[X])) [FiniteDimensional K N] (hN : N≤strictRows_cap d) :
    Module.finrank K N ≤
      Module.finrank K (LinearMap.ker ((strictRows_top d).comp N.subtype))+
      Module.finrank (RatFunc K) (strictRows_ratSpan N) := by
  have h := LinearMap.finrank_range_add_finrank_ker ((strictRows_top d).comp N.subtype)
  have hr := strictRows_top_rank_le d N hN
  omega

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRows_cap_next
#print axioms Conjectures.Erdos.P931.strictRows_cap_natDegree
#print axioms Conjectures.Erdos.P931.strictRows_top_rank_le
#print axioms Conjectures.Erdos.P931.strictRows_filtration_loss
