module
public import Erdos931.Geometry.Interior.StrictInteriorDistinctShiftRank

/-! Restrict the Vandermonde argument to the nonzero coordinates of
an actual polynomial row; no artificial nonzero columns are added. -/
public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
variable {K : Type*} [Field K] [CharZero K] {κ : Type*} [Fintype κ]

/-- On a chosen finite support, distinct degrees of its nonzero
coordinates imply the same number of independent rows in any stable
space containing the actual polynomial row. -/
theorem strictStableRows_support_rank (h : K) (hh : h≠0)
    (V : Submodule (RatFunc K) (κ→RatFunc K))
    (hstab : strictSigmaSpace (strictRatShiftEquiv h) V=V)
    (p : κ→K[X]) (S : Finset κ) (hp : ∀ i∈S,p i≠0)
    (hd : ∀ i∈S,∀ j∈S,(p i).natDegree=(p j).natDegree→i=j)
    (hm : (fun i=>algebraMap K[X] (RatFunc K) (p i))∈V) :
    S.card≤Module.finrank (RatFunc K) V := by
  classical
  let σ := strictRatShiftEquiv h
  let _ : RingHomSurjective (strictRatShiftEquiv h).toRingHom := ⟨σ.surjective⟩
  have hi (j : ℕ) : (fun i=>algebraMap K[X] (RatFunc K) ((strictDifference h)^[j] (p i)))∈V := by
    induction j with
    | zero => exact hm
    | succ j ih =>
      let row := fun i=>algebraMap K[X] (RatFunc K) ((strictDifference h)^[j] (p i))
      have hs : strictSigmaLinear σ row∈V := by
        rw [← hstab]
        exact Submodule.mem_map.mpr ⟨row,ih,rfl⟩
      have he : (fun i=>algebraMap K[X] (RatFunc K) ((strictDifference h)^[j+1] (p i)))=
          strictSigmaLinear σ row-row := by
        funext i
        rw [Function.iterate_succ_apply',strictDifference,map_sub]
        change algebraMap K[X] (RatFunc K) (taylor h ((strictDifference h)^[j] (p i)))-
          row i = strictRatShift h (row i)-row i
        rw [strictRatShift_poly]
      rw [he]
      exact V.sub_mem hs ih
  let E : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let proj : (κ→RatFunc K) →ₗ[RatFunc K] (Fin S.card→RatFunc K) :=
    { toFun := fun r i=>r (E i).val
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  let q (j : Fin S.card) (i : κ) :=
    algebraMap K[X] (RatFunc K) (strictWeightedDifference h j.val (p i))
  have hq : LinearIndependent (RatFunc K) q := by
    apply LinearIndependent.of_comp proj
    change LinearIndependent (RatFunc K) (fun j i : Fin S.card=>
      algebraMap K[X] (RatFunc K) (strictWeightedDifference h j.val (p (E i).val)))
    apply strictWeightedDifference_rows_independent h hh
      (fun i=>p (E i).val) (fun i=>hp _ (E i).property)
    intro i j he
    exact E.injective (Subtype.ext (hd _ (E i).property _ (E j).property he))
  have hmem (j : Fin S.card) : q j∈V := by
    have hs := V.smul_mem (algebraMap K[X] (RatFunc K) (X^j.val)) (hi j.val)
    convert hs using 1
    funext i
    simp [q,strictWeightedDifference,map_mul]
  let q' (j : Fin S.card) : V := ⟨q j,hmem j⟩
  have hLI : LinearIndependent (RatFunc K) q' := LinearIndependent.of_comp V.subtype hq
  simpa only [Fintype.card_fin] using hLI.fintype_card_le_finrank

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictStableRows_support_rank
