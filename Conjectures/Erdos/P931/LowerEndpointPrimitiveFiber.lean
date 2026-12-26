module
public import Conjectures.Erdos.P931.LowerEndpointFiveReduction
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Primitive generation means that agreement on the two coordinates
forces two field embeddings to agree everywhere. -/
theorem primitive_pair_hom_ext (F G : RatFunc K)
    (hgen : IntermediateField.adjoin K ({F,G} : Set (RatFunc K))=⊤)
    (φ ψ : RatFunc K →ₐ[K] L) (hF : φ F=ψ F) (hG : φ G=ψ G) : φ=ψ := by
  let E : IntermediateField K (RatFunc K) := {
    (φ.toRingHom.eqLocusField ψ.toRingHom).toSubring with
    algebraMap_mem' := fun r => (φ.commutes r).trans (ψ.commutes r).symm
    inv_mem' := fun _ h => eq_on_inv₀ φ ψ h }
  have h : IntermediateField.adjoin K ({F,G} : Set (RatFunc K))≤E := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    change φ a=ψ a
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl
    · exact hF
    · exact hG
  rw [hgen] at h
  ext a
  exact h (by trivial : a∈(⊤ : IntermediateField K (RatFunc K)))

/-- Evaluate rational functions at a transcendental argument. -/
def primitiveEval (a : L) (ha : Transcendental K a) : RatFunc K →ₐ[K] L :=
  RatFunc.liftAlgHom (Polynomial.aeval a)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      ((transcendental_iff_injective).mp ha))

theorem primitiveEval_of_polynomial (f : RatFunc K) (hf : f.denom=1)
    (a : L) (ha : Transcendental K a) :
    primitiveEval a ha f=Polynomial.aeval a f.num := by
  rw [primitiveEval,RatFunc.liftAlgHom_apply,hf,map_one,div_one]

theorem primitiveEval_X (a : L) (ha : Transcendental K a) :
    primitiveEval a ha (RatFunc.X : RatFunc K)=a := by
  rw [primitiveEval_of_polynomial _ RatFunc.denom_X]
  simp

/-- On a transcendental fibre of a polynomial G the values of the other
polynomial F are distinct, provided the actual maps generate K(t).
This proves the nonvanishing input of the fibre discriminant. -/
theorem primitive_generic_fibre_injective (F G : RatFunc K)
    (hFden : F.denom=1) (hGden : G.denom=1)
    (hgen : IntermediateField.adjoin K ({F,G} : Set (RatFunc K))=⊤)
    (y : L) (hy : Transcendental K y) :
    Set.InjOn (fun a : L => Polynomial.aeval a F.num)
      {a : L | Polynomial.aeval a G.num=y} := by
  intro a ha b hb he
  change Polynomial.aeval a G.num=y at ha
  change Polynomial.aeval b G.num=y at hb
  change Polynomial.aeval a F.num=Polynomial.aeval b F.num at he
  have haT : Transcendental K (Polynomial.aeval a G.num) := by rwa [ha]
  have hbT : Transcendental K (Polynomial.aeval b G.num) := by rwa [hb]
  have hat : Transcendental K a := (transcendental_aeval_iff.mp haT).1
  have hbt : Transcendental K b := (transcendental_aeval_iff.mp hbT).1
  have h : primitiveEval a hat=primitiveEval b hbt := by
    apply primitive_pair_hom_ext F G hgen
    · simpa only [primitiveEval_of_polynomial F hFden] using he
    · simp only [primitiveEval_of_polynomial G hGden,ha,hb]
  have hx := congrArg (fun ψ : RatFunc K →ₐ[K] L => ψ RatFunc.X) h
  simpa only [primitiveEval_X] using hx

/-- The ordered-pair product over any finite generic fibre is nonzero.
In particular one may take the complete fibre over an algebraic closure
of K(Y), after constructing the generic root multiset. -/
theorem primitive_generic_pair_product_ne_zero [DecidableEq L]
    (F G : RatFunc K) (hFden : F.denom=1) (hGden : G.denom=1)
    (hgen : IntermediateField.adjoin K ({F,G} : Set (RatFunc K))=⊤)
    (y : L) (hy : Transcendental K y)
    (s : Finset L) (hs : ∀ a∈s,Polynomial.aeval a G.num=y) :
    (∏ a∈s,∏ b∈s.erase a,(Polynomial.aeval a F.num-Polynomial.aeval b F.num))≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  apply Finset.prod_ne_zero_iff.mpr
  intro b hb
  have hba := Finset.mem_erase.mp hb
  apply sub_ne_zero.mpr
  intro he
  exact hba.1 (primitive_generic_fibre_injective F G hFden hGden hgen y hy
    (hs a ha) (hs b hba.2) he).symm

/-- The genuine generic fibre has D distinct roots, and its actual
ordered-difference product is nonzero. The parameter y need only be
transcendental; no assumed enumeration of the D branches is used. -/
theorem primitive_generic_complete_fibre [CharZero K] [IsAlgClosed L] [DecidableEq L]
    (F G : RatFunc K) (hFden : F.denom=1) (hGden : G.denom=1)
    (hgen : IntermediateField.adjoin K ({F,G} : Set (RatFunc K))=⊤)
    (hG : 0<G.num.natDegree) (y : L) (hy : Transcendental K y) :
    let p := G.num.map (algebraMap K L)-C y
    let s := p.roots.toFinset
    s.card=G.num.natDegree ∧
      (∏ a∈s,∏ b∈s.erase a,(Polynomial.aeval a F.num-Polynomial.aeval b F.num))≠0 := by
  intro p s
  have hpdeg : p.natDegree=G.num.natDegree := by
    simp only [p,natDegree_sub_C,natDegree_map]
  have hp : p≠0 := by
    intro he
    rw [he,natDegree_zero] at hpdeg
    omega
  have hs (a : L) (ha : a∈s) : Polynomial.aeval a G.num=y := by
    have hr := (mem_roots hp).mp (Multiset.mem_toFinset.mp ha)
    change p.eval a=0 at hr
    simp only [p,eval_sub,eval_C,eval_map] at hr
    exact sub_eq_zero.mp hr
  refine ⟨?_,primitive_generic_pair_product_ne_zero F G hFden hGden hgen y hy s hs⟩
  have hnodup : p.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro a
    rw [count_roots]
    by_contra! ha
    have hroot := isRoot_iterate_derivative_of_lt_rootMultiplicity ha
    change p.derivative.eval a=0 at hroot
    have hroot0 := isRoot_iterate_derivative_of_lt_rootMultiplicity
      (show 0<p.rootMultiplicity a by omega)
    change p.IsRoot a at hroot0
    have haS : a∈s := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hroot0)
    have haT : Transcendental K (Polynomial.aeval a G.num) := by rwa [hs a haS]
    have hat : Transcendental K a := (transcendental_aeval_iff.mp haT).1
    simp only [p,derivative_sub,derivative_C,sub_zero,derivative_map,eval_map] at hroot
    have hd : G.num.derivative=0 := (transcendental_iff.mp hat) _ hroot
    exact (derivative_ne_zero.mpr (by omega : G.num.natDegree≠0)) hd
  rw [show s=p.roots.toFinset by rfl,Multiset.toFinset_card_of_nodup hnodup,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,hpdeg]

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.primitive_generic_complete_fibre
#print axioms Conjectures.Erdos.P931.LowerEndpoint.primitive_pair_hom_ext
#print axioms Conjectures.Erdos.P931.LowerEndpoint.primitive_generic_fibre_injective
#print axioms Conjectures.Erdos.P931.LowerEndpoint.primitive_generic_pair_product_ne_zero
