module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Powerset

/-!
# The actual Johnson-slice projection estimate

This uses the real Euclidean space indexed by literal fixed-size
subsets of Fin n. The indicator span is invariant under each
ground-set permutation, and the action on the slice is transitive.
The diagonal of the actual orthogonal projector is therefore the
rank divided by the number of coordinates. Cauchy--Schwarz bounds
each matrix entry by that diagonal; a nonnegative vector in the
span has each coordinate at most this factor times its total mass.

The polynomial-in-intersection-size membership and counting identities
needed to apply this to the lower-endpoint trace are separate.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators
noncomputable section

section Generic
variable {Ω : Type*} [Fintype Ω]

/-- The orthogonal coordinate permutation. -/
def slicePermute (p : Equiv.Perm Ω) :
    EuclideanSpace ℝ Ω ≃ₗᵢ[ℝ] EuclideanSpace ℝ Ω :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p

theorem slicePermute_apply (p : Equiv.Perm Ω) (x : EuclideanSpace ℝ Ω) (i : Ω) :
    slicePermute p x (p i)=x i := by
  simp [slicePermute,LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft']

theorem slicePermute_basis (p : Equiv.Perm Ω) (i : Ω) :
    slicePermute p (EuclideanSpace.basisFun Ω ℝ i)=EuclideanSpace.basisFun Ω ℝ (p i) := by
  classical
  simp only [slicePermute,EuclideanSpace.basisFun_apply,EuclideanSpace.piLpCongrLeft_single]

/-- Matrix diagonal of the actual orthogonal projector. -/
def sliceDiag (V : Submodule ℝ (EuclideanSpace ℝ Ω)) (i : Ω) : ℝ :=
  V.starProjection (EuclideanSpace.basisFun Ω ℝ i) i

theorem sliceDiag_norm (V : Submodule ℝ (EuclideanSpace ℝ Ω)) (i : Ω) :
    sliceDiag V i=‖V.starProjection (EuclideanSpace.basisFun Ω ℝ i)‖^2 := by
  have h := V.re_inner_starProjection_eq_normSq (EuclideanSpace.basisFun Ω ℝ i)
  change inner ℝ (V.starProjection (EuclideanSpace.basisFun Ω ℝ i))
    (EuclideanSpace.basisFun Ω ℝ i)=_ at h
  rw [EuclideanSpace.inner_basisFun_real] at h
  exact h

/-- The diagonal sum is literally the dimension, using a genuine
orthonormal basis of the subspace. -/
theorem sliceDiag_sum (V : Submodule ℝ (EuclideanSpace ℝ Ω)) :
    ∑ i : Ω,sliceDiag V i=(Module.finrank ℝ V:ℝ) := by
  let b := stdOrthonormalBasis ℝ V
  have hd (i : Ω) :
      sliceDiag V i = ∑ j : Fin (Module.finrank ℝ V),
        ((b j : EuclideanSpace ℝ Ω) i)^2 := by
    let ev : V→ₗ[ℝ] ℝ := (EuclideanSpace.projₗ i).comp V.subtype
    have h := congrArg ev (b.orthogonalProjectionOnto_apply_eq_sum
      (EuclideanSpace.basisFun Ω ℝ i))
    simp only [map_sum,map_smul,smul_eq_mul] at h
    change sliceDiag V i =
      ∑ j : Fin (Module.finrank ℝ V),
        inner ℝ (b j : EuclideanSpace ℝ Ω) (EuclideanSpace.basisFun Ω ℝ i)*
          ((b j : EuclideanSpace ℝ Ω) i) at h
    simpa only [EuclideanSpace.inner_basisFun_real,pow_two] using h
  simp_rw [hd]
  rw [Finset.sum_comm]
  have hn (j : Fin (Module.finrank ℝ V)) :
      ∑ i : Ω,((b j : EuclideanSpace ℝ Ω) i)^2=1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    have hb : ‖b j‖=1 := b.orthonormal.1 j
    change ‖b j‖^2=1
    rw [hb,one_pow]
  simp_rw [hn]
  simp

/-- Coordinate permutations preserving the actual subspace also
preserve the projector diagonal. -/
theorem sliceDiag_perm (V : Submodule ℝ (EuclideanSpace ℝ Ω))
    (p : Equiv.Perm Ω)
    (hp : V.map (slicePermute p).toLinearEquiv.toLinearMap=V) (i : Ω) :
    sliceDiag V (p i)=sliceDiag V i := by
  have h := (slicePermute p).toLinearIsometry.map_starProjection V
    (EuclideanSpace.basisFun Ω ℝ i)
  change slicePermute p (V.starProjection (EuclideanSpace.basisFun Ω ℝ i)) =
      (V.map (slicePermute p).toLinearEquiv.toLinearMap).starProjection
        (slicePermute p (EuclideanSpace.basisFun Ω ℝ i)) at h
  have hproj (U W : Submodule ℝ (EuclideanSpace ℝ Ω)) (hUW : U=W) :
      U.starProjection=W.starProjection := by
    subst W
    rfl
  rw [hproj _ _ hp,slicePermute_basis] at h
  have he := congrArg (fun x : EuclideanSpace ℝ Ω=>x (p i)) h
  rw [slicePermute_apply] at he
  exact he.symm

/-- Under a transitive action by preserving coordinate permutations,
the actual projector diagonal is rank/card. -/
theorem sliceDiag_uniform (V : Submodule ℝ (EuclideanSpace ℝ Ω))
    (htrans : ∀ i j : Ω,∃ p : Equiv.Perm Ω,
      p i=j ∧ V.map (slicePermute p).toLinearEquiv.toLinearMap=V) (i : Ω) :
    sliceDiag V i=(Module.finrank ℝ V:ℝ)/(Fintype.card Ω:ℝ) := by
  have hsame (j : Ω) : sliceDiag V j=sliceDiag V i := by
    obtain ⟨p,hp,hV⟩ := htrans i j
    rw [← hp,sliceDiag_perm V p hV]
  have h := sliceDiag_sum V
  simp_rw [hsame] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have : Nonempty Ω := ⟨i⟩
  have hc : (Fintype.card Ω:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (eq_div_iff hc).mpr
  exact (mul_comm _ _).trans h

/-- Projector entries are the Gram matrix of the projected unit
vectors. Thus when diagonal values agree, every entry is at most
that common diagonal value. -/
theorem sliceProjection_entry_le (V : Submodule ℝ (EuclideanSpace ℝ Ω))
    (i j : Ω) (hdiag : sliceDiag V i=sliceDiag V j) :
    V.starProjection (EuclideanSpace.basisFun Ω ℝ j) i≤sliceDiag V i := by
  let x := EuclideanSpace.basisFun Ω ℝ i
  let y := EuclideanSpace.basisFun Ω ℝ j
  have hentry := V.inner_starProjection_left_eq_right x (V.starProjection y)
  rw [V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem y)] at hentry
  have hentry' : inner ℝ (V.starProjection x) (V.starProjection y) =
      V.starProjection y i := by
    exact hentry.trans (EuclideanSpace.basisFun_inner Ω ℝ _ _)
  have hx : sliceDiag V i=‖V.starProjection x‖^2 := sliceDiag_norm V i
  have hy : sliceDiag V j=‖V.starProjection y‖^2 := sliceDiag_norm V j
  calc
    _ = inner ℝ (V.starProjection x) (V.starProjection y) := hentry'.symm
    _ ≤ ‖V.starProjection x‖*‖V.starProjection y‖ := real_inner_le_norm _ _
    _ ≤ sliceDiag V i := by
      nlinarith only [sq_nonneg (‖V.starProjection x‖-‖V.starProjection y‖),hx,hy,hdiag]

/-- A nonnegative vector in a transitive invariant subspace obeys
the actual finite orthogonal projector estimate. No projection
matrix or rank bound is supplied as a hypothesis. -/
theorem sliceProjection_mass_bound (V : Submodule ℝ (EuclideanSpace ℝ Ω))
    (htrans : ∀ i j : Ω,∃ p : Equiv.Perm Ω,
      p i=j ∧ V.map (slicePermute p).toLinearEquiv.toLinearMap=V)
    (f : EuclideanSpace ℝ Ω) (hf : f∈V) (hnonneg : ∀ j,0≤f j) (i : Ω) :
    f i≤(Module.finrank ℝ V:ℝ)/(Fintype.card Ω:ℝ)*(∑ j : Ω,f j) := by
  let b := EuclideanSpace.basisFun Ω ℝ
  let ev : EuclideanSpace ℝ Ω→ₗ[ℝ] ℝ :=
    (EuclideanSpace.projₗ i).comp V.starProjection.toLinearMap
  have h := congrArg ev (b.sum_repr f)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  change (∑ j : Ω,f j*V.starProjection (b j) i)=V.starProjection f i at h
  rw [V.starProjection_eq_self_iff.mpr hf] at h
  have hdiag := sliceDiag_uniform V htrans i
  calc
    _ = ∑ j : Ω,f j*V.starProjection (b j) i := h.symm
    _ ≤ ∑ j : Ω,f j*sliceDiag V i := by
      apply Finset.sum_le_sum
      intro j _
      have hd : sliceDiag V i=sliceDiag V j :=
        hdiag.trans (sliceDiag_uniform V htrans j).symm
      exact mul_le_mul_of_nonneg_left (sliceProjection_entry_le V i j hd) (hnonneg j)
    _ = _ := by rw [← Finset.sum_mul,hdiag,mul_comm]

end Generic

/-!
## Genuine finite subsets and inclusion indicators
-/

/-- The type of literal k-subsets of Fin n. -/
abbrev JohnsonSet (n k : ℕ) :=
  ↥((Finset.univ : Finset (Fin n)).powersetCard k)

theorem johnsonSet_card (n k : ℕ) :
    Fintype.card (JohnsonSet n k)=Nat.choose n k := by
  rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem johnsonSet_val_card {n k : ℕ} (S : JohnsonSet n k) : S.val.card=k :=
  (Finset.mem_powersetCard.mp S.prop).2

/-- The ground permutation really maps k-subsets to k-subsets. -/
def johnsonPerm (n k : ℕ) (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (JohnsonSet n k) :=
  Equiv.subtypeEquiv (Equiv.finsetCongr p) (fun S=>by
    simp [Finset.mem_powersetCard,Equiv.finsetCongr_apply])

theorem johnsonPerm_val (n k : ℕ) (p : Equiv.Perm (Fin n)) (S : JohnsonSet n k) :
    (johnsonPerm n k p S).val=S.val.map p.toEmbedding := rfl

/-- The fixed-cardinality slice is transitive under ground permutations.
Bijections on a subset and its equal-sized complement extend to a
permutation of the ground set. -/
theorem johnsonPerm_transitive {n k : ℕ} (S T : JohnsonSet n k) :
    ∃ p : Equiv.Perm (Fin n),johnsonPerm n k p S=T := by
  classical
  have hc : S.val.card=T.val.card :=
    (johnsonSet_val_card S).trans (johnsonSet_val_card T).symm
  let es : (S.val : Set (Fin n)) ≃ (T.val : Set (Fin n)) := Finset.equivOfCardEq hc
  have hcard : Fintype.card {a : Fin n // a∈S.val} =
      Fintype.card {a : Fin n // a∈T.val} := by
    simpa only [Fintype.card_coe] using hc
  have hcomp := Fintype.card_compl_eq_card_compl
    (fun a : Fin n=>a∈S.val) (fun a : Fin n=>a∈T.val) hcard
  let ec : ((S.val : Set (Fin n))ᶜ : Set (Fin n)) ≃
      ((T.val : Set (Fin n))ᶜ : Set (Fin n)) := Fintype.equivOfCardEq hcomp
  let p' := (Equiv.Set.compl es).symm ec
  let p : Equiv.Perm (Fin n) := p'.val
  refine ⟨p,?_⟩
  apply Subtype.ext
  rw [johnsonPerm_val]
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    change p x∈T.val
    have h := p'.prop ⟨x,hx⟩
    change p x=(es ⟨x,hx⟩).val at h
    rw [h]
    exact (es ⟨x,hx⟩).prop
  · rw [Finset.card_map,hc]

/-- Actual real-valued inclusion indicator of an r-subset on the
L-subset slice. -/
def johnsonIndicator (n L r : ℕ) (A : JohnsonSet n r) :
    EuclideanSpace ℝ (JohnsonSet n L) :=
  WithLp.toLp 2 (fun S=>if A.val⊆S.val then 1 else 0)

def johnsonSpan (n L r : ℕ) : Submodule ℝ (EuclideanSpace ℝ (JohnsonSet n L)) :=
  Submodule.span ℝ (Set.range (johnsonIndicator n L r))

/-- The dimension of the genuine indicator span is at most the
number of r-subsets, by the actual span of those vectors. -/
theorem johnsonSpan_finrank (n L r : ℕ) :
    Module.finrank ℝ (johnsonSpan n L r)≤Nat.choose n r := by
  rw [← johnsonSet_card n r]
  exact finrank_range_le_card (R:=ℝ) (johnsonIndicator n L r)

/-- Ground permutation transports inclusion indicators exactly. -/
theorem johnsonIndicator_perm (n L r : ℕ) (p : Equiv.Perm (Fin n))
    (A : JohnsonSet n r) :
    slicePermute (johnsonPerm n L p) (johnsonIndicator n L r A)=
      johnsonIndicator n L r (johnsonPerm n r p A) := by
  ext S
  obtain ⟨S',rfl⟩ := (johnsonPerm n L p).surjective S
  rw [slicePermute_apply]
  change (if A.val⊆S'.val then (1:ℝ) else 0)=
    if (johnsonPerm n r p A).val⊆(johnsonPerm n L p S').val then (1:ℝ) else 0
  rw [johnsonPerm_val,johnsonPerm_val]
  by_cases hsub : A.val⊆S'.val
  · rw [ite_eq_left hsub,ite_eq_left (Finset.map_subset_map.mpr hsub)]
  · rw [ite_eq_right hsub,ite_eq_right (fun h=>hsub (Finset.map_subset_map.mp h))]

/-- The actual indicator span is invariant under coordinate
permutations induced by every ground permutation. -/
theorem johnsonSpan_perm (n L r : ℕ) (p : Equiv.Perm (Fin n)) :
    (johnsonSpan n L r).map
      (slicePermute (johnsonPerm n L p)).toLinearEquiv.toLinearMap=johnsonSpan n L r := by
  unfold johnsonSpan
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨A,rfl⟩,rfl⟩
    exact ⟨johnsonPerm n r p A,(johnsonIndicator_perm n L r p A).symm⟩
  · rintro ⟨A,rfl⟩
    obtain ⟨A',rfl⟩ := (johnsonPerm n r p).surjective A
    exact ⟨johnsonIndicator n L r A',⟨A',rfl⟩,johnsonIndicator_perm n L r p A'⟩

/-- The genuine Johnson-slice projection estimate, with the actual
dimension bound and actual permutation action. To apply it to the
lower-endpoint trace remains to prove membership of the
intersection-size polynomial in this span and evaluate its mass. -/
theorem johnsonProjection_mass_bound (n L r : ℕ)
    (f : EuclideanSpace ℝ (JohnsonSet n L)) (hf : f∈johnsonSpan n L r)
    (hnonneg : ∀ S,0≤f S) (S₀ : JohnsonSet n L) :
    f S₀≤(Nat.choose n r:ℝ)/(Nat.choose n L:ℝ)*(∑ S : JohnsonSet n L,f S) := by
  have ht : ∀ S T : JohnsonSet n L,∃ p : Equiv.Perm (JohnsonSet n L),
      p S=T ∧ (johnsonSpan n L r).map (slicePermute p).toLinearEquiv.toLinearMap=
        johnsonSpan n L r := by
    intro S T
    obtain ⟨p,hp⟩ := johnsonPerm_transitive S T
    exact ⟨johnsonPerm n L p,hp,johnsonSpan_perm n L r p⟩
  have h := sliceProjection_mass_bound (johnsonSpan n L r) ht f hf hnonneg S₀
  rw [johnsonSet_card] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun S _=>hnonneg S)
  exact div_le_div_of_nonneg_right (by exact_mod_cast johnsonSpan_finrank n L r) (by positivity)

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.slicePermute_apply
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sliceDiag_norm
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sliceDiag_sum
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sliceDiag_perm
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sliceDiag_uniform
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sliceProjection_entry_le
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sliceProjection_mass_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonSet_card
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonPerm_transitive
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonSpan_finrank
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonIndicator_perm
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonSpan_perm
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonProjection_mass_bound
