module
public import Erdos931.Geometry.Disks.StrictDiskBoundedDirection
public import Erdos931.Geometry.Disks.StrictDiskLevelHarmonic

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
attribute [local instance] Classical.decEq

theorem strictDisk_gaussProd_mono_radius (O : ValuationSubring K) (x : K)
    (r s : O.ValueGroup) (hrs : r≤s) (R : Multiset K) :
    strictDiskGaussProd O x r R≤strictDiskGaussProd O x s R := by
  induction R using Multiset.induction_on with
  | empty => simp [strictDiskGaussProd]
  | cons a R ih =>
    simp only [strictDiskGaussProd,Multiset.map_cons,Multiset.prod_cons] at *
    exact mul_le_mul' (max_le_max hrs le_rfl) ih

/-- A smaller disc containing a genuine numerator root experiences
strict Gauss norm increase when enlarged beyond that root. -/
theorem strictDisk_gaussPoly_strict_radius (O : ValuationSubring K) (P : K[X])
    (hP : P≠0) (x a : K) (ha : a∈P.roots) (r s : O.ValueGroup)
    (hr : r≠0) (hrs : r<s) (hxa : strictDiskDist O x a≤r) :
    strictDiskGaussPoly O x r P<strictDiskGaussPoly O x s P := by
  unfold strictDiskGaussPoly
  apply mul_lt_mul_of_pos_left _ (pos_iff_ne_zero.mpr (O.valuation.ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hP)))
  obtain ⟨R,hR⟩:=Multiset.exists_cons_of_mem ha
  rw [hR]
  simp only [strictDiskGaussProd,Multiset.map_cons,Multiset.prod_cons,max_eq_left hxa,
    max_eq_left (hxa.trans hrs.le)]
  have hmono := strictDisk_gaussProd_mono_radius O x r s hrs.le R
  have hpos := pos_iff_ne_zero.mpr (strictDisk_gaussProd_ne_zero O x r hr R)
  calc
    _ < s*strictDiskGaussProd O x r R := mul_lt_mul_of_pos_right hrs hpos
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (show 0≤s from zero_le)

/-- Unit-norm subdiscs of a bounded pole-free direction contain
neither a numerator root nor a denominator root. This excludes
another positive-degree boundary strictly inside that direction. -/
theorem strictDisk_inner_unit_rootFree (O : ValuationSubring K) (P Q : K[X])
    (hP : P≠0) (x a : K) (r s : O.ValueGroup)
    (hr : r≠0) (hrs : r<s)
    (hpole : ∀ a∈Q.roots,s≤strictDiskDist O x a)
    (hunit : strictDiskGaussPoly O x r P=strictDiskGaussPoly O x r Q)
    (hbounded : strictDiskGaussPoly O x s P≤strictDiskGaussPoly O x s Q)
    (ha : strictDiskDist O x a≤r) :
    a∉P.roots ∧ a∉Q.roots := by
  have he : strictDiskGaussPoly O x r Q=strictDiskGaussPoly O x s Q := by
    unfold strictDiskGaussPoly strictDiskGaussProd
    congr 1
    congr 1
    apply Multiset.map_congr rfl
    intro a ha
    rw [max_eq_right (hrs.le.trans (hpole a ha)),max_eq_right (hpole a ha)]
  refine ⟨?_,fun h=>hrs.not_ge ((hpole a h).trans ha)⟩
  intro h
  have hh := strictDisk_gaussPoly_strict_radius O P hP x a h r s hr hrs ha
  rw [hunit,he] at hh
  exact hbounded.not_gt hh

theorem strictDisk_level_boundary_has_root (O : ValuationSubring K) (A C : Finset K)
    (P Q : K[X]) (r _s : O.ValueGroup)
    (hpositive : 0<(strictDiskClusterSlope P Q C).toNat+
      ∑ B∈strictDiskLevelChildren O A C r,(-strictDiskClusterSlope P Q B).toNat) :
    ∃ a∈C,a∈P.roots ∨ a∈Q.roots := by
  classical
  by_contra! h
  have hn (D : Finset K) (hD : D⊆C) : strictDiskClusterSlope P Q D=0 := by
    have hP : strictDiskAnchorCount P.roots D=0 := by
      apply Multiset.card_eq_zero.mpr
      rw [Multiset.filter_eq_nil]
      intro a ha haD
      exact (h a (hD haD)).1 ha
    have hQ : strictDiskAnchorCount Q.roots D=0 := by
      apply Multiset.card_eq_zero.mpr
      rw [Multiset.filter_eq_nil]
      intro a ha haD
      exact (h a (hD haD)).2 ha
    simp [strictDiskClusterSlope,hP,hQ]
  rw [hn C (Finset.Subset.refl _)] at hpositive
  have hs : (∑ B∈strictDiskLevelChildren O A C r,(-strictDiskClusterSlope P Q B).toNat)=0 := by
    apply Finset.sum_eq_zero
    intro B hB
    simp [hn B (Finset.mem_filter.mp hB).2]
  rw [hs] at hpositive
  omega

/-- Two eligible children of different genuine unit boundaries
cannot overlap. The smaller boundary has a real root, whereas the
pole-free larger child admits none in any unit subdisc. -/
theorem strictDisk_distinct_boundary_children (O : ValuationSubring K)
    (A C₁ C₂ B₁ B₂ : Finset K) (P Q : K[X]) (hP : P≠0)
    (hQ : ∀ a∈Q.roots,a∈A) (x₁ x₂ τ : K)
    (r₁ r₂ s₂ : O.ValueGroup) (h₂ : s₂<O.valuation τ) (hs₂ : s₂≠0)
    (hr₁ : r₁<O.valuation τ) (_hr₂ : r₂<s₂)
    (hC₁ : C₁∈strictDiskLevel O A (O.valuation τ)) (hx₁ : x₁∈C₁)
    (hC₂ : C₂∈strictDiskLevel O A s₂) (hx₂ : x₂∈C₂)
    (hB₁ : B₁∈strictDiskLevelChildren O A C₁ r₁)
    (hB₂ : B₂∈strictDiskLevelChildren O A C₂ r₂)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r₁ ∨ O.valuation τ≤strictDiskDist O a b)
    (hn : strictDiskAnchorCount Q.roots B₁=0)
    (hu₁ : strictDiskGaussPoly O x₁ (O.valuation τ) P=
      strictDiskGaussPoly O x₁ (O.valuation τ) Q)
    (hu₂ : strictDiskGaussPoly O x₂ s₂ P=strictDiskGaussPoly O x₂ s₂ Q)
    (hpos₂ : 0<(strictDiskClusterSlope P Q C₂).toNat+
      ∑ B∈strictDiskLevelChildren O A C₂ r₂,(-strictDiskClusterSlope P Q B).toNat) :
    Disjoint B₁ B₂ := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro y hy₁ hy₂
  have hyC₂ := (Finset.mem_filter.mp hB₂).2 hy₂
  have hxy₂ : strictDiskDist O x₂ y≤s₂ := by
    rw [strictDisk_level_eq_cluster O A C₂ _ hC₂ x₂ hx₂,strictDisk_mem_cluster] at hyC₂
    exact hyC₂.2
  have hbnd := strictDisk_child_noPole_bounded O A C₁ B₁ P Q hQ x₁ τ y r₁
    (O.valuation τ) hr₁ le_rfl hC₁ hx₁ hB₁ hy₁ hgap hn hu₁.le
  have hpole := strictDisk_child_noPole_dist O A C₁ B₁ Q hQ x₁ τ y r₁ hr₁ hC₁ hx₁ hB₁ hy₁ hgap hn
  have he : strictDiskGaussPoly O y s₂ P=strictDiskGaussPoly O y s₂ Q := by
    rw [←strictDisk_gaussPoly_rebase O x₂ y s₂ hxy₂ P,
      ←strictDisk_gaussPoly_rebase O x₂ y s₂ hxy₂ Q,hu₂]
  obtain ⟨a,ha,hroot⟩:=strictDisk_level_boundary_has_root O A C₂ P Q r₂ s₂ hpos₂
  have hya : strictDiskDist O y a≤s₂ := by
    have hy' := (Finset.mem_filter.mp hB₂).2 hy₂
    rw [strictDisk_level_eq_cluster O A C₂ s₂ hC₂ y hy',strictDisk_mem_cluster] at ha
    exact ha.2
  exact (strictDisk_inner_unit_rootFree O P Q hP y a s₂ _ hs₂ h₂ hpole he hbnd hya).elim
    (fun hp hq=> hroot.elim hp hq) 

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_gaussPoly_strict_radius
#print axioms Conjectures.Erdos.P931.strictDisk_inner_unit_rootFree
#print axioms Conjectures.Erdos.P931.strictDisk_level_boundary_has_root
#print axioms Conjectures.Erdos.P931.strictDisk_distinct_boundary_children
