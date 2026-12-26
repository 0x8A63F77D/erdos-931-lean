module
public import Erdos931.Geometry.Disks.StrictDiskChildResidues
public import Erdos931.Geometry.Disks.StrictDiskAllCentres

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- Increasing radius can only increase the numerator's Gauss
norm. This follows from termwise comparison of actual linear factors. -/
theorem strictDisk_gaussPoly_mono_radius (O : ValuationSubring K) (x : K)
    (r s : O.ValueGroup) (hrs : r≤s) (P : K[X]) :
    strictDiskGaussPoly O x r P≤strictDiskGaussPoly O x s P := by
  unfold strictDiskGaussPoly strictDiskGaussProd
  gcongr
  induction P.roots using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact mul_le_mul' (max_le_max hrs le_rfl) ih

/-- A direction without actual poles is bounded on every smaller
disc in it, whenever the boundary Gauss norm is bounded. No
nonarchimedean maximum principle is assumed: denominator factors
are unchanged, numerator factors only decrease. -/
theorem strictDisk_noPole_direction_bounded (O : ValuationSubring K)
    (P Q : K[X]) (x y : K) (r s : O.ValueGroup)
    (hrs : r≤s) (hxy : strictDiskDist O x y≤s)
    (hpole : ∀ a∈Q.roots,s≤strictDiskDist O y a)
    (hbounded : strictDiskGaussPoly O x s P≤strictDiskGaussPoly O x s Q) :
    strictDiskGaussPoly O y r P≤strictDiskGaussPoly O y r Q := by
  have he : strictDiskGaussPoly O y r Q=strictDiskGaussPoly O y s Q := by
    unfold strictDiskGaussPoly strictDiskGaussProd
    congr 1
    congr 1
    apply Multiset.map_congr rfl
    intro a ha
    rw [max_eq_right ((hrs.trans (hpole a ha))),max_eq_right (hpole a ha)]
  rw [he,←strictDisk_gaussPoly_rebase O x y s hxy Q]
  exact (strictDisk_gaussPoly_mono_radius O y r s hrs P).trans
    ((strictDisk_gaussPoly_rebase O x y s hxy P).ge.trans hbounded)

/-- The actual child cluster has no roots of Q. Then every center
in the child has no denominator root in its entire open direction. -/
theorem strictDisk_child_noPole_dist (O : ValuationSubring K) (A C B : Finset K)
    (Q : K[X]) (hQ : ∀ a∈Q.roots,a∈A) (x τ y : K)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (_hC : C∈strictDiskLevel O A (O.valuation τ)) (_hx : x∈C)
    (hB : B∈strictDiskLevelChildren O A C r) (hy : y∈B)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ O.valuation τ≤strictDiskDist O a b)
    (hn : strictDiskAnchorCount Q.roots B=0) :
    ∀ a∈Q.roots,O.valuation τ≤strictDiskDist O y a := by
  classical
  intro a ha
  by_contra! hh
  have hBl := (Finset.mem_filter.mp hB).1
  have hyA := strictDisk_level_subset O A B r hBl hy
  have hOpen : B=strictDiskOpenCluster O A y (O.valuation τ) :=
    (strictDisk_level_eq_cluster O A B r hBl y hy).trans
      (strictDisk_level_open_eq O A y hyA r _ hrs hgap)
  have haB : a∈B := by rw [hOpen,strictDisk_mem_open_cluster]; exact ⟨hQ a ha,hh⟩
  have hm : a∈Q.roots.filter (fun a=>a∈B) := Multiset.mem_filter.mpr ⟨ha,haB⟩
  have hp : 0<strictDiskAnchorCount Q.roots B := Multiset.card_pos_iff_exists_mem.mpr ⟨a,hm⟩
  omega

/-- Genuine boundedness propagated from a boundary into an actual
pole-free child subtree. The finite count zero is literal original
denominator multiplicity. -/
theorem strictDisk_child_noPole_bounded (O : ValuationSubring K) (A C B : Finset K)
    (P Q : K[X]) (hQ : ∀ a∈Q.roots,a∈A) (x τ y : K)
    (r t : O.ValueGroup) (hrs : r<O.valuation τ) (ht : t≤O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (hB : B∈strictDiskLevelChildren O A C r) (hy : y∈B)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ O.valuation τ≤strictDiskDist O a b)
    (hn : strictDiskAnchorCount Q.roots B=0)
    (hbounded : strictDiskGaussPoly O x (O.valuation τ) P≤strictDiskGaussPoly O x (O.valuation τ) Q) :
    strictDiskGaussPoly O y t P≤strictDiskGaussPoly O y t Q := by
  classical
  apply strictDisk_noPole_direction_bounded O P Q x y t _ ht _ 
    (strictDisk_child_noPole_dist O A C B Q hQ x τ y r hrs hC hx hB hy hgap hn) hbounded
  have hyC := (Finset.mem_filter.mp hB).2 hy
  rw [strictDisk_level_eq_cluster O A C _ hC x hx,strictDisk_mem_cluster] at hyC
  exact hyC.2

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_noPole_direction_bounded
#print axioms Conjectures.Erdos.P931.strictDisk_child_noPole_dist
#print axioms Conjectures.Erdos.P931.strictDisk_child_noPole_bounded
