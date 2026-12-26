module
public import Erdos931.Geometry.Disks.StrictDiskLevelDirections
public import Erdos931.Geometry.Disks.StrictDiskBoundaryDegree
public import Erdos931.Geometry.Disks.StrictDiskLevelHarmonic

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
attribute [local instance] Classical.decEq

def strictDiskAffineCoord (O : ValuationSubring K) (x τ a : K) : O := by
  classical
  exact if h : (a-x)/τ∈O then ⟨(a-x)/τ,h⟩ else 0

theorem strictDisk_affineCoord_val (O : ValuationSubring K) (x τ a : K)
    (hτ : τ≠0) (ha : strictDiskDist O x a≤O.valuation τ) :
    (strictDiskAffineCoord O x τ a : K)=(a-x)/τ := by
  have hv : O.valuation τ≠0 := O.valuation.ne_zero_iff.mpr hτ
  have hm : (a-x)/τ∈O := by
    rw [←O.valuation_le_one_iff,map_div₀,div_le_iff₀ (pos_iff_ne_zero.mpr hv),one_mul,
      ←strictDiskDist,strictDisk_dist_symm O a x]
    exact ha
  simp [strictDiskAffineCoord,hm]

theorem strictDisk_affineCoord_residue (O : ValuationSubring K) (x τ a b : K)
    (hτ : τ≠0) (ha : strictDiskDist O x a≤O.valuation τ)
    (hb : strictDiskDist O x b≤O.valuation τ) :
    IsLocalRing.residue O (strictDiskAffineCoord O x τ a)=
      IsLocalRing.residue O (strictDiskAffineCoord O x τ b) ↔
      strictDiskDist O a b<O.valuation τ := by
  obtain ⟨u,v,hu,hv,he⟩:=strictDisk_open_direction_iff O x a b τ hτ ha hb
  have h1 : strictDiskAffineCoord O x τ a=u := Subtype.ext ((strictDisk_affineCoord_val O x τ a hτ ha).trans hu.symm)
  have h2 : strictDiskAffineCoord O x τ b=v := Subtype.ext ((strictDisk_affineCoord_val O x τ b hτ hb).trans hv.symm)
  rw [h1,h2,he]

def strictDiskRepresentative (B : Finset K) : K := by
  classical
  exact if h : B.Nonempty then h.choose else 0

theorem strictDisk_repr_mem (B : Finset K) (hB : B.Nonempty) :
    strictDiskRepresentative B∈B := by
  classical
  unfold strictDiskRepresentative
  rw [dite_eq_left hB]
  exact hB.choose_spec

def strictDiskChildResidue (O : ValuationSubring K) (x τ : K) (B : Finset K) :
    IsLocalRing.ResidueField O :=
  IsLocalRing.residue O (strictDiskAffineCoord O x τ (strictDiskRepresentative B))

theorem strictDisk_level_eq_cluster (O : ValuationSubring K) (A B : Finset K)
    (r : O.ValueGroup) (hB : B∈strictDiskLevel O A r) (a : K) (ha : a∈B) :
    B=strictDiskCluster O A a r := by
  classical
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hB
  have h_a := (strictDisk_mem_cluster O A x a r).mp ha
  have hmem := (strictDisk_mem_cluster O A a a r).mpr ⟨h_a.1,by simp [strictDiskDist]⟩
  exact Finset.Subset.antisymm
    (strictDisk_cluster_nested O A x a r r le_rfl ⟨a,ha,hmem⟩)
    (strictDisk_cluster_nested O A a x r r le_rfl ⟨a,hmem,ha⟩)

/-- Each child is exactly the finite anchor intersection of an affine residue direction. -/
theorem strictDisk_child_open (O : ValuationSubring K) (A C B : Finset K) (x τ : K)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (_hC : C∈strictDiskLevel O A (O.valuation τ)) (_hx : x∈C)
    (hB : B∈strictDiskLevelChildren O A C r)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ O.valuation τ≤strictDiskDist O a b) :
    B=strictDiskOpenCluster O A (strictDiskRepresentative B) (O.valuation τ) := by
  classical
  have hBl := (Finset.mem_filter.mp hB).1
  have hb := strictDisk_repr_mem B (strictDisk_level_nonempty O A B r hBl)
  exact (strictDisk_level_eq_cluster O A B r hBl _ hb).trans
    (strictDisk_level_open_eq O A _ (strictDisk_level_subset O A B r hBl hb) r _ hrs hgap)

theorem strictDisk_child_coord_dist (O : ValuationSubring K) (A C B : Finset K)
    (x τ : K) (r : O.ValueGroup)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (hB : B∈strictDiskLevelChildren O A C r) :
    strictDiskDist O x (strictDiskRepresentative B)≤O.valuation τ := by
  classical
  have hBl := (Finset.mem_filter.mp hB).1
  have hb := strictDisk_repr_mem B (strictDisk_level_nonempty O A B r hBl)
  have hmem := (Finset.mem_filter.mp hB).2 hb
  rw [strictDisk_level_eq_cluster O A C _ hC x hx] at hmem
  exact ((strictDisk_mem_cluster O A x _ _).mp hmem).2

/-- The residue coordinates of distinct children cannot coincide. -/
theorem strictDisk_child_residue_injective (O : ValuationSubring K) (A C : Finset K) (x τ : K)
    (hτ : τ≠0) (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ O.valuation τ≤strictDiskDist O a b) :
    Set.InjOn (strictDiskChildResidue O x τ) (strictDiskLevelChildren O A C r) := by
  classical
  intro B hb D hd he
  have hBl := (Finset.mem_filter.mp hb).1
  have hDl := (Finset.mem_filter.mp hd).1
  have hbr := strictDisk_repr_mem B (strictDisk_level_nonempty O A B r hBl)
  have hdr := strictDisk_repr_mem D (strictDisk_level_nonempty O A D r hDl)
  have hdist := (strictDisk_affineCoord_residue O x τ _ _ hτ
    (strictDisk_child_coord_dist O A C B x τ r hC hx hb)
    (strictDisk_child_coord_dist O A C D x τ r hC hx hd)).mp he
  have hm : strictDiskRepresentative D∈B := by
    rw [strictDisk_child_open O A C B x τ r hrs hC hx hb hgap,strictDisk_mem_open_cluster]
    exact ⟨strictDisk_level_subset O A D r hDl hdr,hdist⟩
  by_contra! hne
  exact Finset.disjoint_left.mp (strictDisk_level_disjoint O A B D r hBl hDl hne) hm hdr

/-- Every original polynomial's child mass is exactly its affine residue-direction count, even after common nonzero normalization. -/
theorem strictDisk_child_count_residue (O : ValuationSubring K) (A C B : Finset K)
    (P : K[X]) (hP : ∀ a∈P.roots,a∈A) (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (hB : B∈strictDiskLevelChildren O A C r)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ O.valuation τ≤strictDiskDist O a b)
    (U : O[X]) (hU : U.map O.subtype=Polynomial.C c*(P.comp (Polynomial.C τ*X+Polynomial.C x))) :
    strictDiskDirectionCount O (strictDiskChildResidue O x τ B) (U.map O.subtype).roots =
      strictDiskAnchorCount P.roots B := by
  classical
  rw [hU,roots_C_mul _ hc]
  unfold strictDiskChildResidue
  rw [strictDisk_affine_direction_count O A P hP x τ hτ]
  have hu := strictDisk_affineCoord_val O x τ _ hτ
    (strictDisk_child_coord_dist O A C B x τ r hC hx hB)
  rw [hu,show τ*((strictDiskRepresentative B-x)/τ)+x=strictDiskRepresentative B by field_simp; ring]
  rw [←strictDisk_child_open O A C B x τ r hrs hC hx hB hgap]

/-- A residue direction containing an affine original root necessarily appears among the genuine children. -/
theorem strictDisk_positive_direction_child (O : ValuationSubring K) (A C : Finset K)
    (P : K[X]) (hP : ∀ a∈P.roots,a∈A) (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (U : O[X]) (hU : U.map O.subtype=Polynomial.C c*(P.comp (Polynomial.C τ*X+Polynomial.C x)))
    (z : IsLocalRing.ResidueField O)
    (hpos : 0<strictDiskDirectionCount O z (U.map O.subtype).roots) :
    z∈(strictDiskLevelChildren O A C r).image (strictDiskChildResidue O x τ) := by
  classical
  rw [hU,roots_C_mul _ hc] at hpos
  obtain ⟨b,hb,⟨hbO,hbz⟩⟩:=strictDisk_direction_positive O z _ hpos
  let a := τ*b+x
  have ha : a∈P.roots := by
    rw [←map_roots_comp_C_mul_X_add_C P τ x hτ.isUnit]
    exact Multiset.mem_map.mpr ⟨b,hb,rfl⟩
  have hd : strictDiskDist O x a≤O.valuation τ := by
    have hv := (O.valuation_le_one_iff b).mpr hbO
    unfold strictDiskDist a
    rw [show x-(τ*b+x)= -(τ*b) by ring,O.valuation.map_neg,map_mul]
    calc
      _ ≤ O.valuation τ * 1 := by gcongr
      _ = _ := mul_one _
  have haC : a∈C := by
    rw [strictDisk_level_eq_cluster O A C _ hC x hx,strictDisk_mem_cluster]
    exact ⟨hP a ha,hd⟩
  obtain ⟨B,hB,haB⟩:=strictDisk_level_children_cover O A C r _ hrs.le hC a haC
  let br := strictDiskRepresentative B
  have hBl := (Finset.mem_filter.mp hB).1
  have hbr := strictDisk_repr_mem B (strictDisk_level_nonempty O A B r hBl)
  have hdist : strictDiskDist O br a≤r := by
    have hh := haB
    rw [strictDisk_level_eq_cluster O A B r hBl br hbr,strictDisk_mem_cluster] at hh
    exact hh.2
  have hcoord : strictDiskAffineCoord O x τ a=(⟨b,hbO⟩:O) := by
    apply Subtype.ext
    rw [strictDisk_affineCoord_val O x τ a hτ hd]
    dsimp [a]
    field_simp; ring
  refine Finset.mem_image.mpr ⟨B,hB,?_⟩
  unfold strictDiskChildResidue
  rw [←hbz,←hcoord]
  exact (strictDisk_affineCoord_residue O x τ br a hτ
    (strictDisk_child_coord_dist O A C B x τ r hC hx hB) hd).mpr (hdist.trans_lt hrs)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_child_residue_injective
#print axioms Conjectures.Erdos.P931.strictDisk_child_count_residue
#print axioms Conjectures.Erdos.P931.strictDisk_positive_direction_child
