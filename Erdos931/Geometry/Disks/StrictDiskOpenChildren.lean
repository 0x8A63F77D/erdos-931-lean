module
public import Erdos931.Geometry.Disks.StrictDiskClusterChildren

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section
variable {K : Type*} [Field K]

def strictDiskOpenCluster (O : ValuationSubring K) (A : Finset K)
    (x : K) (r : O.ValueGroup) : Finset K := by
  classical
  exact A.filter fun a=>strictDiskDist O x a<r

theorem strictDisk_mem_open_cluster (O : ValuationSubring K) (A : Finset K)
    (x z : K) (r : O.ValueGroup) :
    z∈strictDiskOpenCluster O A x r ↔ z∈A ∧ strictDiskDist O x z<r := by
  classical
  simp [strictDiskOpenCluster]

/-- Every nonempty literal open cluster is a closed skeleton cluster,
since its finitely many distances have a maximum strictly below its
open radius. -/
theorem strictDisk_open_cluster_skeleton (O : ValuationSubring K) (A : Finset K)
    (x : K) (r : O.ValueGroup) (hr : 0<r) (hx : x∈A) :
    strictDiskOpenCluster O A x r∈strictDiskSkeleton O A := by
  classical
  let B := strictDiskOpenCluster O A x r
  have hxB : x∈B := (strictDisk_mem_open_cluster O A x x r).mpr ⟨hx,by
    simpa [strictDiskDist] using hr⟩
  obtain ⟨b,hb,hmax⟩:=Finset.exists_max_image B (strictDiskDist O x) ⟨x,hxB⟩
  have hb' := (strictDisk_mem_open_cluster O A x b r).mp hb
  have he : B=strictDiskCluster O A x (strictDiskDist O x b) := by
    ext z
    constructor
    · intro hz
      exact (strictDisk_mem_cluster O A x z _).mpr
        ⟨((strictDisk_mem_open_cluster O A x z r).mp hz).1,hmax z hz⟩
    · intro hz
      obtain ⟨hzA,hzb⟩:=(strictDisk_mem_cluster O A x z _).mp hz
      exact (strictDisk_mem_open_cluster O A x z r).mpr ⟨hzA,hzb.trans_lt hb'.2⟩
  change B∈strictDiskSkeleton O A
  rw [he]
  exact Finset.mem_image.mpr ⟨(x,b),Finset.mem_product.mpr ⟨hx,hb'.1⟩,rfl⟩

/-- If a closed disk radius is attained between anchors, its
open direction containing the center is an actual immediate child.
No abstract disk-tree partition is assumed. -/
theorem strictDisk_open_cluster_child (O : ValuationSubring K) (A : Finset K)
    (x : K) (r : O.ValueGroup) (hr : 0<r) (hx : x∈A)
    (hb : ∃ b∈A,strictDiskDist O x b=r) :
    strictDiskOpenCluster O A x r∈strictDiskChildren O A (strictDiskCluster O A x r) := by
  classical
  let B := strictDiskOpenCluster O A x r
  let C := strictDiskCluster O A x r
  have hxB : x∈B := (strictDisk_mem_open_cluster O A x x r).mpr ⟨hx,by
    simpa [strictDiskDist] using hr⟩
  have hBC : B⊂C := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨hzA,hzr⟩ := (strictDisk_mem_open_cluster O A x z r).mp hz
      exact (strictDisk_mem_cluster O A x z r).mpr ⟨hzA,hzr.le⟩
    · intro he
      obtain ⟨b,hbA,hbr⟩:=hb
      have hbC : b∈C := (strictDisk_mem_cluster O A x b r).mpr ⟨hbA,hbr.le⟩
      have hbl := ((strictDisk_mem_open_cluster O A x b r).mp (show b∈B from he.symm ▸ hbC)).2
      exact hbl.ne hbr
  apply (strictDisk_child_mem O A C B).mpr
  refine ⟨strictDisk_open_cluster_skeleton O A x r hr hx,hBC,?_⟩
  intro D hDs hBD hDC
  have hxD := (Finset.ssubset_iff_subset_ne.mp hBD).1 hxB
  obtain ⟨z,hzD,hzB⟩:=Finset.exists_of_ssubset hBD
  have hzC := (Finset.ssubset_iff_subset_ne.mp hDC).1 hzD
  have hz' := (strictDisk_mem_cluster O A x z r).mp hzC
  have hzr : strictDiskDist O x z=r := by
    apply le_antisymm hz'.2
    by_contra! h
    exact hzB ((strictDisk_mem_open_cluster O A x z r).mpr ⟨hz'.1,h⟩)
  obtain ⟨⟨y,d⟩,_,rfl⟩:=Finset.mem_image.mp hDs
  have hxd := ((strictDisk_mem_cluster O A y x _).mp hxD).2
  have hzd := ((strictDisk_mem_cluster O A y z _).mp hzD).2
  have hrd : r≤strictDiskDist O y d := by
    rw [←hzr]
    apply (strictDisk_dist_triangle O x y z).trans
    rw [strictDisk_dist_symm O x y]
    exact max_le hxd hzd
  have hCD : C⊆strictDiskCluster O A y (strictDiskDist O y d) :=
    strictDisk_cluster_nested O A x y r _ hrd ⟨x,(Finset.ssubset_iff_subset_ne.mp hBC).1 hxB,hxD⟩
  exact (Finset.ssubset_iff_subset_ne.mp hDC).2 (Finset.Subset.antisymm
    (Finset.ssubset_iff_subset_ne.mp hDC).1 hCD)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_mem_open_cluster
#print axioms Conjectures.Erdos.P931.strictDisk_open_cluster_skeleton
#print axioms Conjectures.Erdos.P931.strictDisk_open_cluster_child
