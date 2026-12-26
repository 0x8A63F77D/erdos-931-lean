module
public import Erdos931.Geometry.Disks.StrictDiskClusters

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section
variable {K : Type*} [Field K]

/-- At each fixed radius the anchor set is partitioned into its
actual closed-disc clusters. A common finite radius grid can
subdivide every branch simultaneously, including irrelevant levels
as degree-two vertices. -/
def strictDiskLevel (O : ValuationSubring K) (A : Finset K)
    (r : O.ValueGroup) : Finset (Finset K) := by
  classical
  exact A.image (fun x=>strictDiskCluster O A x r)

theorem strictDisk_level_subset (O : ValuationSubring K) (A B : Finset K)
    (r : O.ValueGroup) (hB : B∈strictDiskLevel O A r) : B⊆A := by
  classical
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hB
  intro a ha
  exact ((strictDisk_mem_cluster O A x a r).mp ha).1

theorem strictDisk_level_nonempty (O : ValuationSubring K) (A B : Finset K)
    (r : O.ValueGroup) (hB : B∈strictDiskLevel O A r) : B.Nonempty := by
  classical
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hB
  exact ⟨x,(strictDisk_mem_cluster O A x x r).mpr ⟨hx,by simp [strictDiskDist,zero_le]⟩⟩

theorem strictDisk_level_cover (O : ValuationSubring K) (A : Finset K)
    (r : O.ValueGroup) (a : K) (ha : a∈A) :
    ∃ B∈strictDiskLevel O A r,a∈B := by
  classical
  exact ⟨strictDiskCluster O A a r,Finset.mem_image.mpr ⟨a,ha,rfl⟩,
    (strictDisk_mem_cluster O A a a r).mpr ⟨ha,by simp [strictDiskDist,zero_le]⟩⟩

theorem strictDisk_level_disjoint (O : ValuationSubring K) (A B C : Finset K)
    (r : O.ValueGroup) (hB : B∈strictDiskLevel O A r)
    (hC : C∈strictDiskLevel O A r) (hne : B≠C) : Disjoint B C := by
  classical
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hB
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hC
  refine Finset.disjoint_left.mpr ?_
  intro a ha hb
  have hs := strictDisk_cluster_nested O A x y r r le_rfl ⟨a,ha,hb⟩
  have ht := strictDisk_cluster_nested O A y x r r le_rfl ⟨a,hb,ha⟩
  exact hne (Finset.Subset.antisymm hs ht)

/-- Every lower-level vertex has a unique containing upper-level
vertex, directly from the actual ultrametric. -/
theorem strictDisk_level_parent (O : ValuationSubring K) (A B : Finset K)
    (r s : O.ValueGroup) (hrs : r≤s) (hB : B∈strictDiskLevel O A r) :
    ∃ C∈strictDiskLevel O A s,B⊆C ∧
      ∀ D∈strictDiskLevel O A s,B⊆D→D=C := by
  classical
  obtain ⟨a,ha⟩ := strictDisk_level_nonempty O A B r hB
  obtain ⟨C,hC,haC⟩ := strictDisk_level_cover O A s a (strictDisk_level_subset O A B r hB ha)
  have hBC : B⊆C := by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hB
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hC
    exact strictDisk_cluster_nested O A x y r s hrs ⟨a,ha,haC⟩
  refine ⟨C,hC,hBC,?_⟩
  intro D hD hBD
  by_contra hn
  exact Finset.disjoint_left.mp (strictDisk_level_disjoint O A D C s hD hC hn)
    (hBD ha) haC

def strictDiskLevelChildren (O : ValuationSubring K) (A C : Finset K)
    (r : O.ValueGroup) : Finset (Finset K) := by
  classical
  exact (strictDiskLevel O A r).filter fun B=>B⊆C

theorem strictDisk_level_children_cover (O : ValuationSubring K) (A C : Finset K)
    (r s : O.ValueGroup) (hrs : r≤s) (hC : C∈strictDiskLevel O A s) :
    ∀ a∈C,∃ B∈strictDiskLevelChildren O A C r,a∈B := by
  classical
  intro a ha
  obtain ⟨B,hB,haB⟩:=strictDisk_level_cover O A r a (strictDisk_level_subset O A C s hC ha)
  have hBC : B⊆C := by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hB
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hC
    exact strictDisk_cluster_nested O A x y r s hrs ⟨a,haB,ha⟩
  exact ⟨B,Finset.mem_filter.mpr ⟨hB,hBC⟩,haB⟩

theorem strictDisk_level_children_disjoint (O : ValuationSubring K) (A C B D : Finset K)
    (r : O.ValueGroup) (hB : B∈strictDiskLevelChildren O A C r)
    (hD : D∈strictDiskLevelChildren O A C r) (hne : B≠D) : Disjoint B D := by
  classical
  exact strictDisk_level_disjoint O A B D r (Finset.mem_filter.mp hB).1
    (Finset.mem_filter.mp hD).1 hne

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_level_subset
#print axioms Conjectures.Erdos.P931.strictDisk_level_nonempty
#print axioms Conjectures.Erdos.P931.strictDisk_level_cover
#print axioms Conjectures.Erdos.P931.strictDisk_level_disjoint
#print axioms Conjectures.Erdos.P931.strictDisk_level_parent
#print axioms Conjectures.Erdos.P931.strictDisk_level_children_cover
#print axioms Conjectures.Erdos.P931.strictDisk_level_children_disjoint
