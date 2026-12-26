module
public import Erdos931.Geometry.Disks.StrictDiskClusters

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section
variable {K : Type*} [Field K]

/-- Every nonempty actual cluster has an anchor as center and a radius
given by an actual pair distance; there are only finitely many such
clusters. Radius-zero leaves are permitted in this skeleton; value
thresholds are inserted on edges separately. -/
theorem strictDisk_cluster_pair_radius (O : ValuationSubring K) (A : Finset K)
    (x : K) (r : O.ValueGroup) (h : (strictDiskCluster O A x r).Nonempty) :
    ∃ a∈A,∃ b∈A,strictDiskCluster O A x r =
      strictDiskCluster O A a (strictDiskDist O a b) := by
  classical
  obtain ⟨a,ha⟩:=h
  have ha' := (strictDisk_mem_cluster O A x a r).mp ha
  obtain ⟨b,hb,hmax⟩:=Finset.exists_max_image (strictDiskCluster O A x r)
    (strictDiskDist O a) ⟨a,ha⟩
  have hb' := (strictDisk_mem_cluster O A x b r).mp hb
  have hab : strictDiskDist O a b≤r := by
    apply (strictDisk_dist_triangle O a x b).trans
    rw [strictDisk_dist_symm O a x]
    exact max_le ha'.2 hb'.2
  refine ⟨a,ha'.1,b,hb'.1,?_⟩
  ext z
  rw [strictDisk_mem_cluster]
  constructor
  · intro hz
    exact (strictDisk_mem_cluster O A a z _).mpr
      ⟨hz.1,hmax z ((strictDisk_mem_cluster O A x z r).mpr hz)⟩
  · intro hz
    have h := (strictDisk_mem_cluster O A a z _).mp hz
    exact ⟨h.1,(strictDisk_dist_triangle O x a z).trans
      (max_le ha'.2 (h.2.trans hab))⟩

def strictDiskSkeleton (O : ValuationSubring K) (A : Finset K) : Finset (Finset K) := by
  classical
  exact (A.product A).image (fun ab=>strictDiskCluster O A ab.1 (strictDiskDist O ab.1 ab.2))

theorem strictDisk_cluster_mem_skeleton (O : ValuationSubring K) (A : Finset K)
    (x : K) (r : O.ValueGroup) (h : (strictDiskCluster O A x r).Nonempty) :
    strictDiskCluster O A x r∈strictDiskSkeleton O A := by
  classical
  obtain ⟨a,ha,b,hb,he⟩:=strictDisk_cluster_pair_radius O A x r h
  exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,he.symm⟩

/-- The actual cluster skeleton contains at most the square of the
number of anchor points; infinitely many discs do not create infinitely
many branch clusters. -/
theorem strictDisk_skeleton_card (O : ValuationSubring K) (A : Finset K) :
    (strictDiskSkeleton O A).card≤A.card^2 := by
  classical
  unfold strictDiskSkeleton
  exact Finset.card_image_le.trans_eq (by simp [pow_two])

theorem strictDisk_skeleton_laminar (O : ValuationSubring K) (A : Finset K)
    (B C : Finset K) (hB : B∈strictDiskSkeleton O A) (hC : C∈strictDiskSkeleton O A) :
    Disjoint B C ∨ B⊆C ∨ C⊆B := by
  classical
  obtain ⟨⟨x,a⟩,_,rfl⟩:=Finset.mem_image.mp hB
  obtain ⟨⟨y,b⟩,_,rfl⟩:=Finset.mem_image.mp hC
  exact strictDisk_cluster_laminar O A x y _ _

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_cluster_pair_radius
#print axioms Conjectures.Erdos.P931.strictDisk_cluster_mem_skeleton
#print axioms Conjectures.Erdos.P931.strictDisk_skeleton_card
#print axioms Conjectures.Erdos.P931.strictDisk_skeleton_laminar
