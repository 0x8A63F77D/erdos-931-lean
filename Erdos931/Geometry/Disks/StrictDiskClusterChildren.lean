module
public import Erdos931.Geometry.Disks.StrictDiskClusterParent

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section
variable {K : Type*} [Field K]

theorem strictDisk_singleton_cluster (O : ValuationSubring K) (A : Finset K)
    (x : K) (hx : x∈A) : strictDiskCluster O A x 0 = {x} := by
  classical
  ext y
  rw [strictDisk_mem_cluster,Finset.mem_singleton]
  constructor
  · intro hy
    have he : O.valuation (x-y)=0 := le_antisymm hy.2 zero_le
    exact (sub_eq_zero.mp (O.valuation.zero_iff.mp he)).symm
  · rintro rfl
    exact ⟨hx,by simp [strictDiskDist]⟩

/-- Children of a skeleton cluster are its maximal proper skeleton
subclusters. -/
def strictDiskChildren (O : ValuationSubring K) (A C : Finset K) : Finset (Finset K) := by
  classical
  exact (strictDiskSkeleton O A).filter (fun B=>B⊂C ∧
    ∀ D∈strictDiskSkeleton O A,B⊂D→¬D⊂C)

theorem strictDisk_child_mem (O : ValuationSubring K) (A C B : Finset K) :
    B∈strictDiskChildren O A C ↔ B∈strictDiskSkeleton O A ∧ B⊂C ∧
      ∀ D∈strictDiskSkeleton O A,B⊂D→¬D⊂C := by
  classical
  simp [strictDiskChildren]

/-- Every anchor in a nonsingleton actual cluster belongs to one of
its immediate children. -/
theorem strictDisk_children_cover (O : ValuationSubring K) (A C : Finset K)
    (hC : C⊆A) (hc : 1<C.card) :
    ∀ x∈C,∃ B∈strictDiskChildren O A C,x∈B := by
  classical
  intro x hx
  let U := (strictDiskSkeleton O A).filter (fun B=>B⊂C ∧ x∈B)
  have hU : U.Nonempty := by
    have hS : ({x}:Finset K)∈strictDiskSkeleton O A := by
      rw [←strictDisk_singleton_cluster O A x (hC hx)]
      apply strictDisk_cluster_mem_skeleton
      rw [strictDisk_singleton_cluster O A x (hC hx)]
      exact Finset.singleton_nonempty _
    have hSub : ({x}:Finset K)⊂C := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.singleton_subset_iff.mpr hx,?_⟩
      intro he
      rw [←he,Finset.card_singleton] at hc
      omega
    exact ⟨{x},Finset.mem_filter.mpr ⟨hS,hSub,Finset.mem_singleton_self _⟩⟩
  obtain ⟨B,hB,hmax⟩:=Finset.exists_max_image U Finset.card hU
  obtain ⟨hB',hBC,hBx⟩:=Finset.mem_filter.mp hB
  refine ⟨B,(strictDisk_child_mem O A C B).mpr ⟨hB',hBC,?_⟩,hBx⟩
  intro D hD hBD hDC
  have hDx := (Finset.ssubset_iff_subset_ne.mp hBD).1 hBx
  have hDu : D∈U := Finset.mem_filter.mpr ⟨hD,hDC,hDx⟩
  exact (Nat.not_lt_of_ge (hmax D hDu)) (Finset.card_lt_card hBD)

/-- Distinct immediate children are disjoint, by the actual valued
cluster laminarity and the defining strict maximality condition. -/
theorem strictDisk_children_disjoint (O : ValuationSubring K) (A C B D : Finset K)
    (hB : B∈strictDiskChildren O A C) (hD : D∈strictDiskChildren O A C)
    (hne : B≠D) : Disjoint B D := by
  obtain ⟨hB',hBC,hBmax⟩:=(strictDisk_child_mem O A C B).mp hB
  obtain ⟨hD',hDC,hDmax⟩:=(strictDisk_child_mem O A C D).mp hD
  rcases strictDisk_skeleton_laminar O A B D hB' hD' with hd|hd|hd
  · exact hd
  · exact False.elim (hBmax D hD' (Finset.ssubset_iff_subset_ne.mpr ⟨hd,hne⟩) hDC)
  · exact False.elim (hDmax B hB' (Finset.ssubset_iff_subset_ne.mpr ⟨hd,hne.symm⟩) hBC)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_singleton_cluster
#print axioms Conjectures.Erdos.P931.strictDisk_child_mem
#print axioms Conjectures.Erdos.P931.strictDisk_children_cover
#print axioms Conjectures.Erdos.P931.strictDisk_children_disjoint
