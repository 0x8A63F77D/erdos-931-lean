module
public import Erdos931.Geometry.Disks.StrictDiskClusterSkeleton

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section
variable {K : Type*} [Field K]

/-- In the actual finite laminar skeleton, each nonempty cluster with
a strict ancestor has a unique immediate parent. Moreover that parent
is contained in every strict ancestor. -/
theorem strictDisk_cluster_parent (O : ValuationSubring K) (A B : Finset K)
    (_hB : B∈strictDiskSkeleton O A) (hne : B.Nonempty)
    (hup : ∃ C∈strictDiskSkeleton O A,B⊂C) :
    ∃ C∈strictDiskSkeleton O A,B⊂C ∧
      ∀ D∈strictDiskSkeleton O A,B⊂D→C⊆D := by
  classical
  let U := (strictDiskSkeleton O A).filter fun C=>B⊂C
  have hu : U.Nonempty := by
    obtain ⟨C,hC,hBC⟩:=hup
    exact ⟨C,Finset.mem_filter.mpr ⟨hC,hBC⟩⟩
  obtain ⟨C,hC,hmin⟩:=Finset.exists_min_image U Finset.card hu
  obtain ⟨hC',hBC⟩:=Finset.mem_filter.mp hC
  refine ⟨C,hC',hBC,?_⟩
  intro D hD hBD
  have hDu : D∈U := Finset.mem_filter.mpr ⟨hD,hBD⟩
  have hcard := hmin D hDu
  rcases strictDisk_skeleton_laminar O A C D hC' hD with hd|hc|hd
  · obtain ⟨a,ha⟩:=hne
    exact False.elim ((Finset.disjoint_left.mp hd) ((Finset.ssubset_iff_subset_ne.mp hBC).1 ha)
      ((Finset.ssubset_iff_subset_ne.mp hBD).1 ha))
  · exact hc
  · have he : D=C := Finset.eq_of_subset_of_card_le hd hcard
    simpa only [he] using (Finset.Subset.refl C)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_cluster_parent
