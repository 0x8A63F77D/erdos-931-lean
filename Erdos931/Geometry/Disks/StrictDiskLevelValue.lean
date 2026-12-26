module
public import Erdos931.Geometry.Disks.StrictDiskLevelHarmonic

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def strictDiskLevelValue (O : ValuationSubring K) (r : O.ValueGroup)
    (B : Finset K) (P Q : K[X]) : O.ValueGroup := by
  classical
  exact if h : B.Nonempty then strictDiskGaussRat O h.choose r P Q else 1

/-- The level value is independent of the chosen anchor center. -/
theorem strictDisk_levelValue_center (O : ValuationSubring K) (A B : Finset K)
    (r : O.ValueGroup) (hB : B∈strictDiskLevel O A r) (a : K) (ha : a∈B)
    (P Q : K[X]) :
    strictDiskLevelValue O r B P Q=strictDiskGaussRat O a r P Q := by
  classical
  have hne := strictDisk_level_nonempty O A B r hB
  unfold strictDiskLevelValue
  rw [dite_eq_left hne]
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hB
  have hxa := ((strictDisk_mem_cluster O A x a r).mp ha).2
  have hxb := ((strictDisk_mem_cluster O A x hne.choose r).mp hne.choose_spec).2
  have hba : strictDiskDist O hne.choose a≤r := by
    apply (strictDisk_dist_triangle O hne.choose x a).trans
    rw [strictDisk_dist_symm O hne.choose x]
    exact max_le hxb hxa
  unfold strictDiskGaussRat
  rw [strictDisk_gaussPoly_rebase O _ _ r hba P,strictDisk_gaussPoly_rebase O _ _ r hba Q]

/-- Actual neighboring level values are related by the radius ratio
raised to the signed root multiplicity in the lower cluster, if the
global level list has no omitted anchor distance between them. -/
theorem strictDisk_levelValue_edge (O : ValuationSubring K) (A B : Finset K)
    (r s : O.ValueGroup) (hr : r≠0) (hrs : r≤s)
    (hB : B∈strictDiskLevel O A r)
    (hgap : ∀ x∈A,∀ y∈A,strictDiskDist O x y≤r ∨ s≤strictDiskDist O x y)
    (P Q : K[X]) (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A) :
    strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q=
      (s/r)^(strictDiskClusterSlope P Q B)*strictDiskLevelValue O r B P Q := by
  classical
  obtain ⟨x,hx⟩:=strictDisk_level_nonempty O A B r hB
  have hxA := strictDisk_level_subset O A B r hB hx
  obtain ⟨hp,hBp⟩:=strictDisk_parentAt O A B r s hrs hB
  rw [strictDisk_levelValue_center O A _ s hp x (hBp hx) P Q,
    strictDisk_levelValue_center O A B r hB x hx P Q,
    strictDisk_gaussRat_slope O x r s hr hrs P Q
      (fun a ha=>hgap x hxA a (hP a ha)) (fun a ha=>hgap x hxA a (hQ a ha))]
  have he : B=strictDiskCluster O A x r := by
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hB
    have hax:=((strictDisk_mem_cluster O A a x r).mp hx).2
    have hxa:=by simpa only [strictDisk_dist_symm O x a] using hax
    exact (strictDisk_cluster_nested O A a x r r le_rfl
      ⟨x,hx,(strictDisk_mem_cluster O A x x r).mpr ⟨hxA,by simp [strictDiskDist,zero_le]⟩⟩).antisymm
      (strictDisk_cluster_nested O A x a r r le_rfl
      ⟨x,(strictDisk_mem_cluster O A x x r).mpr ⟨hxA,by simp [strictDiskDist,zero_le]⟩,hx⟩)
  unfold strictDiskClusterSlope
  rw [he,strictDisk_count_cluster O A P.roots hP x r,
    strictDisk_count_cluster O A Q.roots hQ x r]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_levelValue_center
#print axioms Conjectures.Erdos.P931.strictDisk_levelValue_edge
