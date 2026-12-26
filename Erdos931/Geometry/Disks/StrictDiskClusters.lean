module
public import Erdos931.Geometry.Disks.StrictDiskGaussNorm

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section
variable {K : Type*} [Field K]

def strictDiskCluster (O : ValuationSubring K) (A : Finset K)
    (x : K) (r : O.ValueGroup) : Finset K := by
  classical
  exact A.filter fun a=>strictDiskDist O x a≤r

theorem strictDisk_mem_cluster (O : ValuationSubring K) (A : Finset K)
    (x z : K) (r : O.ValueGroup) :
    z∈strictDiskCluster O A x r ↔ z∈A ∧ strictDiskDist O x z≤r := by
  classical
  simp [strictDiskCluster]

/-- Literal finite intersections with valued-field closed discs are
laminar: overlap and ordered radii imply actual containment. -/
theorem strictDisk_cluster_nested (O : ValuationSubring K) (A : Finset K)
    (x y : K) (r s : O.ValueGroup) (hrs : r≤s)
    (h : ∃ a,a∈strictDiskCluster O A x r ∧ a∈strictDiskCluster O A y s) :
    strictDiskCluster O A x r⊆strictDiskCluster O A y s := by
  obtain ⟨a,ha,hb⟩:=h
  rw [strictDisk_mem_cluster] at ha hb
  have hxy : strictDiskDist O y x≤s := by
    apply (strictDisk_dist_triangle O y a x).trans
    rw [strictDisk_dist_symm O a x]
    exact max_le hb.2 (ha.2.trans hrs)
  intro z hz
  rw [strictDisk_mem_cluster] at hz ⊢
  refine ⟨hz.1,?_⟩
  exact (strictDisk_dist_triangle O y x z).trans (max_le hxy (hz.2.trans hrs))

theorem strictDisk_cluster_laminar (O : ValuationSubring K) (A : Finset K)
    (x y : K) (r s : O.ValueGroup) :
    Disjoint (strictDiskCluster O A x r) (strictDiskCluster O A y s) ∨
      strictDiskCluster O A x r⊆strictDiskCluster O A y s ∨
      strictDiskCluster O A y s⊆strictDiskCluster O A x r := by
  classical
  by_cases h : ∃ a,a∈strictDiskCluster O A x r ∧ a∈strictDiskCluster O A y s
  · rcases le_total r s with hs|hs
    · exact Or.inr (Or.inl (strictDisk_cluster_nested O A x y r s hs h))
    · exact Or.inr (Or.inr (strictDisk_cluster_nested O A y x s r hs (by
        obtain ⟨a,ha,hb⟩:=h
        exact ⟨a,hb,ha⟩)))
  · exact Or.inl (Finset.disjoint_left.mpr (fun a ha hb=>h ⟨a,ha,hb⟩))

/-- Open subdiscs containing a finite anchor point are exactly each
residue class for the affine unit-disc coordinate (x,τ). -/
theorem strictDisk_open_direction_iff (O : ValuationSubring K)
    (x z y τ : K) (hτ : τ≠0)
    (hz : strictDiskDist O x z≤O.valuation τ)
    (hy : strictDiskDist O x y≤O.valuation τ) :
    ∃ u v : O, (u : K)=(z-x)/τ ∧ (v : K)=(y-x)/τ ∧
      (IsLocalRing.residue O u=IsLocalRing.residue O v ↔
        strictDiskDist O z y<O.valuation τ) := by
  have hτv : O.valuation τ≠0 := O.valuation.ne_zero_iff.mpr hτ
  have hm (a : K) (ha : strictDiskDist O x a≤O.valuation τ) : (a-x)/τ∈O := by
    rw [←O.valuation_le_one_iff, map_div₀, div_le_iff₀ (pos_iff_ne_zero.mpr hτv),one_mul]
    rw [strictDisk_dist_symm O x a,strictDiskDist] at ha
    exact ha
  let u : O := ⟨(z-x)/τ,hm z hz⟩
  let v : O := ⟨(y-x)/τ,hm y hy⟩
  refine ⟨u,v,rfl,rfl,?_⟩
  rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,O.valuation_lt_one_iff]
  change O.valuation ((z-x)/τ-(y-x)/τ)<1 ↔ _
  rw [←sub_div,show z-x-(y-x)=z-y by ring,map_div₀,
    div_lt_iff₀ (pos_iff_ne_zero.mpr hτv),one_mul,strictDiskDist]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_mem_cluster
#print axioms Conjectures.Erdos.P931.strictDisk_cluster_nested
#print axioms Conjectures.Erdos.P931.strictDisk_cluster_laminar
#print axioms Conjectures.Erdos.P931.strictDisk_open_direction_iff
