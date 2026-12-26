module
public import Erdos931.Geometry.Disks.StrictDiskClusters

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- A disc containing no actual anchor has the same Gauss factors
as the disc enlarged to meet the nearest anchor, and re-based there.
Consequently no extra off-skeleton branch can change any rational
map norm whose roots and poles lie in the finite anchor set. -/
theorem strictDisk_anchor_rebase (O : ValuationSubring K) (A : Finset K)
    (hA : A.Nonempty) (x : K) (r : O.ValueGroup) :
    ∃ a∈A,∃ s : O.ValueGroup,r≤s ∧
      ∀ z∈A,max r (strictDiskDist O x z)=max s (strictDiskDist O a z) := by
  classical
  by_cases h : ∃ a∈A,strictDiskDist O x a≤r
  · obtain ⟨a,ha,hax⟩:=h
    exact ⟨a,ha,r,le_rfl,fun z _=>strictDisk_rebase_factor O x a z r hax⟩
  · push Not at h
    obtain ⟨a,ha,hmin⟩:=Finset.exists_min_image A (strictDiskDist O x) hA
    let s := strictDiskDist O x a
    have hrs : r≤s := (h a ha).le
    refine ⟨a,ha,s,hrs,?_⟩
    intro z hz
    have hsz : s≤strictDiskDist O x z := hmin z hz
    rw [max_eq_right (hrs.trans hsz),←max_eq_right hsz]
    exact strictDisk_rebase_factor O x a z s le_rfl

theorem strictDisk_anchor_poly_norm (O : ValuationSubring K) (A : Finset K)
    (hA : A.Nonempty) (x : K) (r : O.ValueGroup) :
    ∃ a∈A,∃ s : O.ValueGroup,r≤s ∧
      ∀ P : K[X],(∀ z∈P.roots,z∈A)→
        strictDiskGaussPoly O x r P=strictDiskGaussPoly O a s P := by
  classical
  obtain ⟨a,ha,s,hs,he⟩:=strictDisk_anchor_rebase O A hA x r
  refine ⟨a,ha,s,hs,?_⟩
  intro P hP
  unfold strictDiskGaussPoly strictDiskGaussProd
  congr 1
  congr 1
  exact Multiset.map_congr rfl (fun z hz=>he z (hP z hz))

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_anchor_rebase
#print axioms Conjectures.Erdos.P931.strictDisk_anchor_poly_norm
