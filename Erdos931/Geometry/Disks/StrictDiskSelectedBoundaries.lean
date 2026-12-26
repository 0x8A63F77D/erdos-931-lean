module
public import Erdos931.Geometry.Disks.StrictDiskReducedDegreeSum

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Every genuine interior node is indexed by a lower level i and
its upper cluster at i+1. -/
def strictDiskInteriorVertices (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ) : Finset (ℕ×Finset K) := by
  classical
  exact (Finset.range (n-1)).biUnion (fun i=>
    (strictDiskLevel O A (ρ (i+1))).image (fun C=>(i,C)))

theorem strictDisk_mem_interior (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ) (i : ℕ) (C : Finset K) :
    (i,C)∈strictDiskInteriorVertices O A ρ n ↔ i<n-1 ∧ C∈strictDiskLevel O A (ρ (i+1)) := by
  classical
  unfold strictDiskInteriorVertices
  constructor
  · intro h
    obtain ⟨j,hj,hC⟩:=Finset.mem_biUnion.mp h
    obtain ⟨B,hB,hEq⟩:=Finset.mem_image.mp hC
    cases hEq
    exact ⟨Finset.mem_range.mp hj,hB⟩
  · rintro ⟨hi,hC⟩
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,Finset.mem_image.mpr ⟨C,hC,rfl⟩⟩

def strictDiskVertexDegree (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (P Q : K[X]) (v : ℕ×Finset K) : ℕ :=
  strictDiskBoundaryDegreeAt O A v.2 (ρ v.1) (ρ (v.1+1)) P Q

def strictDiskSelected (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n p : ℕ) (P Q : K[X]) : Finset (ℕ×Finset K) := by
  classical
  exact (strictDiskInteriorVertices O A ρ n).filter (fun v=>¬p∣strictDiskVertexDegree O A ρ P Q v)

/-- Selected nodes are genuine unit-norm boundaries of positive
degree, with degree prime to p. -/
theorem strictDisk_selected_facts (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n p : ℕ) (P Q : K[X])
    (i : ℕ) (C : Finset K) (h : (i,C)∈strictDiskSelected O A ρ n p P Q) :
    i<n-1 ∧ C∈strictDiskLevel O A (ρ (i+1)) ∧
    strictDiskLevelValue O (ρ (i+1)) C P Q=1 ∧
    0<strictDiskVertexDegree O A ρ P Q (i,C) ∧
    ¬p∣strictDiskVertexDegree O A ρ P Q (i,C) := by
  classical
  obtain ⟨hv,hp⟩:=Finset.mem_filter.mp h
  obtain ⟨hi,hC⟩:=(strictDisk_mem_interior O A ρ n i C).mp hv
  have hpos : 0<strictDiskVertexDegree O A ρ P Q (i,C) := by
    by_contra! hz
    have hz' : strictDiskVertexDegree O A ρ P Q (i,C)=0 := by omega
    exact hp (hz' ▸ dvd_zero _)
  have hunit : strictDiskLevelValue O (ρ (i+1)) C P Q=1 := by
    by_contra h'
    have hz : strictDiskVertexDegree O A ρ P Q (i,C)=0 := by
      unfold strictDiskVertexDegree strictDiskBoundaryDegreeAt
      simp [h']
    exact hpos.ne' hz
  exact ⟨hi,hC,hunit,hpos,hp⟩

/-- Reindex the global boundary degree sum over literal finite
vertex pairs. -/
theorem strictDisk_interior_degree_sum (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ) (P Q : K[X]) :
    (∑ v∈strictDiskInteriorVertices O A ρ n,strictDiskVertexDegree O A ρ P Q v)=
      ∑ i∈Finset.range (n-1),∑ C∈strictDiskLevel O A (ρ (i+1)),
        strictDiskBoundaryDegreeAt O A C (ρ i) (ρ (i+1)) P Q := by
  classical
  unfold strictDiskInteriorVertices
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_image (fun a _ b _ h=>congrArg Prod.snd h)]
    rfl
  · intro i hi j hj hne
    refine Finset.disjoint_left.mpr ?_
    intro v hv hv'
    obtain ⟨C,hC,hvEq⟩:=Finset.mem_image.mp hv
    obtain ⟨B,hB,hvEq'⟩:=Finset.mem_image.mp hv'
    exact hne (congrArg Prod.fst (hvEq.trans hvEq'.symm))

/-- The genuine degree sum implies the exact congruence needed by
the charge theorem after retaining precisely p-prime boundary
degrees. No divisibility statement is assumed for the retained
nodes. -/
theorem strictDisk_selected_degree_mod (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n p : ℕ) (P Q : K[X])
    (hsum : (∑ i∈Finset.range (n-1),∑ C∈strictDiskLevel O A (ρ (i+1)),
      strictDiskBoundaryDegreeAt O A C (ρ i) (ρ (i+1)) P Q)=P.natDegree) :
    ∃ q : ℕ,P.natDegree=(∑ v∈strictDiskSelected O A ρ n p P Q,
      strictDiskVertexDegree O A ρ P Q v)+p*q := by
  classical
  let S := strictDiskInteriorVertices O A ρ n
  let d := strictDiskVertexDegree O A ρ P Q
  let B := strictDiskSelected O A ρ n p P Q
  have hsub : B⊆S := Finset.filter_subset _ _
  have hu : (S\B)∪B=S := Finset.sdiff_union_of_subset hsub
  have hd : Disjoint (S\B) B := Finset.disjoint_sdiff.symm
  have hsum' := (strictDisk_interior_degree_sum O A ρ n P Q).trans hsum
  change (∑ v∈S,d v)=P.natDegree at hsum'
  have hp : p∣∑ v∈S\B,d v := by
    apply Finset.dvd_sum
    intro v hv
    by_contra h
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1,h⟩)
  obtain ⟨q,hq⟩:=hp
  rw [←hu,Finset.sum_union hd,hq] at hsum'
  exact ⟨q,by rw [←hsum',add_comm]⟩

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_mem_interior
#print axioms Conjectures.Erdos.P931.strictDisk_selected_facts
#print axioms Conjectures.Erdos.P931.strictDisk_interior_degree_sum
#print axioms Conjectures.Erdos.P931.strictDisk_selected_degree_mod
