module
public import Erdos931.Geometry.Disks.P931StrictDiskPoleAdapter

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder

/-- Exactly the original numerator, denominator and marked-fiber
root sets; no auxiliary hypothetical values are used as anchors. -/
def strictDiskOriginalAnchors (O : ValuationSubring ℂ) (F G : InfinityPoleMap ℂ)
    (S T : Finset O) : Finset ℂ :=
  F.map.num.roots.toFinset ∪ F.map.denom.roots.toFinset ∪
    G.map.num.roots.toFinset ∪ G.map.denom.roots.toFinset ∪
      F.marks (strictDiskLabelSet O S) ∪ G.marks (strictDiskLabelSet O T)

theorem strictDisk_originalAnchors_contains (O : ValuationSubring ℂ)
    (F G : InfinityPoleMap ℂ) (S T : Finset O) :
    let A := strictDiskOriginalAnchors O F G S T
    (∀ a∈F.map.num.roots,a∈A) ∧ (∀ a∈F.map.denom.roots,a∈A) ∧
    (∀ a∈G.map.num.roots,a∈A) ∧ (∀ a∈G.map.denom.roots,a∈A) ∧
    (∀ i∈S,∀ a∈(F.fiberPoly (i:ℂ)).roots,a∈A) ∧
    (∀ i∈T,∀ a∈(G.fiberPoly (i:ℂ)).roots,a∈A) := by
  classical
  dsimp only
  unfold strictDiskOriginalAnchors
  constructor
  · intro a ha; simp [ha]
  constructor
  · intro a ha; simp [ha]
  constructor
  · intro a ha; simp [ha]
  constructor
  · intro a ha; simp [ha]
  constructor
  · intro i hi a ha
    have h : a∈F.marks (strictDiskLabelSet O S) :=
      Finset.mem_biUnion.mpr ⟨(i:ℂ),Finset.mem_image.mpr ⟨i,hi,rfl⟩,Multiset.mem_toFinset.mpr ha⟩
    simp [h]
  · intro i hi a ha
    have h : a∈G.marks (strictDiskLabelSet O T) :=
      Finset.mem_biUnion.mpr ⟨(i:ℂ),Finset.mem_image.mpr ⟨i,hi,rfl⟩,Multiset.mem_toFinset.mpr ha⟩
    simp [h]

theorem strictDisk_originalAnchors_nonempty (O : ValuationSubring ℂ)
    (F G : InfinityPoleMap ℂ) (S T : Finset O) :
    (strictDiskOriginalAnchors O F G S T).Nonempty := by
  have hs : F.map.num.Splits := IsAlgClosed.splits _
  have hm : 0<F.map.num.natDegree := F.M_pos
  have hd := hs.natDegree_eq_card_roots
  have hroots : 0<F.map.num.roots.card := by omega
  obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp hroots
  exact ⟨a,(strictDisk_originalAnchors_contains O F G S T).1 a ha⟩

theorem strictDisk_map_num_nonzero (F : InfinityPoleMap ℂ) : F.map.num≠0 := by
  intro h
  have he := F.degree_lt
  rw [h,natDegree_zero] at he
  omega

/-- The original exceptional mark budget is counted once, disjoint
from the actual finite common poles, with infinity contributing one. -/
theorem StrictInteriorGeometry.disk_exclusive_card (F G : InfinityPoleMap ℂ) (k l : ℕ)
    (h : StrictInteriorGeometry F G k l) (O : ValuationSubring ℂ) :
    (((F.marks (strictDiskLabelSet O (strictDiskCenteredLabels O k))) \ (G.marks (strictDiskLabelSet O (strictDiskCenteredLabels O l)))) ∪
      ((G.marks (strictDiskLabelSet O (strictDiskCenteredLabels O l))) \ (F.marks (strictDiskLabelSet O (strictDiskCenteredLabels O k))))).card+F.b≤2 := by
  classical
  let S := strictDiskLabelSet O (strictDiskCenteredLabels O k)
  let T := strictDiskLabelSet O (strictDiskCenteredLabels O l)
  let E := (F.marks S \ G.marks T) ∪ (G.marks T \ F.marks S)
  have he := h.disk_exceptional F G k l O
  change F.poles∪E⊆{0} at he
  have hcard : (F.poles∪E).card≤1 := by simpa using Finset.card_le_card he
  have hdis : Disjoint F.poles E := by
    rw [Finset.disjoint_left]
    intro x hx hxe
    rcases Finset.mem_union.mp hxe with hF|hG
    · exact Finset.disjoint_left.mp (F.marks_disjoint_poles S) (Finset.mem_sdiff.mp hF).1 hx
    · exact Finset.disjoint_left.mp (G.marks_disjoint_poles T) (Finset.mem_sdiff.mp hG).1 (h.samePoles ▸ hx)
  rw [Finset.card_union_of_disjoint hdis] at hcard
  change E.card+F.b≤2
  unfold InfinityPoleMap.b
  omega

/-- A child cluster avoiding the one exceptional anchor has literal
shared original marked points in the actual centered labels. -/
theorem StrictInteriorGeometry.disk_child_shared (F G : InfinityPoleMap ℂ) (k l : ℕ)
    (h : StrictInteriorGeometry F G k l) (O : ValuationSubring ℂ) (B : Finset ℂ)
    (hB : 0∉B) :
    B∩F.marks (strictDiskLabelSet O (strictDiskCenteredLabels O k))=
      B∩G.marks (strictDiskLabelSet O (strictDiskCenteredLabels O l)) := by
  classical
  rw [strictDisk_centeredLabel_set O k,strictDisk_centeredLabel_set O l]
  ext a
  rw [Finset.mem_inter,Finset.mem_inter]
  constructor
  · rintro ⟨ha,hF⟩
    have hn : a≠0 := fun he=>hB (he ▸ ha)
    exact ⟨ha,(h.outsideZero a hn).mp hF⟩
  · rintro ⟨ha,hG⟩
    have hn : a≠0 := fun he=>hB (he ▸ ha)
    exact ⟨ha,(h.outsideZero a hn).mpr hG⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictDisk_originalAnchors_contains
#print axioms P931.UpstreamCurve.strictDisk_originalAnchors_nonempty
#print axioms P931.UpstreamCurve.StrictInteriorGeometry.disk_exclusive_card
#print axioms P931.UpstreamCurve.StrictInteriorGeometry.disk_child_shared
