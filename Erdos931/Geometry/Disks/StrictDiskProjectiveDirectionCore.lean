module
public import Erdos931.Geometry.Disks.StrictDiskSeparableBudget
public import Erdos931.Geometry.Disks.StrictDiskProjectiveChart
public import Erdos931.Geometry.Projective.ProjectiveTransportSets

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

/-- Pull a genuine separable marked fiber through an injective directional
chart, charging all removed directions and poles only once. -/
theorem strictDisk_direction_transfer (F : InfinityPoleMap K) (hw : F.W≠0)
    (S : Finset K) (E : Finset (Point K)) (b : ℕ) (hb : E.card≤b)
    (j : K ↪ Point K) (base : Point K) (hbase : base∈E)
    (hnot : ∀ a:K,j a≠base) (hpole : ∀ a∈F.poles,j a∈E)
    (hs : 2≤S.card) :
    ∃ A B : Finset K, B⊆A ∧ (∀ a∈A, j a∉E ∧ a∈F.marks S) ∧
      (∀ a∈B,∃ c∈S,rootMultiplicity a (F.fiberPoly c)=1) ∧
      (S.card-1)*F.M+2≤A.card+b ∧ (S.card-2)*F.M+4≤B.card+2*b := by
  let T := (F.marks S).filter (fun a=>j a∈E)
  let P := (insert base (F.poles.map j))
  have hP : P⊆E := by
    intro a ha
    obtain h | h := Finset.mem_insert.mp ha
    · exact h ▸ hbase
    · obtain ⟨z,hz,rfl⟩:=Finset.mem_map.mp h
      exact hpole z hz
  have hT : T.map j⊆E := by
    intro a ha
    obtain ⟨z,hz,rfl⟩:=Finset.mem_map.mp ha
    exact (Finset.mem_filter.mp hz).2
  have hdis : Disjoint (T.map j) P := by
    apply Finset.disjoint_left.mpr
    intro a ha hp
    obtain ⟨z,hz,rfl⟩:=Finset.mem_map.mp ha
    obtain h | h := Finset.mem_insert.mp hp
    · exact hnot z h
    · obtain ⟨w,hw,he⟩:=Finset.mem_map.mp h
      have heq:=j.injective he
      exact (Finset.disjoint_left.mp (F.marks_disjoint_poles S)) (Finset.mem_filter.mp hz).1 (heq ▸ hw)
  have hcard : T.card+F.b≤b := by
    have h := Finset.card_le_card (show T.map j∪P⊆E from Finset.union_subset hT hP)
    rw [Finset.card_union_of_disjoint hdis,Finset.card_map] at h
    have hbnot : base∉F.poles.map j := by
      intro hm
      obtain ⟨w,_,he⟩:=Finset.mem_map.mp hm
      exact hnot w he
    have hc : P.card=F.b := by
      dsimp only [P]
      rw [Finset.card_insert_of_notMem hbnot,Finset.card_map]
      rfl
    rw [hc] at h
    omega
  let A := F.strictDiskDirections S T
  let B := F.strictDiskSimpleDirections S T
  refine ⟨A,B, Finset.sdiff_subset,?_,?_, F.strictDisk_direction_card hw S T b hcard (by omega),
      F.strictDisk_simpleDirection_card hw S T b hcard hs⟩
  · intro a ha
    obtain ⟨ha,hn⟩:=Finset.mem_sdiff.mp ha
    exact ⟨fun h=>hn (Finset.mem_filter.mpr ⟨ha,h⟩),ha⟩
  · exact F.strictDisk_simpleDirection_isSimple hw S T

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_direction_transfer
