module
public import Erdos931.Geometry.Disks.StrictDiskClusterChildren
public import Erdos931.Geometry.Disks.StrictDiskEdgeSlope

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def strictDiskAnchorCount (R : Multiset K) (B : Finset K) : ℕ := by
  classical
  exact (R.filter (fun a=>a∈B)).card

/-- Original roots counted with multiplicities are genuinely
partitioned by the immediate child clusters; no assumed degree
budget. -/
theorem strictDisk_child_count (O : ValuationSubring K) (A C : Finset K)
    (hC : C⊆A) (hc : 1<C.card) (R : Multiset K) :
    (∑ B∈strictDiskChildren O A C,strictDiskAnchorCount R B)=strictDiskAnchorCount R C := by
  classical
  let S := strictDiskChildren O A C
  have hind (a : K) : (∑ B∈S,if a∈B then (1:ℕ) else 0)=(if a∈C then 1 else 0) := by
    by_cases ha : a∈C
    · obtain ⟨B,hB,hab⟩:=strictDisk_children_cover O A C hC hc a ha
      rw [ite_eq_left ha]
      rw [Finset.sum_eq_single B]
      · rw [ite_eq_left hab]
      · intro D hD hne
        have hd := strictDisk_children_disjoint O A C D B hD hB hne
        have hn : a∉D := fun had=>Finset.disjoint_left.mp hd had hab
        rw [ite_eq_right hn]
      · exact fun hn=>False.elim (hn hB)
    · rw [ite_eq_right ha]
      apply Finset.sum_eq_zero
      intro B hB
      have hBC := ((strictDisk_child_mem O A C B).mp hB).2.1
      have hn : a∉B := fun hab=>ha ((Finset.ssubset_iff_subset_ne.mp hBC).1 hab)
      rw [ite_eq_right hn]
  change (∑ B∈S,strictDiskAnchorCount R B)=strictDiskAnchorCount R C
  induction R using Multiset.induction_on with
  | empty => simp [strictDiskAnchorCount]
  | cons a R ih =>
    have he (B : Finset K) : strictDiskAnchorCount (a::ₘ R) B=
        (if a∈B then 1 else 0)+strictDiskAnchorCount R B := by
      unfold strictDiskAnchorCount
      rw [Multiset.filter_cons,Multiset.card_add]
      split_ifs <;> simp
    simp_rw [he,Finset.sum_add_distrib,hind,ih]

/-- The actual count on a literal closed disc equals the count over
its finite anchor cluster whenever all the multiset members are
included among the anchors. -/
theorem strictDisk_count_cluster (O : ValuationSubring K) (A : Finset K)
    (R : Multiset K) (hR : ∀ a∈R,a∈A) (x : K) (r : O.ValueGroup) :
    strictDiskInnerCount O x r R =
      strictDiskAnchorCount R (strictDiskCluster O A x r) := by
  classical
  unfold strictDiskInnerCount strictDiskAnchorCount
  congr 1
  apply Multiset.filter_congr
  intro a ha
  rw [strictDisk_mem_cluster]
  simp [hR a ha]

def strictDiskClusterSlope (P Q : K[X]) (B : Finset K) : ℤ :=
  (strictDiskAnchorCount P.roots B:ℤ)-strictDiskAnchorCount Q.roots B

/-- The signed radial slopes of the actual rational function sum
harmonically at every nonsingleton skeleton cluster. The outgoing
direction to the parent has positive radial slope, directions towards
children have the negative of their radial slopes. -/
theorem strictDisk_actual_cluster_harmonic (O : ValuationSubring K)
    (A C : Finset K) (hC : C⊆A) (hc : 1<C.card) (P Q : K[X]) :
    strictDiskClusterSlope P Q C -
      (∑ B∈strictDiskChildren O A C,strictDiskClusterSlope P Q B)=0 := by
  unfold strictDiskClusterSlope
  rw [Finset.sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum,
    strictDisk_child_count O A C hC hc P.roots,
    strictDisk_child_count O A C hC hc Q.roots]
  exact sub_self _

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_child_count
#print axioms Conjectures.Erdos.P931.strictDisk_count_cluster
#print axioms Conjectures.Erdos.P931.strictDisk_actual_cluster_harmonic
