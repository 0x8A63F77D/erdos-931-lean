module
public import Erdos931.Geometry.Disks.StrictDiskLevelTree
public import Erdos931.Geometry.Disks.StrictDiskActualHarmonic

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- At any pair of ordered levels, including artificial subdivision
levels, actual root multiplicity is partitioned among child vertices. -/
theorem strictDisk_level_child_count (O : ValuationSubring K) (A C : Finset K)
    (r s : O.ValueGroup) (hrs : r≤s) (hC : C∈strictDiskLevel O A s)
    (R : Multiset K) :
    (∑ B∈strictDiskLevelChildren O A C r,strictDiskAnchorCount R B)=strictDiskAnchorCount R C := by
  classical
  let S := strictDiskLevelChildren O A C r
  have hind (a : K) : (∑ B∈S,if a∈B then (1:ℕ) else 0)=(if a∈C then 1 else 0) := by
    by_cases ha : a∈C
    · obtain ⟨B,hB,hab⟩:=strictDisk_level_children_cover O A C r s hrs hC a ha
      rw [ite_eq_left ha]
      rw [Finset.sum_eq_single B]
      · rw [ite_eq_left hab]
      · intro D hD hne
        have hd := strictDisk_level_children_disjoint O A C D B r hD hB hne
        have hn : a∉D := fun had=>Finset.disjoint_left.mp hd had hab
        rw [ite_eq_right hn]
      · exact fun hn=>False.elim (hn hB)
    · rw [ite_eq_right ha]
      apply Finset.sum_eq_zero
      intro B hB
      have hBC : B⊆C := (Finset.mem_filter.mp hB).2
      have hn : a∉B := fun hab=>ha (hBC hab)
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

theorem strictDisk_level_slope_harmonic (O : ValuationSubring K)
    (A C : Finset K) (r s : O.ValueGroup) (hrs : r≤s)
    (hC : C∈strictDiskLevel O A s) (P Q : K[X]) :
    (∑ B∈strictDiskLevelChildren O A C r,strictDiskClusterSlope P Q B)=
      strictDiskClusterSlope P Q C := by
  unfold strictDiskClusterSlope
  rw [Finset.sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum,
    strictDisk_level_child_count O A C r s hrs hC P.roots,
    strictDisk_level_child_count O A C r s hrs hC Q.roots]

def strictDiskParentAt (O : ValuationSubring K) (A : Finset K)
    (s : O.ValueGroup) (B : Finset K) : Finset K := by
  classical
  exact if h : B.Nonempty then strictDiskCluster O A h.choose s else ∅

theorem strictDisk_parentAt (O : ValuationSubring K) (A B : Finset K)
    (r s : O.ValueGroup) (hrs : r≤s) (hB : B∈strictDiskLevel O A r) :
    strictDiskParentAt O A s B∈strictDiskLevel O A s ∧ B⊆strictDiskParentAt O A s B := by
  classical
  have hn := strictDisk_level_nonempty O A B r hB
  have hb := hn.choose_spec
  have ha := strictDisk_level_subset O A B r hB hb
  unfold strictDiskParentAt
  rw [dite_eq_left hn]
  refine ⟨Finset.mem_image.mpr ⟨_,ha,rfl⟩,?_⟩
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hB
  exact strictDisk_cluster_nested O A x hn.choose r s hrs ⟨hn.choose,hb,
    (strictDisk_mem_cluster O A hn.choose hn.choose s).mpr ⟨ha,by simp [strictDiskDist,zero_le]⟩⟩

theorem strictDisk_parentAt_eq_iff (O : ValuationSubring K) (A B C : Finset K)
    (r s : O.ValueGroup) (hrs : r≤s)
    (hB : B∈strictDiskLevel O A r) (hC : C∈strictDiskLevel O A s) :
    strictDiskParentAt O A s B=C ↔ B⊆C := by
  obtain ⟨hp,hBp⟩:=strictDisk_parentAt O A B r s hrs hB
  constructor
  · intro he
    exact he ▸ hBp
  · intro hBC
    obtain ⟨a,ha⟩:=strictDisk_level_nonempty O A B r hB
    by_contra h
    exact Finset.disjoint_left.mp (strictDisk_level_disjoint O A _ C s hp hC h) (hBp ha) (hBC ha)

/-- Weighted sum of child radial slopes equals weighted parent sum
for every integer vertex weight. This is the precise one-layer
telescoping identity used with the positive-norm indicator to
conserve map degree. -/
theorem strictDisk_level_weighted_flow (O : ValuationSubring K) (A : Finset K)
    (r s : O.ValueGroup) (hrs : r≤s) (P Q : K[X]) (w : Finset K→ℤ) :
    (∑ B∈strictDiskLevel O A r,w (strictDiskParentAt O A s B)*strictDiskClusterSlope P Q B)=
      ∑ C∈strictDiskLevel O A s,w C*strictDiskClusterSlope P Q C := by
  classical
  let p := strictDiskParentAt O A s
  have hp : ∀ B∈strictDiskLevel O A r,p B∈strictDiskLevel O A s :=
    fun B hB=>(strictDisk_parentAt O A B r s hrs hB).1
  rw [←Finset.sum_fiberwise_of_maps_to hp]
  apply Finset.sum_congr rfl
  intro C hC
  have he : ((strictDiskLevel O A r).filter (fun B=>p B=C))=
       strictDiskLevelChildren O A C r := by
    ext B
    simp only [Finset.mem_filter,strictDiskLevelChildren]
    constructor
    · rintro ⟨hB,hBC⟩
      exact ⟨hB,(strictDisk_parentAt_eq_iff O A B C r s hrs hB hC).mp hBC⟩
    · rintro ⟨hB,hBC⟩
      exact ⟨hB,(strictDisk_parentAt_eq_iff O A B C r s hrs hB hC).mpr hBC⟩
  calc
    _ = ∑ B∈(strictDiskLevel O A r).filter (fun B=>p B=C),w C*strictDiskClusterSlope P Q B := by
      apply Finset.sum_congr rfl
      intro B hB
      change w (p B)*strictDiskClusterSlope P Q B=_ 
      rw [(Finset.mem_filter.mp hB).2]
    _ = _ := by rw [he,←Finset.mul_sum,strictDisk_level_slope_harmonic O A C r s hrs hC P Q]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_level_child_count
#print axioms Conjectures.Erdos.P931.strictDisk_level_slope_harmonic
#print axioms Conjectures.Erdos.P931.strictDisk_parentAt
#print axioms Conjectures.Erdos.P931.strictDisk_parentAt_eq_iff
#print axioms Conjectures.Erdos.P931.strictDisk_level_weighted_flow
