module
public import Erdos931.Geometry.Disks.StrictDiskNormalizePair

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K : Type*} [Field K]

def strictDiskInDirection (O : ValuationSubring K)
    (z : IsLocalRing.ResidueField O) (a : K) : Prop :=
  ∃ ha : a∈O,IsLocalRing.residue O (⟨a,ha⟩:O)=z

theorem strictDisk_direction_indicator (O : ValuationSubring K)
    (z : IsLocalRing.ResidueField O) (a : K) : strictDiskRootIndicator O z a=
      (if strictDiskInDirection O z a then 1 else 0) := by
  classical
  by_cases ha : a∈O
  · unfold strictDiskRootIndicator
    rw [dite_eq_left ha]
    have he : strictDiskInDirection O z a ↔ IsLocalRing.residue O (⟨a,ha⟩:O)=z := by
      constructor
      · rintro ⟨_,hh⟩
        exact hh
      · exact fun hh=>⟨ha,hh⟩
    rw [he]
  · unfold strictDiskRootIndicator
    rw [dite_eq_right ha]
    have he : ¬strictDiskInDirection O z a := fun ⟨hh,_⟩=>ha hh
    rw [ite_eq_right he]

theorem strictDisk_direction_count_filter (O : ValuationSubring K)
    (z : IsLocalRing.ResidueField O) (R : Multiset K) :
    strictDiskDirectionCount O z R=
      (R.filter (strictDiskInDirection O z)).card := by
  classical
  induction R using Multiset.induction_on with
  | empty => simp [strictDiskDirectionCount]
  | cons a R ih =>
    simp only [strictDiskDirectionCount,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    rw [ih,strictDisk_direction_indicator,Multiset.filter_cons,Multiset.card_add]
    split_ifs <;> simp

theorem strictDisk_direction_positive (O : ValuationSubring K)
    (z : IsLocalRing.ResidueField O) (R : Multiset K)
    (h : 0<strictDiskDirectionCount O z R) :
    ∃ a∈R,strictDiskInDirection O z a := by
  classical
  rw [strictDisk_direction_count_filter] at h
  obtain ⟨a,ha⟩:=Multiset.card_pos_iff_exists_mem.mp h
  exact ⟨a,(Multiset.mem_filter.mp ha).1,(Multiset.mem_filter.mp ha).2⟩

variable [IsAlgClosed K]
/-- A genuine high-norm disk has at least one original root for every
distinct integral label in a direction which contains any such root.
In a no-actual-pole direction these roots are distinct. If all shared
roots in that direction are required to lie in a late singleton fiber
R, the cardinality of the early labels is bounded by the actual late
fiber mass. -/
theorem strictDisk_high_direction_mass (O : ValuationSubring K)
    (P Q : O[X]) (hP : P.map (IsLocalRing.residue O)≠0)
    (hQ : Q.map (IsLocalRing.residue O)=0) (hq0 : Q.map O.subtype≠0)
    (z : IsLocalRing.ResidueField O) (i : O)
    (hroot : 0<strictDiskDirectionCount O z ((P-C i*Q).map O.subtype).roots)
    (hpole : strictDiskDirectionCount O z (Q.map O.subtype).roots=0)
    (I : Finset O) (R : Multiset K)
    (hshared : ∀ j∈I,∀ a∈((P-C j*Q).map O.subtype).roots,
      strictDiskInDirection O z a→a∈R) :
    I.card≤strictDiskDirectionCount O z R := by
  classical
  have hx (j : O) : ∃ a∈((P-C j*Q).map O.subtype).roots,strictDiskInDirection O z a :=
    strictDisk_direction_positive O z _ (strictDisk_high_norm_all_labels O P Q hP hQ i z hroot j)
  choose a ha hz using hx
  have hq (j : O) : eval (a j) (Q.map O.subtype)≠0 := by
    intro he
    have hmem : a j∈(Q.map O.subtype).roots := (mem_roots hq0).mpr he
    have hmf : a j∈(Q.map O.subtype).roots.filter (strictDiskInDirection O z) :=
      Multiset.mem_filter.mpr ⟨hmem,hz j⟩
    rw [strictDisk_direction_count_filter,Multiset.card_eq_zero] at hpole
    rw [hpole] at hmf
    exact Multiset.notMem_zero _ hmf
  have hEq (j : O) : eval (a j) (P.map O.subtype)=
      (j:K)*eval (a j) (Q.map O.subtype) := by
    have he := isRoot_of_mem_roots (ha j)
    unfold IsRoot at he
    simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,eval_sub,eval_mul,eval_C] at he
    exact sub_eq_zero.mp he
  have hInj : Function.Injective a := by
    intro j k hjk
    have he := hEq j
    rw [hjk,hEq k] at he
    exact Subtype.ext ((mul_right_cancel₀ (hq k) he).symm)
  have hsub : I.image a⊆(R.filter (strictDiskInDirection O z)).toFinset := by
    intro b hb
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hb
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
      ⟨hshared j hj (a j) (ha j) (hz j),hz j⟩)
  rw [strictDisk_direction_count_filter,←Finset.card_image_of_injective I hInj]
  exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_direction_indicator
#print axioms Conjectures.Erdos.P931.strictDisk_direction_count_filter
#print axioms Conjectures.Erdos.P931.strictDisk_direction_positive
#print axioms Conjectures.Erdos.P931.strictDisk_high_direction_mass
