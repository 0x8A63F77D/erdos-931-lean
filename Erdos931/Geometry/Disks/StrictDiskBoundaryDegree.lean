module
public import Erdos931.Geometry.Disks.StrictDiskActualReduction
public import Erdos931.Geometry.Disks.StrictDiskBoundaryCounts

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Positive pole-minus-zero count of one finite boundary direction
is the actual reduced pole multiplicity, by cancellation of the
coprime normalized rational fraction. -/
theorem strictDisk_reduced_positive_slope (O : ValuationSubring K) (P Q : O[X])
    (hP : P.map (IsLocalRing.residue O)≠0)
    (hQ : Q.map (IsLocalRing.residue O)≠0)
    (z : IsLocalRing.ResidueField O) :
    let f : RatFunc (IsLocalRing.ResidueField O) :=
      algebraMap _ _ (P.map (IsLocalRing.residue O)) /
      algebraMap _ _ (Q.map (IsLocalRing.residue O))
    ((strictDiskDirectionCount O z (Q.map O.subtype).roots : ℤ) -
      strictDiskDirectionCount O z (P.map O.subtype).roots).toNat =
      rootMultiplicity z f.denom := by
  dsimp only
  let f : RatFunc (IsLocalRing.ResidueField O) :=
      algebraMap _ _ (P.map (IsLocalRing.residue O)) /
      algebraMap _ _ (Q.map (IsLocalRing.residue O))
  have hb := strictDisk_actual_ratio_balance O P Q hP hQ (IsAlgClosed.splits _) (IsAlgClosed.splits _) z
  change (rootMultiplicity z f.num:ℤ)-rootMultiplicity z f.denom=_ at hb
  change _=rootMultiplicity z f.denom
  have hf : f≠0 := div_ne_zero (RatFunc.algebraMap_ne_zero hP) (RatFunc.algebraMap_ne_zero hQ)
  have hm : rootMultiplicity z f.num=0 ∨ rootMultiplicity z f.denom=0 := by
    by_contra! h
    have hn : IsRoot f.num z := (rootMultiplicity_pos (RatFunc.num_ne_zero hf)).mp (Nat.pos_of_ne_zero h.1)
    have hd : IsRoot f.denom z := (rootMultiplicity_pos (RatFunc.denom_ne_zero f)).mp (Nat.pos_of_ne_zero h.2)
    obtain ⟨a,b,hab⟩:=RatFunc.isCoprime_num_denom f
    have he := congrArg (eval z) hab
    simp only [eval_add,eval_mul,eval_one,IsRoot.def] at *
    rw [hn,hd,mul_zero,mul_zero,add_zero] at he
    exact zero_ne_one he
  rcases hm with h|h <;> omega

/-- Conservation law at a single genuine boundary, including its
outer direction: sum of positive signed local branch slopes equals
the degree of the actual reduced rational function. -/
theorem strictDisk_boundary_degree (O : ValuationSubring K) (P Q : O[X])
    (hP : P.map (IsLocalRing.residue O)≠0)
    (hQ : Q.map (IsLocalRing.residue O)≠0)
    (S : Finset (IsLocalRing.ResidueField O))
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (P.map (IsLocalRing.residue O)) /
      algebraMap _ _ (Q.map (IsLocalRing.residue O)))
    (hnum : ∀ z∈f.num.roots,z∈S) (hden : ∀ z∈f.denom.roots,z∈S) :
    (∑ z∈S,((strictDiskDirectionCount O z (Q.map O.subtype).roots:ℤ) -
      strictDiskDirectionCount O z (P.map O.subtype).roots).toNat) +
    (∑ z∈S,((strictDiskDirectionCount O z (P.map O.subtype).roots:ℤ) -
      strictDiskDirectionCount O z (Q.map O.subtype).roots)).toNat =
      max f.num.natDegree f.denom.natDegree := by
  classical
  let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
  have he₁ : (∑ z∈S,((strictDiskDirectionCount O z (Q.map O.subtype).roots:ℤ) -
      strictDiskDirectionCount O z (P.map O.subtype).roots).toNat)=f.denom.natDegree := by
    rw [←rootMultiplicity_sum _ _ hden]
    apply Finset.sum_congr rfl
    intro z hz
    rw [hf]
    exact strictDisk_reduced_positive_slope O P Q hP hQ z
  have he₂ : (∑ z∈S,((strictDiskDirectionCount O z (P.map O.subtype).roots:ℤ) -
      strictDiskDirectionCount O z (Q.map O.subtype).roots))=
      (f.num.natDegree:ℤ)-f.denom.natDegree := by
    calc
      _ = ∑ z∈S,((rootMultiplicity z f.num:ℤ)-rootMultiplicity z f.denom) := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [hf]
        exact (strictDisk_actual_ratio_balance O P Q hP hQ (IsAlgClosed.splits _) (IsAlgClosed.splits _) z).symm
      _ = _ := by
        rw [Finset.sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum,
          rootMultiplicity_sum _ _ hnum,rootMultiplicity_sum _ _ hden]
  rw [he₁,he₂]
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_reduced_positive_slope
#print axioms Conjectures.Erdos.P931.strictDisk_boundary_degree
