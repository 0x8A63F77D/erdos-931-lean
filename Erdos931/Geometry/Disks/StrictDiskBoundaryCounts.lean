module
public import Erdos931.Geometry.Disks.StrictDiskNormalizePair
public import Erdos931.Geometry.Disks.StrictDiskInseparable

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Genuine fiber polynomial is the normalized numerator of F-c. -/
theorem InfinityPoleMap.strictDisk_sub_num_denom (F : InfinityPoleMap K) (c : K):
    (F.map-RatFunc.C c).num=F.fiberPoly c ∧ (F.map-RatFunc.C c).denom=F.map.denom := by
  obtain ⟨u,v,huv⟩ := RatFunc.isCoprime_num_denom F.map
  have hc : IsCoprime (F.fiberPoly c) F.map.denom := by
    refine ⟨u,v+u*C c,?_⟩
    unfold InfinityPoleMap.fiberPoly
    linear_combination huv
  have he : algebraMap K[X] (RatFunc K) (F.fiberPoly c) /
      algebraMap K[X] (RatFunc K) F.map.denom=F.map-RatFunc.C c := by
    unfold InfinityPoleMap.fiberPoly
    rw [map_sub,map_mul,RatFunc.algebraMap_C,sub_div,RatFunc.num_div_denom,
      mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero F.map.denom_ne_zero)]
  rw [←he]
  exact strictDisk_normalized_div _ _ (RatFunc.monic_denom _) hc

variable [IsAlgClosed K]

/-- At a normalized boundary, every finite direction containing no
actual pole has exact root transfer from the reduced map to each
integral label of the original.  Cancellation of the normalized
fraction is handled by the actual root multiplicity balance. -/
theorem strictDisk_boundary_count (O : ValuationSubring K)
    (P Q : O[X]) (i : O) (z : IsLocalRing.ResidueField O)
    (F : InfinityPoleMap (IsLocalRing.ResidueField O))
    (hf : F.map=algebraMap _ _ (P.map (IsLocalRing.residue O)) /
      algebraMap _ _ (Q.map (IsLocalRing.residue O)))
    (hP : (P-C i*Q).map (IsLocalRing.residue O)≠0)
    (hQ : Q.map (IsLocalRing.residue O)≠0)
    (hpole : strictDiskDirectionCount O z (Q.map O.subtype).roots=0) :
    strictDiskDirectionCount O z ((P-C i*Q).map O.subtype).roots=
      rootMultiplicity z (F.fiberPoly (IsLocalRing.residue O i)) := by
  have hb := strictDisk_actual_fiber_balance O P Q i hP hQ (IsAlgClosed.splits _)
    (IsAlgClosed.splits _) z
  dsimp only at hb
  rw [←hf] at hb
  obtain ⟨hn,hd⟩ := F.strictDisk_sub_num_denom (IsLocalRing.residue O i)
  rw [hn,hd,hpole,Int.natCast_zero] at hb
  have hq : rootMultiplicity z (Q.map (IsLocalRing.residue O))=0 := by
    rw [strictDisk_actual_polynomial_count O Q hQ (IsAlgClosed.splits _) z,hpole]
  have hdiv : F.map.denom∣Q.map (IsLocalRing.residue O) := by
    rw [hf]
    exact RatFunc.denom_div_dvd _ _
  have hden : rootMultiplicity z F.map.denom=0 := by
    have hle := rootMultiplicity_le_rootMultiplicity_of_dvd hQ hdiv z
    omega
  rw [hden,Int.natCast_zero] at hb
  simp only [sub_zero] at hb
  exact_mod_cast hb.symm

/-- The actual original fiber in a no-pole direction has multiplicity
exactly one whenever the reduced fiber is simple (each label with that
residue separately). -/
theorem strictDisk_boundary_simple (O : ValuationSubring K)
    (P Q : O[X]) (i : O) (z : IsLocalRing.ResidueField O)
    (F : InfinityPoleMap (IsLocalRing.ResidueField O))
    (hf : F.map=algebraMap _ _ (P.map (IsLocalRing.residue O)) /
      algebraMap _ _ (Q.map (IsLocalRing.residue O)))
    (hP : (P-C i*Q).map (IsLocalRing.residue O)≠0)
    (hQ : Q.map (IsLocalRing.residue O)≠0)
    (hpole : strictDiskDirectionCount O z (Q.map O.subtype).roots=0)
    (hs : rootMultiplicity z (F.fiberPoly (IsLocalRing.residue O i))=1) :
    strictDiskDirectionCount O z ((P-C i*Q).map O.subtype).roots=1 := by
  rw [strictDisk_boundary_count O P Q i z F hf hP hQ hpole,hs]

/-- Inseparable boundary supplies the actual ≥p fiber multiplicity in
a no-actual-pole direction with a marked residual preimage. -/
theorem strictDisk_boundary_inseparable_mass (O : ValuationSubring K)
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    (P Q : O[X]) (i : O) (z : IsLocalRing.ResidueField O)
    (F : InfinityPoleMap (IsLocalRing.ResidueField O))
    (hf : F.map=algebraMap _ _ (P.map (IsLocalRing.residue O)) /
      algebraMap _ _ (Q.map (IsLocalRing.residue O)))
    (hP : (P-C i*Q).map (IsLocalRing.residue O)≠0)
    (hQ : Q.map (IsLocalRing.residue O)≠0)
    (hpole : strictDiskDirectionCount O z (Q.map O.subtype).roots=0)
    (hw : F.W=0)
    (hr : 0<rootMultiplicity z (F.fiberPoly (IsLocalRing.residue O i))) :
    p≤strictDiskDirectionCount O z ((P-C i*Q).map O.subtype).roots := by
  rw [strictDisk_boundary_count O P Q i z F hf hP hQ hpole]
  exact Nat.le_of_dvd hr (F.strictDisk_inseparable_fiber p hw _ _)

/-- Per-label actual capacity in any chosen set of distinct finite
directions without actual poles. This is precisely the early label
bound used in the finite charge argument. -/
theorem strictDisk_boundary_label_cap (O : ValuationSubring K)
    (P Q : O[X]) (i : O) (S : Finset (IsLocalRing.ResidueField O))
    (F : InfinityPoleMap (IsLocalRing.ResidueField O))
    (hf : F.map=algebraMap _ _ (P.map (IsLocalRing.residue O)) /
      algebraMap _ _ (Q.map (IsLocalRing.residue O)))
    (hP : (P-C i*Q).map (IsLocalRing.residue O)≠0)
    (hQ : Q.map (IsLocalRing.residue O)≠0)
    (hpole : ∀ z∈S,strictDiskDirectionCount O z (Q.map O.subtype).roots=0) :
    (∑ z∈S,strictDiskDirectionCount O z ((P-C i*Q).map O.subtype).roots)≤F.M := by
  classical
  let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
  calc
    _ = ∑ z∈S,rootMultiplicity z (F.fiberPoly (IsLocalRing.residue O i)) := by
      apply Finset.sum_congr rfl
      intro z hz
      exact strictDisk_boundary_count O P Q i z F hf hP hQ (hpole z hz)
    _ ≤ ∑ z∈(S∪(F.fiberPoly (IsLocalRing.residue O i)).roots.toFinset),
      rootMultiplicity z (F.fiberPoly (IsLocalRing.residue O i)) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _=>Nat.zero_le _)
    _ = _ := (rootMultiplicity_sum _ _ (fun a ha=>Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ha))).trans (F.fiberPoly_degree _)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_sub_num_denom
#print axioms Conjectures.Erdos.P931.strictDisk_boundary_count
#print axioms Conjectures.Erdos.P931.strictDisk_boundary_simple
#print axioms Conjectures.Erdos.P931.strictDisk_boundary_inseparable_mass
#print axioms Conjectures.Erdos.P931.strictDisk_boundary_label_cap
