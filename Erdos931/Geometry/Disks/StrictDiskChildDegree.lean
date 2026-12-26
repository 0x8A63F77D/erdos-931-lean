module
public import Erdos931.Geometry.Disks.StrictDiskChildResidues

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

/-- Every reduced numerator or denominator root is a genuine child of
the boundary, by exact transfer of positive fiber mass. -/
theorem strictDisk_reduced_root_child (O : ValuationSubring K) (A C : Finset K)
    (P Q : K[X]) (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (U V : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(P.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(Q.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hUr : U.map (IsLocalRing.residue O)≠0) (hVr : V.map (IsLocalRing.residue O)≠0)
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O))) :
    (∀ z∈f.num.roots,z∈(strictDiskLevelChildren O A C r).image (strictDiskChildResidue O x τ)) ∧
    (∀ z∈f.denom.roots,z∈(strictDiskLevelChildren O A C r).image (strictDiskChildResidue O x τ)) := by
  classical
  have hn : f.num∣U.map (IsLocalRing.residue O) := by rw [hf]; exact RatFunc.num_div_dvd _ hVr
  have hd : f.denom∣V.map (IsLocalRing.residue O) := by rw [hf]; exact RatFunc.denom_div_dvd _ _
  have hf0 : f≠0 := by rw [hf]; exact div_ne_zero (RatFunc.algebraMap_ne_zero hUr) (RatFunc.algebraMap_ne_zero hVr)
  constructor
  · intro z hz
    have hpos := (rootMultiplicity_pos (RatFunc.num_ne_zero hf0)).mpr ((mem_roots (RatFunc.num_ne_zero hf0)).mp hz)
    have hle := rootMultiplicity_le_rootMultiplicity_of_dvd hUr hn z
    rw [strictDisk_actual_polynomial_count O U hUr (IsAlgClosed.splits _) z] at hle
    exact strictDisk_positive_direction_child O A C P hP x τ c hτ hc r hrs hC hx U hU z (hpos.trans_le hle)
  · intro z hz
    have hpos := (rootMultiplicity_pos (RatFunc.denom_ne_zero f)).mpr ((mem_roots (RatFunc.denom_ne_zero f)).mp hz)
    have hle := rootMultiplicity_le_rootMultiplicity_of_dvd hVr hd z
    rw [strictDisk_actual_polynomial_count O V hVr (IsAlgClosed.splits _) z] at hle
    exact strictDisk_positive_direction_child O A C Q hQ x τ c hτ hc r hrs hC hx V hV z (hpos.trans_le hle)

/-- Actual reduction degree equals the sum of positive outgoing slope
orders on the finite level tree. Child residues are injective and
exhaust the entire reduced support, including cancellation. -/
theorem strictDisk_level_boundary_degree (O : ValuationSubring K) (A C : Finset K)
    (P Q : K[X]) (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ O.valuation τ≤strictDiskDist O a b)
    (U V : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(P.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(Q.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hUr : U.map (IsLocalRing.residue O)≠0) (hVr : V.map (IsLocalRing.residue O)≠0)
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O))) :
    (strictDiskClusterSlope P Q C).toNat +
      ∑ B∈strictDiskLevelChildren O A C r,(-strictDiskClusterSlope P Q B).toNat =
      max f.num.natDegree f.denom.natDegree := by
  classical
  let J := strictDiskLevelChildren O A C r
  let σ := strictDiskChildResidue O x τ
  obtain ⟨hn,hd⟩ := strictDisk_reduced_root_child O A C P Q hP hQ x τ c hτ hc r hrs hC hx U V hU hV hUr hVr f hf
  have hdeg := strictDisk_boundary_degree O U V hUr hVr (J.image σ) f hf hn hd
  have hinj := strictDisk_child_residue_injective O A C x τ hτ r hrs hC hx hgap
  have hp (B : Finset K) (hB : B∈J) :=
    strictDisk_child_count_residue O A C B P hP x τ c hτ hc r hrs hC hx hB hgap U hU
  have hq (B : Finset K) (hB : B∈J) :=
    strictDisk_child_count_residue O A C B Q hQ x τ c hτ hc r hrs hC hx hB hgap V hV
  have hsum1 : (∑ z∈J.image σ,((strictDiskDirectionCount O z (V.map O.subtype).roots:ℤ)-
      strictDiskDirectionCount O z (U.map O.subtype).roots).toNat)=
      ∑ B∈J,(-strictDiskClusterSlope P Q B).toNat := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro B hB
    rw [hq B hB,hp B hB,strictDiskClusterSlope]
    congr 1
    ring
  have hsum2 : (∑ z∈J.image σ,((strictDiskDirectionCount O z (U.map O.subtype).roots:ℤ)-
      strictDiskDirectionCount O z (V.map O.subtype).roots))=
      strictDiskClusterSlope P Q C := by
    rw [Finset.sum_image hinj,←strictDisk_level_slope_harmonic O A C r _ hrs.le hC P Q]
    apply Finset.sum_congr rfl
    intro B hB
    rw [hp B hB,hq B hB,strictDiskClusterSlope]
  rw [hsum1,hsum2,add_comm] at hdeg
  exact hdeg

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_reduced_root_child
#print axioms Conjectures.Erdos.P931.strictDisk_level_boundary_degree
