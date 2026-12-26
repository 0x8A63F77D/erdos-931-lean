module
public import Erdos931.Geometry.Disks.StrictDiskChildDegree
public import Erdos931.Geometry.Disks.StrictDiskProjectiveChart

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

/-- Actual reduced finite projective order agrees with signed
radial root-minus-pole multiplicity of the genuine child. -/
theorem strictDisk_child_projective_order (O : ValuationSubring K) (A C B : Finset K)
    (P Q : K[X]) (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (hB : B∈strictDiskLevelChildren O A C r)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ O.valuation τ≤strictDiskDist O a b)
    (U V : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(P.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(Q.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hUr : U.map (IsLocalRing.residue O)≠0) (hVr : V.map (IsLocalRing.residue O)≠0)
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O))) :
    pOrder (some (strictDiskChildResidue O x τ B)) f =
      strictDiskClusterSlope P Q B := by
  let z := strictDiskChildResidue O x τ B
  have hb := strictDisk_actual_ratio_balance O U V hUr hVr (IsAlgClosed.splits _) (IsAlgClosed.splits _) z
  dsimp only at hb
  rw [←hf] at hb
  change _=_
  rw [strictDisk_child_count_residue O A C B P hP x τ c hτ hc r hrs hC hx hB hgap U hU,
    strictDisk_child_count_residue O A C B Q hQ x τ c hτ hc r hrs hC hx hB hgap V hV] at hb
  exact hb

/-- The reduced exterior order is the negative of the true radial
root-minus-pole slope at this boundary (conservation over all actual
finite child residues). -/
theorem strictDisk_outer_projective_order (O : ValuationSubring K) (A C : Finset K)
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
    pOrder none f = -strictDiskClusterSlope P Q C := by
  classical
  let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
  let J := strictDiskLevelChildren O A C r
  let σ := strictDiskChildResidue O x τ
  obtain ⟨hn,hd⟩ := strictDisk_reduced_root_child O A C P Q hP hQ x τ c hτ hc r hrs hC hx U V hU hV hUr hVr f hf
  have hinj := strictDisk_child_residue_injective O A C x τ hτ r hrs hC hx hgap
  have hsum : (f.num.natDegree:ℤ)-f.denom.natDegree=strictDiskClusterSlope P Q C := by
    rw [←rootMultiplicity_sum f.num (J.image σ) hn,←rootMultiplicity_sum f.denom (J.image σ) hd,
      Nat.cast_sum,Nat.cast_sum,←Finset.sum_sub_distrib,Finset.sum_image hinj,
      ←strictDisk_level_slope_harmonic O A C r _ hrs.le hC P Q]
    apply Finset.sum_congr rfl
    intro B hB
    exact strictDisk_child_projective_order O A C B P Q hP hQ x τ c hτ hc r hrs hC hx hB hgap U V hU hV hUr hVr f hf
  change -((f.num.natDegree:ℤ)-f.denom.natDegree)=_
  rw [hsum]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_child_projective_order
#print axioms Conjectures.Erdos.P931.strictDisk_outer_projective_order
