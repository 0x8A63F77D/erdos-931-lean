module
public import Erdos931.Geometry.Disks.StrictDiskUnitBoundary

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

/-- At an actual unit-level vertex, choose an actual affine
coordinate and common coefficient normalization; the resulting
reduced rational map has degree equal to its positive radial
branch orders. This packages normalization with the actual child
residue theorem. -/
theorem strictDisk_unit_level_reduced (O : ValuationSubring K) (A C : Finset K)
    (P Q : K[X]) (hP : P≠0) (hQ : Q≠0)
    (hp : ∀ a∈P.roots,a∈A) (hq : ∀ a∈Q.roots,a∈A)
    (r s : O.ValueGroup) (hrs : r<s)
    (hC : C∈strictDiskLevel O A s)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ s≤strictDiskDist O a b)
    (hunit : strictDiskLevelValue O s C P Q=1) :
    ∃ x∈C,∃ τ : K,τ≠0 ∧ O.valuation τ=s ∧ ∃ c : K,c≠0 ∧ ∃ U V : O[X],
      U.map O.subtype=Polynomial.C c*(P.comp (Polynomial.C τ*X+Polynomial.C x)) ∧
      V.map O.subtype=Polynomial.C c*(Q.comp (Polynomial.C τ*X+Polynomial.C x)) ∧
      U.map (IsLocalRing.residue O)≠0 ∧ V.map (IsLocalRing.residue O)≠0 ∧
      ∃ f : RatFunc (IsLocalRing.ResidueField O),
      f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
        algebraMap _ _ (V.map (IsLocalRing.residue O)) ∧
      (strictDiskClusterSlope P Q C).toNat+
        ∑ B∈strictDiskLevelChildren O A C r,(-strictDiskClusterSlope P Q B).toNat =
        max f.num.natDegree f.denom.natDegree := by
  obtain ⟨x,hx⟩:=strictDisk_level_nonempty O A C s hC
  obtain ⟨τ,hτv⟩:=O.valuation_surjective s
  have hs : s≠0 := (lt_of_le_of_lt zero_le hrs).ne'
  have hτ : τ≠0 := by
    intro hz
    rw [hz,map_zero] at hτv
    exact hs hτv.symm
  have hu : strictDiskGaussRat O x (O.valuation τ) P Q=1 := by
    rwa [hτv,←strictDisk_levelValue_center O A C s hC x hx P Q]
  obtain ⟨c,hc,U,V,hU,hV,hUr,hVr⟩:=strictDisk_unit_boundary_normalize O P Q hP hQ x τ hτ hu
  let f : RatFunc (IsLocalRing.ResidueField O) :=
    algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O))
  refine ⟨x,hx,τ,hτ,hτv,c,hc,U,V,hU,hV,hUr,hVr,f,rfl,?_⟩
  have he := strictDisk_level_boundary_degree O A C P Q hp hq x τ c hτ hc r
    (by rwa [hτv]) (by rwa [hτv]) hx (by rwa [hτv]) U V hU hV hUr hVr f rfl
  exact he

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_unit_level_reduced
