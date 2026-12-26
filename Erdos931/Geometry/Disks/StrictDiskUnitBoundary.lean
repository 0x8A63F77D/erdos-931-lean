module
public import Erdos931.Geometry.Disks.StrictDiskGaussReduction
public import Erdos931.Geometry.Disks.StrictDiskLevelValue
public import Erdos931.Geometry.Disks.StrictDiskChildDegree

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

/-- An actual unit Gauss disk admits genuine common affine
normalization with both reduced polynomials nonzero. -/
theorem strictDisk_unit_boundary_normalize (O : ValuationSubring K)
    (P Q : K[X]) (hP : P≠0) (hQ : Q≠0) (x τ : K) (hτ : τ≠0)
    (h : strictDiskGaussRat O x (O.valuation τ) P Q=1) :
    ∃ c : K,c≠0 ∧ ∃ U V : O[X],
      U.map O.subtype=C c*(P.comp (C τ*X+C x)) ∧
      V.map O.subtype=C c*(Q.comp (C τ*X+C x)) ∧
      U.map (IsLocalRing.residue O)≠0 ∧ V.map (IsLocalRing.residue O)≠0 := by
  let L : K[X] := C τ*X+C x
  have hL : L.natDegree=1 := by simp [L,hτ]
  have hcomp (A : K[X]) (hA : A≠0) : A.comp L≠0 := by
    intro hz
    rcases comp_eq_zero_iff.mp hz with h'|⟨_,h'⟩
    · exact hA h'
    · have hh := congrArg natDegree h'
      rw [hL,natDegree_C] at hh
      omega
  unfold strictDiskGaussRat at h
  have ha := strictDisk_gaussPoly_ne_zero O x (O.valuation τ)
    (O.valuation.ne_zero_iff.mpr hτ) Q hQ
  have he : strictDiskGaussPoly O x (O.valuation τ) P=
      strictDiskGaussPoly O x (O.valuation τ) Q := by
    exact (div_eq_one_iff_eq ha).mp h
  rw [←strictDisk_affine_norm O P hP (IsAlgClosed.splits _) x τ hτ,
      ←strictDisk_affine_norm O Q hQ (IsAlgClosed.splits _) x τ hτ] at he
  obtain ⟨c,hc,U,V,hU,hV,hUr,hVr⟩:=strictDisk_unit_norm_dominant O _ _ (hcomp P hP)
    (hcomp Q hQ) (IsAlgClosed.splits _) (IsAlgClosed.splits _) he.ge
  exact ⟨c,hc,U,V,hU,hV,hUr,fun hz=>lt_irrefl _ (he ▸ hVr.mp hz)⟩

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_unit_boundary_normalize
