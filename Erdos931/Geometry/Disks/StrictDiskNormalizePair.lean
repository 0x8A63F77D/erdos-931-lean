module
public import Erdos931.Geometry.Disks.StrictDiskMixedCharacteristic

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- A genuine common coefficient normalization of two split
polynomials: divide by the larger Gauss value via comparing their
individual normalizing scalars in the valuation subring. At least
one reduction is nonzero. No rank-one valuation is required. -/
theorem strictDisk_normalize_pair (O : ValuationSubring K) (P Q : K[X])
    (hP : P≠0) (hQ : Q≠0) (hsP : P.Splits) (hsQ : Q.Splits) :
    ∃ c : K,c≠0 ∧ ∃ P' Q' : O[X],
      P'.map O.subtype=C c*P ∧ Q'.map O.subtype=C c*Q ∧
      (P'.map (IsLocalRing.residue O)≠0 ∨ Q'.map (IsLocalRing.residue O)≠0) := by
  obtain ⟨a,ha,hPa⟩ := strictDisk_polynomial_normalize O P hP hsP
  obtain ⟨b,hb,hQb⟩ := strictDisk_polynomial_normalize O Q hQ hsQ
  let U := strictDiskNormalizedProduct O P.roots
  let V := strictDiskNormalizedProduct O Q.roots
  have hU : U.map (IsLocalRing.residue O)≠0 := strictDisk_reduced_nonzero O _
  have hV : V.map (IsLocalRing.residue O)≠0 := strictDisk_reduced_nonzero O _
  by_cases h : a/b∈O
  · let u : O := ⟨a/b,h⟩
    refine ⟨a,ha,U,C u*V,hPa,?_,Or.inl hU⟩
    simp only [Polynomial.map_mul,map_C]
    change C (a/b)*V.map O.subtype=_
    rw [hQb,←mul_assoc,←map_mul,div_mul_cancel₀ _ hb]
  · have h' : b/a∈O := by
      have hd := (O.mem_or_inv_mem (a/b)).resolve_left h
      rwa [inv_div] at hd
    let u : O := ⟨b/a,h'⟩
    refine ⟨b,hb,C u*U,V,?_,hQb,Or.inr hV⟩
    simp only [Polynomial.map_mul,map_C]
    change C (b/a)*U.map O.subtype=_
    rw [hPa,←mul_assoc,←map_mul,div_mul_cancel₀ _ ha]

/-- The common scalar and affine unit-disc coordinate can be obtained
for actual split maps over an algebraically closed field. -/
theorem strictDisk_normalize_actual [IsAlgClosed K] (O : ValuationSubring K)
    (F : InfinityPoleMap K) (x r : K) (hr : r≠0) :
    ∃ c : K,c≠0 ∧ ∃ P Q : O[X],
      P.map O.subtype=C c*(F.map.num.comp (C r*X+C x)) ∧
      Q.map O.subtype=C c*(F.map.denom.comp (C r*X+C x)) ∧
      (P.map (IsLocalRing.residue O)≠0 ∨ Q.map (IsLocalRing.residue O)≠0) := by
  let L : K[X] := C r*X+C x
  have hL : L.natDegree=1 := by simp [L,hr]
  have hP : F.map.num≠0 := by
    intro hz
    have hd := F.degree_lt
    rw [hz,natDegree_zero] at hd
    omega
  have hcomp (A : K[X]) (hA : A≠0) : A.comp L≠0 := by
    intro hz
    rcases comp_eq_zero_iff.mp hz with h|⟨_,h⟩
    · exact hA h
    · have hh := congrArg natDegree h
      rw [hL,natDegree_C] at hh
      omega
  have hp := hcomp F.map.num hP
  have hq := hcomp F.map.denom F.map.denom_ne_zero
  exact strictDisk_normalize_pair O _ _ hp hq (IsAlgClosed.splits _) (IsAlgClosed.splits _)

/-- On a high-norm disc, the numerator reduction is nonzero and the
denominator vanishes. All integral labels then have exactly the same
actual root count in every finite residue direction. -/
theorem strictDisk_high_norm_count [IsAlgClosed K] (O : ValuationSubring K)
    (P Q : O[X]) (hP : P.map (IsLocalRing.residue O)≠0)
    (hQ : Q.map (IsLocalRing.residue O)=0) (i : O) (z : IsLocalRing.ResidueField O) :
    strictDiskDirectionCount O z ((P-C i*Q).map O.subtype).roots=
      rootMultiplicity z (P.map (IsLocalRing.residue O)) := by
  have he : (P-C i*Q).map (IsLocalRing.residue O)=P.map (IsLocalRing.residue O) := by
    simp [Polynomial.map_sub,Polynomial.map_mul,hQ]
  rw [←strictDisk_actual_polynomial_count O (P-C i*Q) (he ▸ hP) (IsAlgClosed.splits _) z,he]

theorem strictDisk_high_norm_all_labels [IsAlgClosed K] (O : ValuationSubring K)
    (P Q : O[X]) (hP : P.map (IsLocalRing.residue O)≠0)
    (hQ : Q.map (IsLocalRing.residue O)=0) (i : O) (z : IsLocalRing.ResidueField O)
    (hroot : 0<strictDiskDirectionCount O z ((P-C i*Q).map O.subtype).roots) :
    ∀ j : O,0<strictDiskDirectionCount O z ((P-C j*Q).map O.subtype).roots := by
  intro j
  rwa [strictDisk_high_norm_count O P Q hP hQ i z,←strictDisk_high_norm_count O P Q hP hQ j z]
    at hroot

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_normalize_pair
#print axioms Conjectures.Erdos.P931.strictDisk_normalize_actual
#print axioms Conjectures.Erdos.P931.strictDisk_high_norm_count
#print axioms Conjectures.Erdos.P931.strictDisk_high_norm_all_labels
