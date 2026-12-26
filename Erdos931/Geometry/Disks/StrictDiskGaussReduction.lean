module
public import Erdos931.Geometry.Disks.StrictDiskGaussNorm

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- Strict inequality between literal Gauss values of the two
polynomials gives a common integral coefficient normalization with
nonzero numerator reduction and zero denominator reduction. Equality
gives both reductions nonzero. -/
theorem strictDisk_unit_norm_dominant (O : ValuationSubring K) (P Q : K[X])
    (hP : P≠0) (hQ : Q≠0) (hsP : P.Splits) (hsQ : Q.Splits)
    (h : strictDiskUnitNorm O Q≤strictDiskUnitNorm O P) :
    ∃ c : K,c≠0 ∧ ∃ U V : O[X],
      U.map O.subtype=C c*P ∧ V.map O.subtype=C c*Q ∧
      U.map (IsLocalRing.residue O)≠0 ∧
      (V.map (IsLocalRing.residue O)=0 ↔ strictDiskUnitNorm O Q<strictDiskUnitNorm O P) := by
  obtain ⟨a,ha,hPa,hav⟩ := strictDisk_unit_norm_realization O P hP hsP
  obtain ⟨b,hb,hQb,hbv⟩ := strictDisk_unit_norm_realization O Q hQ hsQ
  have ha' : O.valuation a≠0 := O.valuation.ne_zero_iff.mpr ha
  have hb' : O.valuation b≠0 := O.valuation.ne_zero_iff.mpr hb
  have hNP : strictDiskUnitNorm O P≠0 := by
    intro hz
    rw [hav,hz,inv_zero] at ha'
    exact ha' rfl
  have hNQ : strictDiskUnitNorm O Q≠0 := by
    intro hz
    rw [hbv,hz,inv_zero] at hb'
    exact hb' rfl
  have he : O.valuation (a/b)=strictDiskUnitNorm O Q/strictDiskUnitNorm O P := by
    rw [map_div₀,hav,hbv,inv_div_inv]
  have hm : a/b∈O := by
    rw [←O.valuation_le_one_iff,he,div_le_iff₀ (pos_iff_ne_zero.mpr hNP),one_mul]
    exact h
  let u : O := ⟨a/b,hm⟩
  let U := strictDiskNormalizedProduct O P.roots
  let V := strictDiskNormalizedProduct O Q.roots
  refine ⟨a,ha,U,C u*V,hPa,?_,strictDisk_reduced_nonzero O _,?_⟩
  · simp only [Polynomial.map_mul,map_C]
    change C (a/b)*V.map O.subtype=_
    rw [hQb,←mul_assoc,←map_mul,div_mul_cancel₀ _ hb]
  · rw [Polynomial.map_mul,map_C,mul_eq_zero]
    have hn : V.map (IsLocalRing.residue O)≠0 := strictDisk_reduced_nonzero O _
    rw [or_iff_left hn,C_eq_zero,IsLocalRing.residue_eq_zero_iff,O.valuation_lt_one_iff]
    change O.valuation (a/b)<1 ↔ _
    rw [he,div_lt_iff₀ (pos_iff_ne_zero.mpr hNP),one_mul]

/-- The high-norm disc hypothesis in the root-count lemma follows from
the actual Gauss value in the original affine coordinate. -/
theorem strictDisk_high_norm_actual [IsAlgClosed K] (O : ValuationSubring K)
    (F : InfinityPoleMap K) (x τ : K) (hτ : τ≠0)
    (h : strictDiskGaussPoly O x (O.valuation τ) F.map.denom <
         strictDiskGaussPoly O x (O.valuation τ) F.map.num) :
    ∃ c : K,c≠0 ∧ ∃ U V : O[X],
      U.map O.subtype=C c*(F.map.num.comp (C τ*X+C x)) ∧
      V.map O.subtype=C c*(F.map.denom.comp (C τ*X+C x)) ∧
      U.map (IsLocalRing.residue O)≠0 ∧ V.map (IsLocalRing.residue O)=0 := by
  let L : K[X] := C τ*X+C x
  have hL : L.natDegree=1 := by simp [L,hτ]
  have hP : F.map.num≠0 := by
    intro hz
    have hd := F.degree_lt
    rw [hz,natDegree_zero] at hd
    omega
  have hcomp (A : K[X]) (hA : A≠0) : A.comp L≠0 := by
    intro hz
    rcases comp_eq_zero_iff.mp hz with h'|⟨_,h'⟩
    · exact hA h'
    · have hh := congrArg natDegree h'
      rw [hL,natDegree_C] at hh
      omega
  have hp := hcomp F.map.num hP
  have hq := hcomp F.map.denom F.map.denom_ne_zero
  have heP := strictDisk_affine_norm O F.map.num hP (IsAlgClosed.splits _) x τ hτ
  have heQ := strictDisk_affine_norm O F.map.denom F.map.denom_ne_zero (IsAlgClosed.splits _) x τ hτ
  rw [←heP,←heQ] at h
  obtain ⟨c,hc,U,V,hU,hV,hUr,hVr⟩ :=
    strictDisk_unit_norm_dominant O _ _ hp hq (IsAlgClosed.splits _) (IsAlgClosed.splits _) h.le
  exact ⟨c,hc,U,V,hU,hV,hUr,hVr.mpr h⟩

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_unit_norm_dominant
#print axioms Conjectures.Erdos.P931.strictDisk_high_norm_actual
