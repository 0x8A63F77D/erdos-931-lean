module
public import Erdos931.Geometry.Disks.StrictDiskTailFlux

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- A comparison bounded by one at the actual lower terminal stays
bounded by one on the entire lower tail, including regular anchors
and every possible sign of the late map. -/
theorem strictDisk_lower_tail_comparison_le (O : ValuationSubring K) (A : Finset K)
    (x : K) (hx : x∈A) (r s : O.ValueGroup) (hr : 0<r) (hrs : r≤s)
    (hs : strictDiskLowerRadius O A s) (P Q U V : K[X])
    (hPn : P≠0) (hQn : Q≠0) (hUn : U≠0) (hVn : V≠0)
    (hcopF : IsCoprime P Q) (hcopG : IsCoprime U V)
    (hcommon : ∀ y : K,y∈Q.roots ↔ y∈V.roots)
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (M D : ℕ) (hprop : ∀ y∈Q.roots,(D:ℤ)*strictDiskSingletonSlope P Q y=
      (M:ℤ)*strictDiskSingletonSlope U V y)
    (hFr : strictDiskLowerSign O x r P Q) (hFs : strictDiskLowerSign O x s P Q)
    (hGr : strictDiskLowerSign O x r U V) (hGs : strictDiskLowerSign O x s U V)
    (hCmp : strictDiskComparison O x s P Q U V M D≤1) :
    strictDiskComparison O x r P Q U V M D≤1 := by
  have hcF := strictDisk_singleton_coprime_slope P Q hPn hQn hcopF x
  have hcG := strictDisk_singleton_coprime_slope U V hUn hVn hcopG x
  rcases lt_trichotomy (strictDiskSingletonSlope P Q x) 0 with hneg|hz|hpos
  · have hq : x∈Q.roots := by by_contra hn; exact hneg.not_ge (hcF.2.1 hn)
    have hv := (hcommon x).mp hq
    have hGneg := hcG.1 hv
    rw [strictDisk_lower_tail_comparison_const O A x hx r s hr hrs hs P Q U V hP hQ hU hV
      M D hFr hFs hGr hGs hneg hGneg (hprop x hq)] at hCmp
    exact hCmp
  · have hq : x∉Q.roots := fun h=>(hcF.1 h).ne hz
    have hv : x∉V.roots := fun h=>hq ((hcommon x).mpr h)
    have hG0 := hcG.2.1 hv
    have hFconst := strictDisk_lower_tail_slope O A x hx r s hr hrs hs P Q hP hQ
    change _=(s/r)^(strictDiskSingletonSlope P Q x)*_ at hFconst
    rw [hz,zpow_zero,one_mul] at hFconst
    rcases lt_or_eq_of_le hG0 with hGp|hGz
    · have hGr' := hGr.1 hGp
      have hGs' := hGs.1 hGp
      unfold strictDiskComparison strictDiskPositiveNorm at hCmp ⊢
      rw [max_eq_left hGr'.le,one_pow,div_one,←hFconst]
      rw [max_eq_left hGs'.le,one_pow,div_one] at hCmp
      exact hCmp
    · have hGconst := strictDisk_lower_tail_slope O A x hx r s hr hrs hs U V hU hV
      change _=(s/r)^(strictDiskSingletonSlope U V x)*_ at hGconst
      rw [←hGz,zpow_zero,one_mul] at hGconst
      unfold strictDiskComparison strictDiskPositiveNorm at hCmp ⊢
      rwa [←hFconst,←hGconst]
  · have hFlow := hFr.1 hpos
    unfold strictDiskComparison strictDiskPositiveNorm
    rw [max_eq_left hFlow.le,one_pow,div_le_iff₀ (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _),one_mul]
    exact one_le_pow₀ (le_max_left _ _)

/-- At the upper tail the same conclusion holds by full actual
infinity pole proportionality. -/
theorem strictDisk_upper_tail_comparison_le (O : ValuationSubring K) (A : Finset K)
    (x : K) (hx : x∈A) (r s : O.ValueGroup) (hr : strictDiskUpperRadius O A r) (hrs : r≤s)
    (P Q U V : K[X])
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (hPs : P.Splits) (hQs : Q.Splits) (hUs : U.Splits) (hVs : V.Splits)
    (M D : ℕ)
    (hFr : 1≤strictDiskGaussRat O x r P Q) (hFs : 1≤strictDiskGaussRat O x s P Q)
    (hGr : 1≤strictDiskGaussRat O x r U V) (hGs : 1≤strictDiskGaussRat O x s U V)
    (hprop : (D:ℤ)*((P.natDegree:ℤ)-Q.natDegree)=
      (M:ℤ)*((U.natDegree:ℤ)-V.natDegree))
    (hCmp : strictDiskComparison O x r P Q U V M D≤1) :
    strictDiskComparison O x s P Q U V M D≤1 := by
  rw [strictDisk_upper_tail_comparison_const O A x hx r s hr hrs P Q U V hP hQ hU hV
    hPs hQs hUs hVs M D hFr hFs hGr hGs hprop]
  exact hCmp

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_lower_tail_comparison_le
#print axioms Conjectures.Erdos.P931.strictDisk_upper_tail_comparison_le
