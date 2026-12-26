module
public import Erdos931.Geometry.Disks.StrictDiskActualThreshold
public import Erdos931.Geometry.Disks.StrictDiskAnnulusRange

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- On a genuine root-free annulus with nonzero radial slope, two
unit-level points are necessarily identical. -/
theorem strictDisk_unit_crossing_unique (O : ValuationSubring K)
    (x : K) (r s t u : O.ValueGroup) (hr : r≠0)
    (hrt : r≤t) (hts : t≤s) (hru : r≤u) (hus : u≤s)
    (P Q : K[X])
    (hP : P≠0) (hQ : Q≠0)
    (hgP : ∀ a∈P.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hgQ : ∀ a∈Q.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hne : strictDiskInnerCount O x r P.roots≠strictDiskInnerCount O x r Q.roots)
    (ht : strictDiskGaussRat O x t P Q=1) (hu : strictDiskGaussRat O x u P Q=1) :
    t=u := by
  have hex : (strictDiskInnerCount O x r P.roots:ℤ)-
      strictDiskInnerCount O x r Q.roots≠0 := by omega
  rw [strictDisk_gaussRat_slope O x r t hr hrt P Q
    (fun a ha=>(hgP a ha).imp_right (fun hs=>hts.trans hs))
    (fun a ha=>(hgQ a ha).imp_right (fun hs=>hts.trans hs))] at ht
  rw [strictDisk_gaussRat_slope O x r u hr hru P Q
    (fun a ha=>(hgP a ha).imp_right (fun hs=>hus.trans hs))
    (fun a ha=>(hgQ a ha).imp_right (fun hs=>hus.trans hs))] at hu
  have h0 : strictDiskGaussRat O x r P Q≠0 := div_ne_zero
    (strictDisk_gaussPoly_ne_zero O x r hr P hP)
    (strictDisk_gaussPoly_ne_zero O x r hr Q hQ)
  have he := mul_right_cancel₀ h0 (ht.trans hu.symm)
  have htu := (zpow_left_inj₀ zero_le zero_le hex).mp he
  exact (div_left_inj₀ hr).mp htu

variable [IsAlgClosed K]
/-- Every strict unit-level crossing in a root-free annulus has
nonzero slope and a unique intervening actual radius. -/
theorem strictDisk_strict_crossing (O : ValuationSubring K)
    (x : K) (r s : O.ValueGroup) (hr : r≠0) (hrs : r≤s)
    (P Q : K[X]) (hP : P≠0) (hQ : Q≠0)
    (hgP : ∀ a∈P.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hgQ : ∀ a∈Q.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hcross : strictDiskGaussRat O x r P Q<1 ∧ 1<strictDiskGaussRat O x s P Q ∨
      strictDiskGaussRat O x s P Q<1 ∧ 1<strictDiskGaussRat O x r P Q) :
    ∃ t : O.ValueGroup,r<t ∧ t<s ∧ strictDiskGaussRat O x t P Q=1 ∧
      ∀ u : O.ValueGroup,r≤u→u≤s→strictDiskGaussRat O x u P Q=1→u=t := by
  have hw : 1≤s/r := by rw [le_div_iff₀ (pos_iff_ne_zero.mpr hr),one_mul];exact hrs
  have he := strictDisk_gaussRat_slope O x r s hr hrs P Q hgP hgQ
  let n := strictDiskInnerCount O x r P.roots
  let m := strictDiskInnerCount O x r Q.roots
  have hdir : (strictDiskGaussRat O x r P Q<1 ∧ 1<strictDiskGaussRat O x s P Q→m<n) ∧
      (strictDiskGaussRat O x s P Q<1 ∧ 1<strictDiskGaussRat O x r P Q→n<m) := by
    constructor
    · intro h
      by_contra! hle
      have hd : (strictDiskInnerCount O x r P.roots:ℤ)-
          strictDiskInnerCount O x r Q.roots≤0 := by dsimp [n,m] at hle;omega
      have hpow : (s/r)^((strictDiskInnerCount O x r P.roots:ℤ)-
          strictDiskInnerCount O x r Q.roots)≤1 := by
        simpa only [zpow_zero] using zpow_le_zpow_right₀ hw hd
      have hh := mul_le_mul_of_nonneg_right hpow
        (show 0≤strictDiskGaussRat O x r P Q from zero_le)
      rw [←he,one_mul] at hh
      exact h.2.not_ge (hh.trans h.1.le)
    · intro h
      by_contra! hle
      have hd : 0≤(strictDiskInnerCount O x r P.roots:ℤ)-
          strictDiskInnerCount O x r Q.roots := by dsimp [n,m] at hle;omega
      have hpow := one_le_zpow₀ hw hd
      have hh := mul_le_mul_of_nonneg_right hpow
        (show 0≤strictDiskGaussRat O x r P Q from zero_le)
      rw [←he,one_mul] at hh
      exact h.2.not_ge (hh.trans h.1.le)
  have hx : ∃ t : O.ValueGroup,r≤t ∧ t≤s ∧ strictDiskGaussRat O x t P Q=1 := by
    rcases hcross with h|h
    · have hn := hdir.1 h
      have hdiff : 0<n-m := Nat.sub_pos_of_lt hn
      have hc : n=m+(n-m) := by omega
      obtain ⟨τ,_,h₁,h₂,h₃⟩ := strictDisk_actual_positive_threshold O x r s hr hrs P Q
        hP hQ hgP hgQ (n-m) hdiff hc h.1.le h.2.le
      exact ⟨O.valuation τ,h₁,h₂,h₃⟩
    · have hn := hdir.2 h
      have hdiff : 0<m-n := Nat.sub_pos_of_lt hn
      have hc : m=n+(m-n) := by omega
      obtain ⟨τ,_,h₁,h₂,h₃⟩ := strictDisk_actual_negative_threshold O x r s hr hrs P Q
        hP hQ hgP hgQ (m-n) hdiff hc h.2.le h.1.le
      exact ⟨O.valuation τ,h₁,h₂,h₃⟩
  obtain ⟨t,hrt,hts,ht⟩:=hx
  have hne : n≠m := by
    rcases hcross with h|h
    · exact (hdir.1 h).ne'
    · exact (hdir.2 h).ne
  have hrt' : r<t := by
    apply lt_of_le_of_ne hrt
    intro h
    rw [←h] at ht
    rcases hcross with hc|hc
    · exact hc.1.ne ht
    · exact hc.2.ne ht.symm
  have hts' : t<s := by
    apply lt_of_le_of_ne hts
    intro h
    rw [h] at ht
    rcases hcross with hc|hc
    · exact hc.2.ne ht.symm
    · exact hc.1.ne ht
  exact ⟨t,hrt',hts',ht,fun u hu₁ hu₂ hu=>
    strictDisk_unit_crossing_unique O x r s u t hr hu₁ hu₂ hrt hts P Q hP hQ hgP hgQ hne hu ht⟩

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_unit_crossing_unique
#print axioms Conjectures.Erdos.P931.strictDisk_strict_crossing
