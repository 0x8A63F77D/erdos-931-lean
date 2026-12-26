module
public import Erdos931.Geometry.Disks.StrictDiskLevelValue

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section
variable {K : Type*} [Field K]

/-- Indicator of positive logarithmic Gauss height, without real
logarithms. -/
def strictDiskHighIndicator (O : ValuationSubring K) (a : O.ValueGroup) : ℤ :=
  if 1<a then 1 else 0

/-- On a subdivided actual edge, its change of high indicator times
the signed radial order equals the positive branch orders charged
to its unit-norm endpoints. No strict crossing is omitted. -/
theorem strictDisk_crossing_edge_flux (O : ValuationSubring K)
    (a b w : O.ValueGroup) (hw : 1<w) (ha : a≠0)
    (q : ℤ) (he : b=w^q*a)
    (hc : ¬(a<1 ∧ 1<b ∨ b<1 ∧ 1<a)) :
    (strictDiskHighIndicator O b-strictDiskHighIndicator O a)*q =
      (if a=1 then max q 0 else 0)+(if b=1 then max (-q) 0 else 0) := by
  classical
  have hp : ∀ h : 0<q,a<b := fun h=>by
    rw [he]
    have hh := one_lt_zpow₀ hw h
    simpa only [one_mul] using mul_lt_mul_of_pos_right hh (pos_iff_ne_zero.mpr ha)
  have hn : ∀ h : q<0,b<a := fun h=>by
    rw [he]
    have hh : w^q<1 := by simpa only [zpow_zero] using zpow_lt_zpow_right₀ hw h
    simpa only [one_mul] using mul_lt_mul_of_pos_right hh (pos_iff_ne_zero.mpr ha)
  have hz : q=0→a=b := fun h=>by rw [he,h,zpow_zero,one_mul]
  unfold strictDiskHighIndicator
  rcases lt_trichotomy a 1 with hal|hae|hah <;> rcases lt_trichotomy b 1 with hbl|hbe|hbh
  · simp [hal.asymm,hbl.asymm,hal.ne,hbl.ne]
  · have hq : 0≤q := by
      by_contra! h
      exact hal.not_ge (hbe ▸ (hn h).le)
    simp [hal.asymm,hbe,hal.ne,max_eq_right (by omega : -q≤0)]
  · exact False.elim (hc (Or.inl ⟨hal,hbh⟩))
  · have hq : q≤0 := by
      by_contra! h
      exact hbl.not_ge (hae ▸ (hp h).le)
    simp [hae,hbl.asymm,hbl.ne,max_eq_right hq]
  · have hq : q=0 := by
      rcases lt_trichotomy q 0 with h|h|h
      · exact False.elim ((hn h).ne (hbe.trans hae.symm))
      · exact h
      · exact False.elim ((hp h).ne (hae.trans hbe.symm))
    simp [hae,hbe,hq]
  · have hq : 0≤q := by
      by_contra! h
      exact hbh.not_ge (hae ▸ (hn h).le)
    simp [hae,hbh,hbh.ne',max_eq_left hq]
  · exact False.elim (hc (Or.inr ⟨hbl,hah⟩))
  · have hq : q≤0 := by
      by_contra! h
      exact hah.not_ge (hbe ▸ (hp h).le)
    simp [hah,hah.ne',hbe,max_eq_left (by omega : 0≤ -q)]
  · simp [hah,hbh,hah.ne',hbh.ne']

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_crossing_edge_flux
