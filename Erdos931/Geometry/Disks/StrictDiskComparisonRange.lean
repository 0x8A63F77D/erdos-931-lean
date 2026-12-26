module
public import Erdos931.Geometry.Disks.StrictDiskAnnulusRange

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

private theorem strictDisk_same_side (O : ValuationSubring K) (a b : O.ValueGroup)
    (h : ¬(a<1 ∧ 1<b ∨ b<1 ∧ 1<a)) :
    (a≤1 ∧ b≤1) ∨ (1≤a ∧ 1≤b) := by
  rcases le_total a 1 with ha|ha
  · rcases le_total b 1 with hb|hb
    · exact Or.inl ⟨ha,hb⟩
    · rcases lt_or_eq_of_le ha with ha'|ha'
      · rcases lt_or_eq_of_le hb with hb'|hb'
        · exact False.elim (h (Or.inl ⟨ha',hb'⟩))
        · exact Or.inl ⟨ha,hb'.ge⟩
      · exact Or.inr ⟨ha'.ge,hb⟩
  · rcases le_total 1 b with hb|hb
    · exact Or.inr ⟨ha,hb⟩
    · rcases lt_or_eq_of_le ha with ha'|ha'
      · rcases lt_or_eq_of_le hb with hb'|hb'
        · exact False.elim (h (Or.inr ⟨hb',ha'⟩))
        · exact Or.inr ⟨ha,hb'.ge⟩
      · exact Or.inl ⟨ha'.ge,hb⟩

/-- Between two exact subdivided grid levels, a normalized
comparison bounded by one at both endpoints remains bounded by one
everywhere in the actual annulus. This is the final interpolation
step from finite vertices to arbitrary radii. -/
theorem strictDisk_comparison_annulus_bound (O : ValuationSubring K) (x : K)
    (r t s : O.ValueGroup) (hr : r≠0) (hrt : r≤t) (hts : t≤s)
    (P Q U V : K[X]) (M D : ℕ)
    (hP : ∀ a∈P.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hQ : ∀ a∈Q.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hU : ∀ a∈U.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hV : ∀ a∈V.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hF : ¬(strictDiskGaussRat O x r P Q<1 ∧ 1<strictDiskGaussRat O x s P Q ∨
      strictDiskGaussRat O x s P Q<1 ∧ 1<strictDiskGaussRat O x r P Q))
    (hG : ¬(strictDiskGaussRat O x r U V<1 ∧ 1<strictDiskGaussRat O x s U V ∨
      strictDiskGaussRat O x s U V<1 ∧ 1<strictDiskGaussRat O x r U V))
    (hrCmp : strictDiskComparison O x r P Q U V M D≤1)
    (hsCmp : strictDiskComparison O x s P Q U V M D≤1) :
    strictDiskComparison O x t P Q U V M D≤1 := by
  have hF' := strictDisk_gaussRat_range O x r t s hr hrt hts P Q hP hQ
  have hG' := strictDisk_gaussRat_range O x r t s hr hrt hts U V hU hV
  have h₁ : 1≤t/r := by rw [le_div_iff₀ (pos_iff_ne_zero.mpr hr),one_mul];exact hrt
  have h₂ : t/r≤s/r := by
    rw [div_le_iff₀ (pos_iff_ne_zero.mpr hr),div_mul_cancel₀ _ hr]
    exact hts
  rcases strictDisk_same_side O _ _ hF with ⟨hFr,hFs⟩|⟨hFr,hFs⟩
  · have hFt := hF'.2.trans (max_le hFr hFs)
    unfold strictDiskComparison strictDiskPositiveNorm
    rw [max_eq_left hFt,one_pow,div_le_iff₀ (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _),one_mul]
    exact one_le_pow₀ (le_max_left _ _)
  · have hFt := (le_min hFr hFs).trans hF'.1
    rcases strictDisk_same_side O _ _ hG with ⟨hGr,hGs⟩|⟨hGr,hGs⟩
    · have hGt := hG'.2.trans (max_le hGr hGs)
      have he := strictDisk_comparison_early_slope O x r s hr (hrt.trans hts) P Q U V hP hQ
        M D hFr hFs hGr hGs
      have he' := strictDisk_comparison_early_slope O x r t hr hrt P Q U V
        (fun a ha=>(hP a ha).imp_right (fun h=>hts.trans h))
        (fun a ha=>(hQ a ha).imp_right (fun h=>hts.trans h))
        M D hFr hFt hGr hGt
      rw [he'] 
      rw [he] at hsCmp
      exact (strictDisk_zpow_segment O _ _ _ h₁ h₂ _).2.trans (max_le hrCmp hsCmp)
    · have hGt := (le_min hGr hGs).trans hG'.1
      have he := strictDisk_comparison_slope O x r s hr (hrt.trans hts) P Q U V hP hQ hU hV
        M D hFr hFs hGr hGs
      have he' := strictDisk_comparison_slope O x r t hr hrt P Q U V
        (fun a ha=>(hP a ha).imp_right (fun h=>hts.trans h))
        (fun a ha=>(hQ a ha).imp_right (fun h=>hts.trans h))
        (fun a ha=>(hU a ha).imp_right (fun h=>hts.trans h))
        (fun a ha=>(hV a ha).imp_right (fun h=>hts.trans h))
        M D hFr hFt hGr hGt
      rw [he']
      rw [he] at hsCmp
      exact (strictDisk_zpow_segment O _ _ _ h₁ h₂ _).2.trans (max_le hrCmp hsCmp)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_comparison_annulus_bound
