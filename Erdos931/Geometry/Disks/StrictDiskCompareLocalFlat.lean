module
public import Erdos931.Geometry.Disks.StrictDiskCompareEdgeSigns

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Precise actual finite-grid hypotheses needed for the normalized
comparison maximum principle. No global comparison/degree result is a
field. Edge geometry and terminal slopes are established separately;
the one substantive local geometric input is rejection of a high
early norm at a unit late boundary with a positive neighbor. -/
structure StrictDiskComparisonGrid (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ) (P Q U V : K[X]) (M D : ℕ) : Prop where
  strict : ∀ i < n,ρ i<ρ (i+1)
  nz : ∀ i≤n,ρ i≠0
  earlyNum : ∀ a∈P.roots,a∈A
  earlyDen : ∀ a∈Q.roots,a∈A
  lateNum : ∀ a∈U.roots,a∈A
  lateDen : ∀ a∈V.roots,a∈A
  gap : ∀ i < n,∀ x∈A,∀ y∈A,strictDiskDist O x y≤ρ i ∨ ρ (i+1)≤strictDiskDist O x y
  earlyCross : ∀ i < n,∀ x∈A,¬(strictDiskGaussRat O x (ρ i) P Q<1 ∧
    1<strictDiskGaussRat O x (ρ (i+1)) P Q ∨
    strictDiskGaussRat O x (ρ (i+1)) P Q<1 ∧ 1<strictDiskGaussRat O x (ρ i) P Q)
  lateCross : ∀ i < n,∀ x∈A,¬(strictDiskGaussRat O x (ρ i) U V<1 ∧
    1<strictDiskGaussRat O x (ρ (i+1)) U V ∨
    strictDiskGaussRat O x (ρ (i+1)) U V<1 ∧ 1<strictDiskGaussRat O x (ρ i) U V)
  boundary : ∀ i < n,∀ B∈strictDiskLevel O A (ρ i),
    (strictDiskLevelValue O (ρ i) B U V=1→
      1<strictDiskLevelValue O (ρ (i+1)) (strictDiskParentAt O A (ρ (i+1)) B) U V→
      strictDiskLevelValue O (ρ i) B P Q≤1) ∧
    (strictDiskLevelValue O (ρ (i+1)) (strictDiskParentAt O A (ρ (i+1)) B) U V=1→
      1<strictDiskLevelValue O (ρ i) B U V→
      strictDiskLevelValue O (ρ (i+1)) (strictDiskParentAt O A (ρ (i+1)) B) P Q≤1)
  terminal : ∀ i≤n,∀ B∈strictDiskLevel O A (ρ i),
    i=0 ∨ i=n → 1<strictDiskLevelCompare O (ρ i) B P Q U V M D →
    strictDiskCompareSlope P Q U V M D (decide (1<strictDiskLevelValue O (ρ i) B U V)) B=0

theorem strictDisk_level_noCross (O : ValuationSubring K) (A B : Finset K)
    (r s : O.ValueGroup) (hrs : r≤s) (hB : B∈strictDiskLevel O A r)
    (P Q : K[X])
    (hcross : ∀ x∈A,¬(strictDiskGaussRat O x r P Q<1 ∧ 1<strictDiskGaussRat O x s P Q ∨
      strictDiskGaussRat O x s P Q<1 ∧ 1<strictDiskGaussRat O x r P Q)) :
    ¬(strictDiskLevelValue O r B P Q<1 ∧ 1<strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q ∨
      strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q<1 ∧ 1<strictDiskLevelValue O r B P Q) := by
  obtain ⟨x,hx⟩:=strictDisk_level_nonempty O A B r hB
  have hxA := strictDisk_level_subset O A B r hB hx
  obtain ⟨hp,hBp⟩:=strictDisk_parentAt O A B r s hrs hB
  rw [strictDisk_levelValue_center O A B r hB x hx P Q,
     strictDisk_levelValue_center O A _ s hp x (hBp hx) P Q]
  exact hcross x hxA

/-- A global maximum >1 of the actual normalized comparison is flat
toward its parent and every immediate lower-level child. Actual
slope harmonicity, no strict crossing, and boundary rejection are
used explicitly. This includes the two terminal levels. -/
theorem strictDisk_compare_localFlat (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ) (P Q U V : K[X]) (M D : ℕ)
    (H : StrictDiskComparisonGrid O A ρ n P Q U V M D)
    (i : ℕ) (hi : i≤n) (B : Finset K) (hB : B∈strictDiskLevel O A (ρ i))
    (hhigh : 1<strictDiskLevelCompare O (ρ i) B P Q U V M D)
    (hmax : ∀ j≤n,∀ C∈strictDiskLevel O A (ρ j),
      strictDiskLevelCompare O (ρ j) C P Q U V M D≤
        strictDiskLevelCompare O (ρ i) B P Q U V M D) :
    (i < n →strictDiskLevelCompare O (ρ (i+1)) (strictDiskParentAt O A (ρ (i+1)) B) P Q U V M D=
      strictDiskLevelCompare O (ρ i) B P Q U V M D) ∧
    (0 < i →∀ C∈strictDiskLevelChildren O A B (ρ (i-1)),
      strictDiskLevelCompare O (ρ (i-1)) C P Q U V M D=
        strictDiskLevelCompare O (ρ i) B P Q U V M D) := by
  classical
  let mode := decide (1<strictDiskLevelValue O (ρ i) B U V)
  let q := strictDiskCompareSlope P Q U V M D mode
  have hF := strictDisk_levelCompare_high_early O (ρ i) B P Q U V M D hhigh
  have hout (hin : i < n) : q B≤0 ∧ (q B=0→
      strictDiskLevelCompare O (ρ (i+1)) (strictDiskParentAt O A (ρ (i+1)) B) P Q U V M D=
      strictDiskLevelCompare O (ρ i) B P Q U V M D) := by
    have hp := (strictDisk_parentAt O A B (ρ i) (ρ (i+1)) (H.strict i hin).le hB).1
    have hb : strictDiskLevelValue O (ρ i) B U V=1→
        strictDiskLevelValue O (ρ (i+1)) (strictDiskParentAt O A (ρ (i+1)) B) U V≤1 := by
      intro hz
      by_contra! hh
      exact hF.not_ge ((H.boundary i hin B hB).1 hz hh)
    exact strictDisk_compare_outward_sign O A B (ρ i) (ρ (i+1)) (H.nz i hi)
      (H.strict i hin) hB (H.gap i hin) P Q U V H.earlyNum H.earlyDen H.lateNum H.lateDen M D
      (hmax (i+1) hin _ hp) hhigh
      (strictDisk_level_noCross O A B _ _ (H.strict i hin).le hB P Q (H.earlyCross i hin))
      (strictDisk_level_noCross O A B _ _ (H.strict i hin).le hB U V (H.lateCross i hin)) hb
  have hinward (hin : 0 < i) (C : Finset K)
      (hC : C∈strictDiskLevelChildren O A B (ρ (i-1))) :
      0≤q C ∧ (q C=0→
        strictDiskLevelCompare O (ρ (i-1)) C P Q U V M D=
        strictDiskLevelCompare O (ρ i) B P Q U V M D) := by
    have hi' : i-1<n := by omega
    have he : i-1+1=i := by omega
    have hlt := H.strict (i-1) hi'
    rw [he] at hlt
    have hgap := H.gap (i-1) hi'
    rw [he] at hgap
    have hC' : C∈strictDiskLevel O A (ρ (i-1)) := (Finset.mem_filter.mp hC).1
    have hCB : C⊆B := (Finset.mem_filter.mp hC).2
    have hpar := (strictDisk_parentAt_eq_iff O A C B (ρ (i-1)) (ρ i) hlt.le hC' hB).mpr hCB
    have hECross := H.earlyCross (i-1) hi'
    have hLCross := H.lateCross (i-1) hi'
    rw [he] at hECross hLCross
    have hb : strictDiskLevelValue O (ρ i) (strictDiskParentAt O A (ρ i) C) U V=1→
        strictDiskLevelValue O (ρ (i-1)) C U V≤1 := by
      intro hz
      by_contra! hh
      have hh' := (H.boundary (i-1) hi' C hC').2
      rw [he] at hh'
      have h' := hh' hz hh
      rw [hpar] at h'
      exact hF.not_ge h'
    have hm : strictDiskLevelCompare O (ρ (i-1)) C P Q U V M D≤
        strictDiskLevelCompare O (ρ i) (strictDiskParentAt O A (ρ i) C) P Q U V M D := by
      rw [hpar]
      exact hmax (i-1) (by omega) C hC'
    have hh : 1<strictDiskLevelCompare O (ρ i) (strictDiskParentAt O A (ρ i) C) P Q U V M D := by
      rwa [hpar]
    have hs := strictDisk_compare_inward_sign O A C (ρ (i-1)) (ρ i) (H.nz (i-1) (by omega))
      hlt hC' hgap P Q U V H.earlyNum H.earlyDen H.lateNum H.lateDen M D hm hh
      (strictDisk_level_noCross O A C _ _ hlt.le hC' P Q hECross)
      (strictDisk_level_noCross O A C _ _ hlt.le hC' U V hLCross) hb
    dsimp only at hs
    rw [hpar] at hs
    exact hs
  have hsum (hin : 0 < i) :
      (∑ C∈strictDiskLevelChildren O A B (ρ (i-1)),q C)=q B := by
    have hlt := H.strict (i-1) (by omega : i-1<n)
    rw [show i-1+1=i by omega] at hlt
    exact strictDisk_compareSlope_harmonic O A B (ρ (i-1)) (ρ i) hlt.le hB P Q U V M D mode
  have hzero : q B=0 := by
    by_cases ht : i=0 ∨ i=n
    · exact H.terminal i hi B hB ht hhigh
    · have hi0 : 0 < i := Nat.pos_of_ne_zero (fun h=>ht (Or.inl h))
      have hin : i < n := lt_of_le_of_ne hi (fun h=>ht (Or.inr h))
      have hsum' := hsum hi0
      have hn : 0≤∑ C∈strictDiskLevelChildren O A B (ρ (i-1)),q C :=
        Finset.sum_nonneg (fun C hC=>(hinward hi0 C hC).1)
      have hp := (hout hin).1
      omega
  refine ⟨fun hin=>(hout hin).2 hzero,?_⟩
  intro hi0 C hC
  have hh : q C=0 := by
    have hsum' := hsum hi0
    rw [hzero] at hsum'
    have hc := (hinward hi0 C hC).1
    have he := Finset.add_sum_erase (strictDiskLevelChildren O A B (ρ (i-1))) q hC
    have hrest : 0≤∑ D∈(strictDiskLevelChildren O A B (ρ (i-1))).erase C,q D :=
      Finset.sum_nonneg (fun D hD=>(hinward hi0 D (Finset.mem_of_mem_erase hD)).1)
    omega
  exact (hinward hi0 C hC).2 hh

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_level_noCross
#print axioms Conjectures.Erdos.P931.strictDisk_compare_localFlat
