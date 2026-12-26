module
public import Erdos931.Geometry.Disks.StrictDiskGlobalData
public import Erdos931.Geometry.Disks.StrictDiskSelectedBoundaries

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- At any comparison-bounded vertex, a strictly high early norm
forces a strictly high late norm. -/
theorem strictDisk_compare_forces_late_high (O : ValuationSubring K)
    (r : O.ValueGroup) (B : Finset K) (P Q U V : K[X]) (M D : ℕ) (hD : 0<D)
    (hcmp : strictDiskLevelCompare O r B P Q U V M D≤1)
    (hF : 1<strictDiskLevelValue O r B P Q) :
    1<strictDiskLevelValue O r B U V := by
  by_contra! hG
  unfold strictDiskLevelCompare at hcmp
  rw [max_eq_right hF.le,max_eq_left hG,one_pow,div_one] at hcmp
  exact (one_lt_pow₀ hF hD.ne').not_ge hcmp

/-- A selected prime-to-p early boundary which is not late-high
is an actual unit late boundary. Positive early degree provides a
genuine inward or outward branch with high early norm; comparison
forces high late norm there, and exact grid subdivision rules out
a strict crossing to late norm below one. -/
theorem strictDisk_selected_late_unit (O : ValuationSubring K) (A C : Finset K)
    (ρ : ℕ→O.ValueGroup) (n p i : ℕ)
    (P Q U V : K[X]) (M D : ℕ) (hD : 0<D)
    (G : StrictDiskGlobalData O A ρ n P Q U V M D)
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hSel : (i,C)∈strictDiskSelected O A ρ n p P Q)
    (hGlo : strictDiskLevelValue O (ρ (i+1)) C U V≤1) :
    strictDiskLevelValue O (ρ (i+1)) C U V=1 := by
  classical
  obtain ⟨hi,hC,hFunit,hpos,_⟩:=strictDisk_selected_facts O A ρ n p P Q i C hSel
  have hi' : i+1<n := by omega
  have hpositive : 0<(strictDiskClusterSlope P Q C).toNat+
      ∑ B∈strictDiskLevelChildren O A C (ρ i),(-strictDiskClusterSlope P Q B).toNat := by
    unfold strictDiskVertexDegree strictDiskBoundaryDegreeAt at hpos
    simp only [hFunit,ite_true] at hpos
    exact hpos
  apply le_antisymm hGlo
  by_contra! hGsmall
  by_cases hq : 0<strictDiskClusterSlope P Q C
  · let E := strictDiskParentAt O A (ρ (i+1+1)) C
    have hE : E∈strictDiskLevel O A (ρ (i+1+1)) :=
      (strictDisk_parentAt O A C _ _ (G.grid.strict (i+1) hi').le hC).1
    have he := strictDisk_levelValue_edge O A C (ρ (i+1)) (ρ (i+1+1))
      (G.grid.nz (i+1) hi'.le) (G.grid.strict (i+1) hi').le hC (G.grid.gap (i+1) hi')
      P Q hP hQ
    rw [hFunit,mul_one] at he
    have hw : 1<ρ (i+1+1)/ρ (i+1) := by
      rw [lt_div_iff₀ (pos_iff_ne_zero.mpr (G.grid.nz (i+1) hi'.le)),one_mul]
      exact G.grid.strict (i+1) hi'
    have hFhigh : 1<strictDiskLevelValue O (ρ (i+1+1)) E P Q := by
      rw [show strictDiskLevelValue O (ρ (i+1+1)) E P Q=_ from he]
      exact one_lt_zpow₀ hw hq
    have hGhigh := strictDisk_compare_forces_late_high O (ρ (i+1+1)) E P Q U V M D hD
      (G.compareLevel (i+1+1) hi' E hE) hFhigh
    exact strictDisk_level_noCross O A C _ _ (G.grid.strict (i+1) hi').le hC U V
      (G.grid.lateCross (i+1) hi') (Or.inl ⟨hGsmall,hGhigh⟩)
  · have hchild : ∃ B∈strictDiskLevelChildren O A C (ρ i),strictDiskClusterSlope P Q B<0 := by
      by_contra! hh
      have hsum : (∑ B∈strictDiskLevelChildren O A C (ρ i),(-strictDiskClusterSlope P Q B).toNat)=0 := by
        apply Finset.sum_eq_zero
        intro B hB
        have hge := hh B hB
        omega
      have hq0 : (strictDiskClusterSlope P Q C).toNat=0 := by omega
      rw [hq0,hsum] at hpositive
      omega
    obtain ⟨B,hB,hneg⟩:=hchild
    have hB' : B∈strictDiskLevel O A (ρ i) := (Finset.mem_filter.mp hB).1
    have hBC : B⊆C := (Finset.mem_filter.mp hB).2
    have hpar := (strictDisk_parentAt_eq_iff O A B C (ρ i) (ρ (i+1)) (G.grid.strict i (by omega)).le hB' hC).mpr hBC
    have he := strictDisk_levelValue_edge O A B (ρ i) (ρ (i+1)) (G.grid.nz i (by omega))
      (G.grid.strict i (by omega)).le hB' (G.grid.gap i (by omega)) P Q hP hQ
    rw [hpar,hFunit] at he
    have hw : 1<ρ (i+1)/ρ i := by
      rw [lt_div_iff₀ (pos_iff_ne_zero.mpr (G.grid.nz i (by omega))),one_mul]
      exact G.grid.strict i (by omega)
    have hFvalue : strictDiskLevelValue O (ρ i) B P Q=(ρ (i+1)/ρ i)^(-strictDiskClusterSlope P Q B) := by
      rw [zpow_neg]
      exact eq_inv_of_mul_eq_one_right he.symm
    have hFhigh : 1<strictDiskLevelValue O (ρ i) B P Q := by
      rw [hFvalue]
      exact one_lt_zpow₀ hw (neg_pos.mpr hneg)
    have hGhigh := strictDisk_compare_forces_late_high O (ρ i) B P Q U V M D hD
      (G.compareLevel i (by omega) B hB') hFhigh
    have hnc := strictDisk_level_noCross O A B _ _ (G.grid.strict i (by omega)).le hB' U V
      (G.grid.lateCross i (by omega))
    rw [hpar] at hnc
    exact hnc (Or.inr ⟨hGsmall,hGhigh⟩)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_compare_forces_late_high
#print axioms Conjectures.Erdos.P931.strictDisk_selected_late_unit
