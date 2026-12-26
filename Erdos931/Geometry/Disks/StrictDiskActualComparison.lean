module
public import Erdos931.Geometry.Disks.StrictDiskComparisonAssembly
public import Erdos931.Geometry.Disks.StrictDiskTailComparisonBound

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- Convert actual vertex comparison into literal anchor-centered
Gauss comparison. -/
theorem strictDisk_center_comparison_of_level (O : ValuationSubring K) (A : Finset K)
    (r : O.ValueGroup) (P Q U V : K[X]) (M D : ℕ)
    (h : ∀ B∈strictDiskLevel O A r,strictDiskLevelCompare O r B P Q U V M D≤1)
    (x : K) (hx : x∈A) : strictDiskComparison O x r P Q U V M D≤1 := by
  obtain ⟨B,hB,hxB⟩:=strictDisk_level_cover O A r x hx
  have he := h B hB
  unfold strictDiskLevelCompare at he
  rw [strictDisk_levelValue_center O A B r hB x hxB P Q,
    strictDisk_levelValue_center O A B r hB x hxB U V] at he
  exact he

theorem strictDisk_comparison_on_grid_hull (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ) (P Q U V : K[X]) (M D : ℕ)
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (G : StrictDiskActualGrid O A ρ n P Q U V)
    (H : ∀ i≤n,∀ B∈strictDiskLevel O A (ρ i),
      strictDiskLevelCompare O (ρ i) B P Q U V M D≤1)
    (x : K) (hx : x∈A) (t : O.ValueGroup) (ht₁ : ρ 0≤t) (ht₂ : t≤ρ n) :
    strictDiskComparison O x t P Q U V M D≤1 := by
  rcases G.covers t ht₁ ht₂ with ⟨i,hi,rfl⟩|⟨i,hi,htlo,hthi⟩
  · exact strictDisk_center_comparison_of_level O A (ρ i) P Q U V M D (H i hi) x hx
  · exact strictDisk_comparison_annulus_bound O x (ρ i) t (ρ (i+1)) (G.nz i hi.le)
      htlo.le hthi.le P Q U V M D
      (fun a ha=>G.gap i hi x hx a (hP a ha))
      (fun a ha=>G.gap i hi x hx a (hQ a ha))
      (fun a ha=>G.gap i hi x hx a (hU a ha))
      (fun a ha=>G.gap i hi x hx a (hV a ha))
      (G.earlyCross i hi x hx) (G.lateCross i hi x hx)
      (strictDisk_center_comparison_of_level O A (ρ i) P Q U V M D (H i hi.le) x hx)
      (strictDisk_center_comparison_of_level O A (ρ (i+1)) P Q U V M D (H (i+1) hi) x hx)

variable [IsAlgClosed K]

/-- Instantiate the actual global finite grid comparison from
coprime common-pole maps and genuine terminal signs. The only
remaining geometric assumption is the local late-boundary rejection
from the marked-fiber argument. -/
theorem strictDisk_level_comparison_actual (O : ValuationSubring K) (A : Finset K)
    (hA : A.Nonempty) (ρ : ℕ→O.ValueGroup) (n : ℕ)
    (P Q U V : K[X]) (hPn : P≠0) (hQn : Q≠0) (hUn : U≠0) (hVn : V≠0)
    (hcopF : IsCoprime P Q) (hcopG : IsCoprime U V)
    (hcommon : ∀ x : K,x∈Q.roots ↔ x∈V.roots)
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (M D : ℕ) (hdeg : 0<P.natDegree)
    (hprop : ∀ x∈Q.roots,(D:ℤ)*strictDiskSingletonSlope P Q x=(M:ℤ)*strictDiskSingletonSlope U V x)
    (hpropInf : (D:ℤ)*((P.natDegree:ℤ)-Q.natDegree)=(M:ℤ)*((U.natDegree:ℤ)-V.natDegree))
    (G : StrictDiskActualGrid O A ρ n P Q U V)
    (hlo : strictDiskLowerRadius O A (ρ 0)) (hhi : strictDiskUpperRadius O A (ρ n))
    (hLow : ∀ x∈A,strictDiskLowerSign O x (ρ 0) P Q∧strictDiskLowerSign O x (ρ 0) U V)
    (hHigh : ∀ x∈A,1<strictDiskGaussRat O x (ρ n) P Q∧1<strictDiskGaussRat O x (ρ n) U V)
    (H : StrictDiskLateBoundaryReject O P Q U V) :
    ∀ i≤n,∀ B∈strictDiskLevel O A (ρ i),strictDiskLevelCompare O (ρ i) B P Q U V M D≤1 := by
  classical
  have hloUnit : ∀ B∈strictDiskLevel O A (ρ 0),strictDiskLevelValue O (ρ 0) B U V=1→
      strictDiskClusterSlope U V B=0 := by
    intro B hB hunit
    obtain ⟨x,hx,rfl⟩:=strictDisk_lowerLevel_singleton O A B (ρ 0) hlo hB
    rw [strictDisk_clusterSlope_singleton]
    rw [strictDisk_levelValue_center O A {x} (ρ 0) hB x (Finset.mem_singleton_self _) U V] at hunit
    exact strictDisk_lowerSign_unit_slope O x (ρ 0) U V (hLow x hx).2 hunit
  have hhiLate : ∀ B∈strictDiskLevel O A (ρ n),1<strictDiskLevelValue O (ρ n) B U V := by
    intro B hB
    obtain ⟨x,hx⟩:=strictDisk_level_nonempty O A B (ρ n) hB
    rw [strictDisk_levelValue_center O A B (ρ n) hB x hx U V]
    exact (hHigh x (strictDisk_level_subset O A B (ρ n) hB hx)).2
  have hterminal : ∀ i≤n,∀ B∈strictDiskLevel O A (ρ i),
      i=0 ∨ i=n → 1<strictDiskLevelCompare O (ρ i) B P Q U V M D →
      strictDiskCompareSlope P Q U V M D (decide (1<strictDiskLevelValue O (ρ i) B U V)) B=0 := by
    intro i hi B hB he hCmp
    have hmode : (if decide (1<strictDiskLevelValue O (ρ i) B U V) then
      1≤strictDiskLevelValue O (ρ i) B U V else strictDiskLevelValue O (ρ i) B U V≤1) := by
      by_cases h : 1<strictDiskLevelValue O (ρ i) B U V
      · rw [decide_eq_true h]
        exact h.le
      · rw [decide_eq_false h]
        exact le_of_not_gt h
    rcases he with h0|hn
    · subst i
      exact strictDisk_comparison_terminal_lower O A B (ρ 0) hlo hB P Q U V
        hPn hQn hUn hVn hcopF hcopG hcommon M D hprop hLow _ hCmp hmode
    · subst i
      exact strictDisk_comparison_terminal_upper O A B (ρ n) hhi hB P Q U V
        hP hQ hU hV (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _)
        M D hpropInf hHigh _ hmode
  let Hgrid : StrictDiskComparisonGrid O A ρ n P Q U V M D :=
    ⟨G.strict,G.nz,hP,hQ,hU,hV,G.gap,G.earlyCross,G.lateCross,
      strictDisk_comparison_grid_boundary O A ρ n P Q U V hUn hVn hU hV G hloUnit hhiLate H,
      hterminal⟩
  obtain ⟨B,hB,hCmp⟩:=strictDisk_lower_reference O A (ρ 0) hlo P Q U V hPn hQn hcopF
    (IsAlgClosed.splits _) hdeg hP (fun x hx=>(hLow x hx).1) M D
  exact strictDisk_global_level_comparison O A ρ n P Q U V M D Hgrid
    (strictDisk_upperLevel_single O A (ρ n) hhi hA) ⟨0,Nat.zero_le _,B,hB,hCmp⟩

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_center_comparison_of_level
#print axioms Conjectures.Erdos.P931.strictDisk_comparison_on_grid_hull
#print axioms Conjectures.Erdos.P931.strictDisk_level_comparison_actual
