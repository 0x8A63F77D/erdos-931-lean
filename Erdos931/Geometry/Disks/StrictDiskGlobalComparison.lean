module
public import Erdos931.Geometry.Disks.StrictDiskCompareLocalFlat
public import Erdos931.Geometry.Disks.StrictDiskLevelMaximum

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- The actual finite-grid normalized early/late maximum principle.
The local late-boundary rejection and terminal/reference conditions
are precisely stated in the grid structure. No global comparison
is assumed. -/
theorem strictDisk_global_level_comparison (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ) (P Q U V : K[X]) (M D : ℕ)
    (H : StrictDiskComparisonGrid O A ρ n P Q U V M D)
    (htop : strictDiskLevel O A (ρ n)={A})
    (hlow : ∃ i≤n,∃ B∈strictDiskLevel O A (ρ i),
      strictDiskLevelCompare O (ρ i) B P Q U V M D≤1) :
    ∀ i≤n,∀ B∈strictDiskLevel O A (ρ i),
      strictDiskLevelCompare O (ρ i) B P Q U V M D≤1 := by
  exact strictDisk_level_maximum O A ρ n (fun i hi=>(H.strict i hi).le) htop
    (fun i B=>strictDiskLevelCompare O (ρ i) B P Q U V M D) 1 hlow
    (strictDisk_compare_localFlat O A ρ n P Q U V M D H)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_global_level_comparison
