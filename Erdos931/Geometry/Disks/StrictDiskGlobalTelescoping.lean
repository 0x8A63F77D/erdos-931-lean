module
public import Erdos931.Geometry.Disks.StrictDiskLevelHarmonic

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Exact global telescoping of radial slopes across an arbitrary
finite increasing radius grid. With w the indicator of positive
Gauss norm, every crossing edge contributes its actual signed flux;
the only surviving terms live at terminal radii. This statement uses
actual clusters and actual numerator/denominator root multiplicities,
not an abstract conservation assumption. -/
theorem strictDisk_global_telescoping (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ)
    (hρ : ∀ i<n,ρ i≤ρ (i+1)) (P Q : K[X]) (w : ℕ→Finset K→ℤ) :
    (∑ i∈Finset.range n,∑ B∈strictDiskLevel O A (ρ i),
      (w (i+1) (strictDiskParentAt O A (ρ (i+1)) B)-w i B)*strictDiskClusterSlope P Q B) =
      (∑ C∈strictDiskLevel O A (ρ n),w n C*strictDiskClusterSlope P Q C) -
      (∑ B∈strictDiskLevel O A (ρ 0),w 0 B*strictDiskClusterSlope P Q B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (fun i hi=>hρ i (hi.trans (Nat.lt_succ_self n)))]
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    rw [strictDisk_level_weighted_flow O A (ρ n) (ρ (n+1)) (hρ n (Nat.lt_succ_self _)) P Q (w (n+1))]
    ring

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_global_telescoping
