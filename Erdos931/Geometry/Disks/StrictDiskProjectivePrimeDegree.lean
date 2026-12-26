module
public import Erdos931.Geometry.Disks.StrictDiskProjectiveWronskian
public import Erdos931.Geometry.Projective.ProjectiveTransportSets

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

/-- A prime-to-p actual degree forces a pole order prime to p,
including a possible exterior pole. -/
theorem strictDisk_primeDegree_pole (p : ℕ) (g : RatFunc K) (hg : g≠0)
    (hd : ¬(p:ℤ)∣pDegree g) : ∃ P∈pPoles g,¬(p:ℤ)∣polePart P g := by
  by_contra! h
  apply hd
  rw [pDegree_eq_sum g hg]
  exact Finset.dvd_sum h

/-- In prime characteristic prime-to-p degree implies actual
separability, not just nonconstancy. -/
theorem strictDisk_primeDegree_separable (p : ℕ) [Fact p.Prime] [CharP K p]
    (g : RatFunc K) (hg : g≠0) (hd : ¬(p:ℤ)∣pDegree g) : wronskian g.num g.denom≠0 := by
  intro hw
  obtain ⟨P,hP,hn⟩:=strictDisk_primeDegree_pole p g hg hd
  have ho := (strictDisk_wronskian_zero_iff_order_dvd p g hg).mp hw P
  have hneg := (mem_pPoles g hg P).mp hP
  apply hn
  rw [polePart,max_eq_right (by omega)]
  exact dvd_neg.mpr ho

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_primeDegree_pole
#print axioms Conjectures.Erdos.P931.strictDisk_primeDegree_separable
