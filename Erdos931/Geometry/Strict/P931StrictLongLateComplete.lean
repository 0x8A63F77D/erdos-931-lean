module
public import Erdos931.Geometry.Strict.P931StrictLongLateBridge
public import Erdos931.Geometry.Strict.StrictLongPrimeBertrand

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder

/-- Actual normalized long-late exclusion with just the same unified
disk-tree premise as the short-late geometry. No external prime
interval theorem and no surface estimate. -/
theorem strictInterior_longLate_complete (F G : InfinityPoleMap ℂ) (k l : ℕ)
    (hk : 25≤k) (hl : 10≤l) (hlk : l≤k)
    (hgeom : StrictInteriorGeometry F G k l)
    (hDisk : strictSmallPrimeDiskInequality k l F.M G.M) : False := by
  have hlarge := strictLong_smallPrime_degree_bertrand k l F.M G.M hk hl hlk F.M_pos
    hgeom.strictDegree hgeom.lowerWindow hgeom.upperWindow hDisk
  exact strictInterior_longLate_exclusion F G k l hk hl hgeom hlarge

theorem strictInterior_longLate_bound (F G : InfinityPoleMap ℂ) (k l : ℕ)
    (hl : 10≤l) (hlk : l≤k) (hgeom : StrictInteriorGeometry F G k l)
    (hDisk : strictSmallPrimeDiskInequality k l F.M G.M) : k≤24 := by
  by_contra! hk
  exact strictInterior_longLate_complete F G k l hk hl hlk hgeom hDisk

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_longLate_complete
#print axioms P931.UpstreamCurve.strictInterior_longLate_bound
