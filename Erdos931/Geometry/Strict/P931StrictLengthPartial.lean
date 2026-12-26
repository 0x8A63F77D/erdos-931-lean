module
public import Erdos931.Geometry.Late.P931StrictLateThreeComplete
public import Erdos931.Geometry.Late.P931StrictLateFourComplete
public import Erdos931.Geometry.Strict.P931StrictOddLateComplete
public import Erdos931.Geometry.Strict.P931StrictLongLateComplete

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder

/-- Joint actual geometry discharge of all late lengths except six and eight,
conditional only on the uniform small-prime disk inequality. -/
theorem strictInterior_length_bound_except_even68
    (F G : InfinityPoleMap ℂ) (k l : ℕ) (hl : 3≤l) (hlk : l≤k)
    (h6 : l≠6) (h8 : l≠8) (hgeom : StrictInteriorGeometry F G k l)
    (hDisk : strictSmallPrimeDiskInequality k l F.M G.M) : k≤24 := by
  by_cases hlong : 10≤l
  · exact strictInterior_longLate_bound F G k l hlong hlk hgeom hDisk
  by_cases h3 : l=3
  · subst l
    exact strictInterior_lateThree_bound F G k hgeom hDisk
  by_cases h4 : l=4
  · subst l
    exact strictInterior_lateFour_bound F G k hgeom hDisk
  have hodd : l=5 ∨ l=7 ∨ l=9 := by omega
  exact strictInterior_lateOdd_bound F G k l hodd hgeom hDisk

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_length_bound_except_even68
