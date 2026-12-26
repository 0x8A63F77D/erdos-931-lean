module
public import Erdos931.Geometry.Late.P931StrictLateFourGeometry
public import Erdos931.Geometry.Late.StrictLateFourBertrand
public import Erdos931.Geometry.Late.StrictLateFourMixedFactor

@[expose] public section

namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder
noncomputable section

/-- All early lengths k≥25 with late length four are excluded by the
normalized strict-interior geometry and the explicit disk inequality.
No Nagura, Sabatino, earlier length cutoff, finite certificates, or
extra common-factor/rank assumptions. -/
theorem strictInterior_lateFour_complete
    (F G : InfinityPoleMap ℂ) (k : ℕ) (hk : 25≤k)
    (hgeom : StrictInteriorGeometry F G k 4)
    (hDisk : strictSmallPrimeDiskInequality k 4 F.M G.M) : False := by
  have hM : 36<F.M := strictLateFour_smallPrime_degree_bertrand k F.M G.M hk
    F.M_pos hgeom.lowerWindow hgeom.upperWindow hDisk
  have hF : ¬∃ c : ℂ,F.map=RatFunc.C c := by
    rintro ⟨c,hc⟩
    have hp := F.degree_lt
    simp [hc] at hp
  have hG : ¬∃ c : ℂ,G.map=RatFunc.C c := by
    rintro ⟨c,hc⟩
    have hp := G.degree_lt
    simp [hc] at hp
  have hMixed : strictLateFourMixedFactorInput k F G hF := by
    intro A hA hpos hdeg _ hvan
    exact strictLateFour_reflected_mixed k F G hF hG
      hgeom.denominatorF hgeom.denominatorG
      (strictInterior_lateFour_sameMode F G k hgeom) hgeom.primitive
      hM A hA hdeg hpos hvan
  exact strictLateFour_actual_upper k F G hk hM hgeom.strictDegree hgeom.upperWindow
    hgeom.samePoles (strictInterior_lateFour_exceptional F G k hk hgeom)
    (hgeom.infinity_ratio F G k 4) (hgeom.finite_ratio F G k 4)
    hgeom.primitive hF hG hMixed

theorem strictInterior_lateFour_bound
    (F G : InfinityPoleMap ℂ) (k : ℕ)
    (hgeom : StrictInteriorGeometry F G k 4)
    (hDisk : strictSmallPrimeDiskInequality k 4 F.M G.M) : k≤24 := by
  by_contra! hk
  exact strictInterior_lateFour_complete F G k hk hgeom hDisk

end
end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_lateFour_complete
#print axioms P931.UpstreamCurve.strictInterior_lateFour_bound
