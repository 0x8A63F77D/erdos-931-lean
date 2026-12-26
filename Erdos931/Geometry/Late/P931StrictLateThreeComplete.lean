module
public import Erdos931.Geometry.Interior.StrictInteriorPoleRatios
public import Erdos931.Geometry.Late.StrictLateThreeActualDegree
public import Erdos931.Geometry.Late.StrictLateThreeSmallPrime

@[expose] public section

namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder
noncomputable section

/-- The actual strict-interior late-three geometry forces M≤12 for
every k≥22 by a single sixfold differential kernel and actual
multiplicative trace, without Sabatino or any prime input. -/
theorem strictInterior_lateThree_degree
    (F G : InfinityPoleMap ℂ) (k : ℕ) (hk : 22≤k)
    (hgeom : StrictInteriorGeometry F G k 3) : F.M≤12 := by
  have hF : ¬∃ c : ℂ,F.map=RatFunc.C c := by
    rintro ⟨c,hc⟩
    have hp := F.degree_lt
    simp [hc] at hp
  have hG : ¬∃ c : ℂ,G.map=RatFunc.C c := by
    rintro ⟨c,hc⟩
    have hp := G.degree_lt
    simp [hc] at hp
  have hmode : F.Q≠0 → G.Q≠0 := by
    intro hf hg
    rcases hgeom.sameMode with h|h
    · exact hf h.1
    · have hp := G.M_pos
      omega
  have hk' : comparableCenterGrid k=strictAPLabels k :=
    StrictInteriorGeometry.centeredLabels_eq k (by omega)
  have hl' : comparableCenterGrid 3=strictAPLabels 3 :=
    StrictInteriorGeometry.centeredLabels_eq 3 (by decide)
  have he := hgeom.exceptional_subset F G k 3
  rw [hk',hl'] at he
  have hj : (exceptional (strictAPLabels k) (strictAPLabels 3) F G).card≤1 :=
    (Finset.card_le_card he).trans (by simp)
  exact strictLateThree_actual_degree k F G hk hF hG hgeom.denominatorF hgeom.denominatorG hmode
    hgeom.samePoles hj (hgeom.infinity_ratio F G k 3) (hgeom.finite_ratio F G k 3) hgeom.primitive

/-- Complete late-three length cutoff conditional solely on the
explicit nonarchimedean small-prime disk inequality. -/
theorem strictInterior_lateThree_complete
    (F G : InfinityPoleMap ℂ) (k : ℕ) (hk : 25≤k)
    (hgeom : StrictInteriorGeometry F G k 3)
    (hDisk : strictSmallPrimeDiskInequality k 3 F.M G.M) : False :=
  strictLateThree_smallPrime_excludes k F.M G.M hk F.M_pos
    (strictInterior_lateThree_degree F G k (by omega) hgeom)
    hgeom.lowerWindow hgeom.upperWindow hDisk

theorem strictInterior_lateThree_bound
    (F G : InfinityPoleMap ℂ) (k : ℕ) (hgeom : StrictInteriorGeometry F G k 3)
    (hDisk : strictSmallPrimeDiskInequality k 3 F.M G.M) : k≤24 := by
  by_contra! hk
  exact strictInterior_lateThree_complete F G k hk hgeom hDisk

end
end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_lateThree_degree
#print axioms P931.UpstreamCurve.strictInterior_lateThree_complete
#print axioms P931.UpstreamCurve.strictInterior_lateThree_bound
