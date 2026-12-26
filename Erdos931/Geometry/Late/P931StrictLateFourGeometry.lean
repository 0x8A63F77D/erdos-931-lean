module
public import Erdos931.Geometry.Interior.StrictInteriorPoleRatios
public import Erdos931.Geometry.Late.StrictLateFourActualUpper

@[expose] public section

namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder
noncomputable section

theorem strictInterior_lateFour_exceptional
    (F G : InfinityPoleMap ℂ) (k : ℕ) (hk : 25≤k)
    (hgeom : StrictInteriorGeometry F G k 4) :
    (exceptional (strictAPLabels k) (strictAPLabels 4) F G).card≤1 := by
  have hk' : comparableCenterGrid k=strictAPLabels k :=
    StrictInteriorGeometry.centeredLabels_eq k (by omega)
  have hl' : comparableCenterGrid 4=strictAPLabels 4 :=
    StrictInteriorGeometry.centeredLabels_eq 4 (by decide)
  have he := hgeom.exceptional_subset F G k 4
  rw [hk',hl'] at he
  exact (Finset.card_le_card he).trans (by simp)

theorem strictInterior_lateFour_sameMode (F G : InfinityPoleMap ℂ) (k : ℕ)
    (hgeom : StrictInteriorGeometry F G k 4) : F.Q≠0 → G.Q≠0 := by
  intro hf hg
  rcases hgeom.sameMode with h|h
  · exact hf h.1
  · have hp := G.M_pos
    omega

theorem strictInterior_lateFour_smallPrime_degree
    (F G : InfinityPoleMap ℂ) (k : ℕ) (hk : 25≤k)
    (hgeom : StrictInteriorGeometry F G k 4)
    (hNagura : strictNagura) (hDisk : strictSmallPrimeDiskInequality k 4 F.M G.M) :
    36<F.M := by
  exact strictLateFour_allLength_smallPrime_degree k F.M G.M hk F.M_pos
    hgeom.lowerWindow hgeom.upperWindow hNagura hDisk

theorem strictInterior_lateFour_of_mixed
    (F G : InfinityPoleMap ℂ) (k : ℕ) (hk : 25≤k)
    (hgeom : StrictInteriorGeometry F G k 4)
    (hNagura : strictNagura) (hDisk : strictSmallPrimeDiskInequality k 4 F.M G.M)
    (hMixed : strictLateFourMixedFactorInput k F G
      (by rintro ⟨c,hc⟩; exact by have hp := F.degree_lt; simp [hc] at hp)) :
    False := by
  exact strictLateFour_allLength_of_inputs k F G hk hgeom.strictDegree
    hgeom.lowerWindow hgeom.upperWindow hgeom.samePoles
    (strictInterior_lateFour_exceptional F G k hk hgeom)
    (hgeom.infinity_ratio F G k 4) (hgeom.finite_ratio F G k 4) hgeom.primitive
    (by rintro ⟨c,hc⟩; exact by have hp := F.degree_lt; simp [hc] at hp)
    (by rintro ⟨c,hc⟩; exact by have hp := G.degree_lt; simp [hc] at hp)
    hNagura hDisk hMixed

end
end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_lateFour_exceptional
#print axioms P931.UpstreamCurve.strictInterior_lateFour_sameMode
#print axioms P931.UpstreamCurve.strictInterior_lateFour_smallPrime_degree
#print axioms P931.UpstreamCurve.strictInterior_lateFour_of_mixed
