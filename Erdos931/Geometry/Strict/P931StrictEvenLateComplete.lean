module
public import Erdos931.Geometry.Interior.StrictInteriorPoleRatios
public import Erdos931.Geometry.Strict.StrictEvenLinearActualFactor
public import Erdos931.Bounds.Upper.StrictEvenLinearUpper
public import Erdos931.Geometry.Strict.StrictEvenMixedFactor
public import Erdos931.Geometry.Strict.StrictOddLinearPrime

@[expose] public section

namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder
noncomputable section

/-- Both remaining short even late lengths are excluded for every
strict slope and k≥25. The sole outstanding input is the actual
small-prime disk inequality; all reflected factor, rank, shift,
and multiplicative trace geometry is verified without Nagura or
Sabatino. -/
theorem strictInterior_lateEven_complete
    (F G : InfinityPoleMap ℂ) (k : ℕ) (i : Fin 2) (hk : 25≤k)
    (hgeom : StrictInteriorGeometry F G k (strictEvenLogLength i))
    (hDisk : strictSmallPrimeDiskInequality k (strictEvenLogLength i) F.M G.M) : False := by
  let l := strictEvenLogLength i
  have hl : l=6∨l=8 := by fin_cases i <;> decide
  have hM0 := strictOdd_projection_degree_lower k l 3 F.M G.M hk (by omega) (by omega)
    (by decide) F.M_pos hgeom.lowerWindow hgeom.upperWindow hDisk
  have hM : 6*(l-3)<F.M := by omega
  have hF : ¬∃ c : ℂ,F.map=RatFunc.C c := by
    rintro ⟨c,hc⟩
    have hp := F.degree_lt
    simp [hc] at hp
  have hG : ¬∃ c : ℂ,G.map=RatFunc.C c := by
    rintro ⟨c,hc⟩
    have hp := G.degree_lt
    simp [hc] at hp
  have hmode : F.Q≠0→G.Q≠0 := by
    intro hf hg
    rcases hgeom.sameMode with h|h
    · exact hf h.1
    · have hp := G.M_pos
      omega
  have hj : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1 := by
    have hk' : comparableCenterGrid k=strictAPLabels k :=
      StrictInteriorGeometry.centeredLabels_eq k (by omega)
    have hl' : comparableCenterGrid l=strictAPLabels l :=
      StrictInteriorGeometry.centeredLabels_eq l (by omega)
    have he := hgeom.exceptional_subset F G k l
    rw [hk',hl'] at he
    exact (Finset.card_le_card he).trans (by simp)
  obtain ⟨A,hA,hpos,hdeg,hcoeff,hAv,hcommon⟩ :=
    strictEven_actual_commonFactor k l F G hF hgeom.samePoles hj
      (hgeom.infinity_ratio F G k l) (hgeom.finite_ratio F G k l)
      hgeom.primitive hk hl hM
  obtain ⟨hY,hT,h11⟩ := strictEven_reflected_mixed i k F G hF hG
    hgeom.denominatorF hgeom.denominatorG hmode hgeom.primitive hM A hA hdeg hpos hAv
  have hn (h : ℂ) (hh : h≠0) : ¬Associated (strictFactorShift h A) A :=
    strictActualFactor_nonperiodic k l F.map G.map hF hG hgeom.primitive A hA.ne_zero hAv
      (by
        change A.natDegree<max G.M G.Q
        have hD := hgeom.strictDegree
        omega) h hh
  exact strictEven_factor_upper k l F.M G.M hk hl F.M_pos A hA hn hcommon hY hT h11

theorem strictInterior_lateEven_bound
    (F G : InfinityPoleMap ℂ) (k l : ℕ) (hl : l=6∨l=8)
    (hgeom : StrictInteriorGeometry F G k l)
    (hDisk : strictSmallPrimeDiskInequality k l F.M G.M) : k≤24 := by
  by_contra! hk
  rcases hl with rfl|rfl
  · exact strictInterior_lateEven_complete F G k 0 hk hgeom hDisk
  · exact strictInterior_lateEven_complete F G k 1 hk hgeom hDisk

end
end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_lateEven_complete
#print axioms P931.UpstreamCurve.strictInterior_lateEven_bound
