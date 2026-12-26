module
public import Erdos931.Geometry.Interior.P931StrictInteriorNormalization
public import Erdos931.Geometry.Interior.StrictInteriorPoleRatios
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderProjective

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder

/-- Every verified first-order witness on the centered labels can be
applied directly to actual strict-interior maps. Pole proportions
and the exceptional-point budget are derived from the actual chart,
not additional hypotheses of this bridge. -/
theorem strictInterior_firstOrder
    (F G : InfinityPoleMap ℂ) (k l : ℕ) (hk : 3≤k) (hl : 3≤l)
    (hgeom : StrictInteriorGeometry F G k l)
    {ι : Type*} {n : ℕ} (A B : ℕ) (s : Finset ι) (w : ι → ℂ)
    (c : ι → Col n) (top : Col n)
    (ht : TaylorOK (centeredLabels k) (centeredLabels l) A B
      (withTop s) (plus 1 w) (plus top c))
    (hw : admissible k l F.M G.M A B s c top) : False := by
  classical
  have hk' : comparableCenterGrid k=centeredLabels (K:=ℂ) k :=
    StrictInteriorGeometry.centeredLabels_eq k (by omega)
  have hl' : comparableCenterGrid l=centeredLabels (K:=ℂ) l :=
    StrictInteriorGeometry.centeredLabels_eq l (by omega)
  have he := hgeom.exceptional_subset F G k l
  rw [hk',hl'] at he
  have hj : (exceptional (centeredLabels k) (centeredLabels l) F G).card≤1 := by
    exact (Finset.card_le_card he).trans (by simp)
  apply slopeCriterion (centeredLabels k) (centeredLabels l) F G hgeom.samePoles hj
    (hgeom.infinity_ratio F G k l) (hgeom.finite_ratio F G k l) A B s w c top ht
  rw [cards,cards]
  exact hw

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_firstOrder
