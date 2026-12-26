module
public import Erdos931.Geometry.Strict.P931StrictFirstOrderBridge
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderNumericWeights

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Finset Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder

/-- Exact rational certificate and weight cell on actual centered
strict maps, without another projective normalization. -/
theorem strictInterior_firstOrder_of_witness
    (F G : InfinityPoleMap ℂ) (k l A B : ℕ) (a b : ℚ)
    (hk : 3≤k) (hl : 3≤l) (hgeom : StrictInteriorGeometry F G k l)
    {n N : ℕ} (cols : Fin N → Col n) (top : Col n)
    (hc : WeightCertificate k l A B a b cols top)
    (hw : ∃ w : Fin N → ℚ, TaylorOK (centeredLabels k) (centeredLabels l) A B
      (withTop univ) (plus 1 w) (plus top cols))
    (hz : InSlopeCell a b ((G.M:ℚ)/(F.M:ℚ))) : False := by
  obtain ⟨w,ht⟩ := hw
  have hM : 0 < (F.M:ℤ) := by exact_mod_cast F.M_pos
  have hh : InSlopeCell a b (((G.M:ℤ):ℚ)/((F.M:ℤ):ℚ)) := by simpa only [Int.cast_natCast] using hz
  exact strictInterior_firstOrder F G k l hk hl hgeom A B univ
    (fun i => (w i:ℂ)) cols top
    (centeredTaylorOK_map (Rat.castHom ℂ) k l A B univ w cols top ht)
    (admissible_of_weightCertificate k l A B a b cols top hc hM hh)

/-- The final first-order dispatcher only needs a single concrete witness
for the realized slope, not any new geometric premise. -/
theorem strictInterior_firstOrder_dispatch
    (F G : InfinityPoleMap ℂ) (k l : ℕ) (hk : 3≤k) (hl : 3≤l)
    (hgeom : StrictInteriorGeometry F G k l)
    (hcert : ∃ (n N A B : ℕ) (a b : ℚ) (cols : Fin N→Col n) (top : Col n),
      WeightCertificate k l A B a b cols top ∧
      (∃ w : Fin N → ℚ, TaylorOK (centeredLabels k) (centeredLabels l) A B
        (withTop univ) (plus 1 w) (plus top cols)) ∧
      InSlopeCell a b ((G.M:ℚ)/(F.M:ℚ))) : False := by
  obtain ⟨n,N,A,B,a,b,cols,top,hc,hw,hz⟩ := hcert
  exact strictInterior_firstOrder_of_witness F G k l A B a b hk hl hgeom cols top hc hw hz

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_firstOrder_of_witness
#print axioms P931.UpstreamCurve.strictInterior_firstOrder_dispatch
