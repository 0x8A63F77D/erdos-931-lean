module
public import Erdos931.Grid.P931FrozenGridDispatch
public import Erdos931.Grid.P931FrozenGridWitnessSamples

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Finset Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder
open Conjectures.Erdos.P931.GeneralFirstOrder.K14L13A1D1B7D6

theorem strictInterior_noMap_14_13 (F G : InfinityPoleMap ℂ)
    (hgeom : StrictInteriorGeometry F G 14 13)
    (hz : InSlopeCell 1 (7/6) ((G.M:ℚ)/(F.M:ℚ))) : False := by
  exact strictInterior_firstOrder_of_witness F G 14 13 1 1 1 (7/6)
    (by decide) (by decide) hgeom cols top weightCert witness hz
end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_noMap_14_13
