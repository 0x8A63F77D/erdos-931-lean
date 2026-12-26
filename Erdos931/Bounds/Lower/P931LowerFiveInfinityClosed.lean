module
public import Erdos931.Bounds.Lower.P931LowerCompleteBridge
public import Erdos931.Bounds.Lower.LowerEndpointInfinityDegree

public section
noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931.LowerEndpoint Conjectures.Erdos.P931.ProjectiveTransport

/-- Discharge the precise infinity estimate in the actual upstream
5+3 reduction, using primitive generation for nonvanishing. -/
theorem five_actual_infinity_bound (F G : RatFunc ℂ)
    (hFden : F.denom=1) (hGden : G.denom=1)
    (hF : 0<F.num.natDegree) (hG : 0<G.num.natDegree)
    (hgen : IntermediateField.adjoin ℂ ({F,G} : Set (RatFunc ℂ))=⊤)
    (hend : 5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree) :
    (fibreCollisionResultant F.num G.num).natDegree≤
      F.num.natDegree*(G.num.natDegree-1)-(F.num.natDegree/3-1) := by
  let r := F.num.natDegree/3
  have hm : F.num.natDegree=3*r := by dsimp [r]; omega
  have hd : G.num.natDegree=4*r := by omega
  have hr : 0<r := by omega
  exact five_infinity_discriminant_degree r hr F.num G.num hm hd
    (fibreCollisionResultant_ne_zero F G hFden hGden hgen hG)

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.five_actual_infinity_bound
