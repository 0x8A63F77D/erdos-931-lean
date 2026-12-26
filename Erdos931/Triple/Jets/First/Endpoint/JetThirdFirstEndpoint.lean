module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointData0
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointData1
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointData2
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointData3

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
def firstEndpointGroups : List ZJetGroup := firstEndpointBatch0 ++ firstEndpointBatch1 ++ firstEndpointBatch2 ++ firstEndpointBatch3
theorem firstEndpointSupport : supportCellTest firstEndpointGroups 6 7 6 = true := by
  simp only [firstEndpointGroups, supportCell_append, firstEndpointSupport0, firstEndpointSupport1, firstEndpointSupport2, firstEndpointSupport3]
  rfl
theorem firstEndpointExponentBound : ∀ g ∈ firstEndpointGroups, g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
  intro g hg
  exact scaleExponentBound g.exponent (supportCell_sound firstEndpointGroups 6 7 6 firstEndpointSupport g hg).1.1
theorem firstEndpointHeadCheck : 0 < evalCoeffs (headCoeffs firstEndpointGroups 26 (-10)) (7/6:ℚ) := by decide +kernel
theorem firstEndpointEndGroups : endpointGroupTest firstEndpointGroups 7 6 [(12, 2), (26, -10)] = true := by
  simp only [firstEndpointGroups, endpointGroup_append, firstEndpointEndGroups0, firstEndpointEndGroups1, firstEndpointEndGroups2, firstEndpointEndGroups3]
  rfl
theorem firstEndpointEndZero0 : evalCoeffs (headCoeffs firstEndpointGroups (12) (2)) (7/6:ℚ) = 0 := by decide +kernel
theorem firstEndpointEndZero0_semantic : (firstEndpointGroups.map (fun g => (groupWeight g (12) (2) : ℚ)*leadingValue g.exponent (7/6:ℚ))).sum=0 := endpoint_headZero firstEndpointGroups (12) (2) _ firstEndpointEndZero0
theorem firstEndpointPos : 0 < (firstEndpointGroups.map (fun g => (groupWeight g 26 (-10) : ℚ)*leadingValue g.exponent (7/6:ℚ))).sum := endpoint_headPositive firstEndpointGroups _ firstEndpointHeadCheck

end Conjectures.Erdos.P931.JetThirdCore

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointPos
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointEndZero0_semantic
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointSupport
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointEndGroups
