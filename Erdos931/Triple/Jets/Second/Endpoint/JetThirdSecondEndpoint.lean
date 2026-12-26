module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointData0
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointData1
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointData2
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointData3

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
def secondEndpointGroups : List ZJetGroup := secondEndpointBatch0 ++ secondEndpointBatch1 ++ secondEndpointBatch2 ++ secondEndpointBatch3
theorem secondEndpointSupport : supportCellTest secondEndpointGroups 28 30 24 = true := by
  simp only [secondEndpointGroups, supportCell_append, secondEndpointSupport0, secondEndpointSupport1, secondEndpointSupport2, secondEndpointSupport3]
  rfl
theorem secondEndpointExponentBound : ∀ g ∈ secondEndpointGroups, g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
  intro g hg
  exact scaleExponentBound g.exponent (supportCell_sound secondEndpointGroups 28 30 24 secondEndpointSupport g hg).1.1
theorem secondEndpointHeadCheck : 0 < evalCoeffs (headCoeffs secondEndpointGroups 26 (-10)) (5/4:ℚ) := by decide +kernel
theorem secondEndpointEndGroups : endpointGroupTest secondEndpointGroups 30 24 [(6, 6), (16, -2), (26, -10)] = true := by
  simp only [secondEndpointGroups, endpointGroup_append, secondEndpointEndGroups0, secondEndpointEndGroups1, secondEndpointEndGroups2, secondEndpointEndGroups3]
  rfl
theorem secondEndpointEndZero0 : evalCoeffs (headCoeffs secondEndpointGroups (6) (6)) (5/4:ℚ) = 0 := by decide +kernel
theorem secondEndpointEndZero0_semantic : (secondEndpointGroups.map (fun g => (groupWeight g (6) (6) : ℚ)*leadingValue g.exponent (5/4:ℚ))).sum=0 := endpoint_headZero secondEndpointGroups (6) (6) _ secondEndpointEndZero0
theorem secondEndpointEndZero1 : evalCoeffs (headCoeffs secondEndpointGroups (16) (-2)) (5/4:ℚ) = 0 := by decide +kernel
theorem secondEndpointEndZero1_semantic : (secondEndpointGroups.map (fun g => (groupWeight g (16) (-2) : ℚ)*leadingValue g.exponent (5/4:ℚ))).sum=0 := endpoint_headZero secondEndpointGroups (16) (-2) _ secondEndpointEndZero1
theorem secondEndpointPos : 0 < (secondEndpointGroups.map (fun g => (groupWeight g 26 (-10) : ℚ)*leadingValue g.exponent (5/4:ℚ))).sum := endpoint_headPositive secondEndpointGroups _ secondEndpointHeadCheck

end Conjectures.Erdos.P931.JetThirdCore

#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointSupport
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointPos
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointEndGroups
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointEndZero0_semantic
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointEndZero1_semantic
