module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointData0
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointData1
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointData2
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointData3

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
def thirdEndpointGroups : List ZJetGroup := thirdEndpointBatch0 ++ thirdEndpointBatch1 ++ thirdEndpointBatch2 ++ thirdEndpointBatch3
theorem thirdEndpointSupport : supportCellTest thirdEndpointGroups 15 16 12 = true := by
  simp only [thirdEndpointGroups, supportCell_append, thirdEndpointSupport0, thirdEndpointSupport1, thirdEndpointSupport2, thirdEndpointSupport3]
  rfl
theorem thirdEndpointExponentBound : ∀ g ∈ thirdEndpointGroups, g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
  intro g hg
  exact scaleExponentBound g.exponent (supportCell_sound thirdEndpointGroups 15 16 12 thirdEndpointSupport g hg).1.1
theorem thirdEndpointHeadCheck : 0 < evalCoeffs (headCoeffs thirdEndpointGroups 26 (-10)) (4/3:ℚ) := by decide +kernel
theorem thirdEndpointEndGroups : endpointGroupTest thirdEndpointGroups 16 12 [(2, 8), (10, 2), (18, -4), (26, -10)] = true := by
  simp only [thirdEndpointGroups, endpointGroup_append, thirdEndpointEndGroups0, thirdEndpointEndGroups1, thirdEndpointEndGroups2, thirdEndpointEndGroups3]
  rfl
theorem thirdEndpointEndZero0 : evalCoeffs (headCoeffs thirdEndpointGroups (2) (8)) (4/3:ℚ) = 0 := by decide +kernel
theorem thirdEndpointEndZero0_semantic : (thirdEndpointGroups.map (fun g => (groupWeight g (2) (8) : ℚ)*leadingValue g.exponent (4/3:ℚ))).sum=0 := endpoint_headZero thirdEndpointGroups (2) (8) _ thirdEndpointEndZero0
theorem thirdEndpointEndZero1 : evalCoeffs (headCoeffs thirdEndpointGroups (10) (2)) (4/3:ℚ) = 0 := by decide +kernel
theorem thirdEndpointEndZero1_semantic : (thirdEndpointGroups.map (fun g => (groupWeight g (10) (2) : ℚ)*leadingValue g.exponent (4/3:ℚ))).sum=0 := endpoint_headZero thirdEndpointGroups (10) (2) _ thirdEndpointEndZero1
theorem thirdEndpointEndZero2 : evalCoeffs (headCoeffs thirdEndpointGroups (18) (-4)) (4/3:ℚ) = 0 := by decide +kernel
theorem thirdEndpointEndZero2_semantic : (thirdEndpointGroups.map (fun g => (groupWeight g (18) (-4) : ℚ)*leadingValue g.exponent (4/3:ℚ))).sum=0 := endpoint_headZero thirdEndpointGroups (18) (-4) _ thirdEndpointEndZero2
theorem thirdEndpointPos : 0 < (thirdEndpointGroups.map (fun g => (groupWeight g 26 (-10) : ℚ)*leadingValue g.exponent (4/3:ℚ))).sum := endpoint_headPositive thirdEndpointGroups _ thirdEndpointHeadCheck

end Conjectures.Erdos.P931.JetThirdCore

#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointSupport
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointPos
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointEndGroups
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointEndZero0_semantic
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointEndZero1_semantic
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointEndZero2_semantic
