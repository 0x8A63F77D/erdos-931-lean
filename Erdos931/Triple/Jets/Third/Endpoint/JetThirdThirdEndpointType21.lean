module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType21Part0
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType21Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT21List : localBlocks ⟨1, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1)] := by decide +kernel
theorem thirdEndpointT21 : typeCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT21List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT21B0, thirdEndpointT21B1, thirdEndpointT21B2, thirdEndpointT21B3, thirdEndpointT21B4, thirdEndpointT21B5, thirdEndpointT21B6, thirdEndpointT21B7, thirdEndpointT21B8, thirdEndpointT21B9, thirdEndpointT21B10, thirdEndpointT21B11, thirdEndpointT21B12, thirdEndpointT21B13, thirdEndpointT21B14, thirdEndpointT21B15, thirdEndpointT21B16, thirdEndpointT21B17, thirdEndpointT21B18, thirdEndpointT21B19]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21

end Conjectures.Erdos.P931.JetThirdCore
