module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType21Part0
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType21Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT21List : localBlocks ⟨1, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1)] := by decide +kernel
theorem secondEndpointT21 : typeCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT21List]
  simp only [List.all_cons, List.all_nil, secondEndpointT21B0, secondEndpointT21B1, secondEndpointT21B2, secondEndpointT21B3, secondEndpointT21B4, secondEndpointT21B5, secondEndpointT21B6, secondEndpointT21B7, secondEndpointT21B8, secondEndpointT21B9, secondEndpointT21B10, secondEndpointT21B11, secondEndpointT21B12, secondEndpointT21B13, secondEndpointT21B14, secondEndpointT21B15, secondEndpointT21B16, secondEndpointT21B17, secondEndpointT21B18, secondEndpointT21B19]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21

end Conjectures.Erdos.P931.JetThirdCore
