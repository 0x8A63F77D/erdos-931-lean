module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType21Part0
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType21Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT21List : localBlocks ⟨1, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1)] := by decide +kernel
theorem firstEndpointT21 : typeCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT21List]
  simp only [List.all_cons, List.all_nil, firstEndpointT21B0, firstEndpointT21B1, firstEndpointT21B2, firstEndpointT21B3, firstEndpointT21B4, firstEndpointT21B5, firstEndpointT21B6, firstEndpointT21B7, firstEndpointT21B8, firstEndpointT21B9, firstEndpointT21B10, firstEndpointT21B11, firstEndpointT21B12, firstEndpointT21B13, firstEndpointT21B14, firstEndpointT21B15, firstEndpointT21B16, firstEndpointT21B17, firstEndpointT21B18, firstEndpointT21B19]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21

end Conjectures.Erdos.P931.JetThirdCore
