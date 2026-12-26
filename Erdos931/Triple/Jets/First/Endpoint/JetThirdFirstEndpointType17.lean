module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType17Part0
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType17Part1
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType17Part2
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType17Part3
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType17Part4

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT17List : localBlocks ⟨1, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (1,4), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1), (3,2), (3,3), (4,0), (4,1), (4,2), (5,0), (5,1), (5,2), (6,0), (6,1), (7,0), (7,1), (8,0), (9,0)] := by decide +kernel
theorem firstEndpointT17 : typeCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT17List]
  simp only [List.all_cons, List.all_nil, firstEndpointT17B0, firstEndpointT17B1, firstEndpointT17B2, firstEndpointT17B3, firstEndpointT17B4, firstEndpointT17B5, firstEndpointT17B6, firstEndpointT17B7, firstEndpointT17B8, firstEndpointT17B9, firstEndpointT17B10, firstEndpointT17B11, firstEndpointT17B12, firstEndpointT17B13, firstEndpointT17B14, firstEndpointT17B15, firstEndpointT17B16, firstEndpointT17B17, firstEndpointT17B18, firstEndpointT17B19, firstEndpointT17B20, firstEndpointT17B21, firstEndpointT17B22, firstEndpointT17B23, firstEndpointT17B24, firstEndpointT17B25, firstEndpointT17B26, firstEndpointT17B27, firstEndpointT17B28, firstEndpointT17B29]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17

end Conjectures.Erdos.P931.JetThirdCore
