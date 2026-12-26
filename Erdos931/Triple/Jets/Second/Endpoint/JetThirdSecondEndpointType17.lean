module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType17Part0
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType17Part1
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType17Part2
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType17Part3
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType17Part4

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT17List : localBlocks ⟨1, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (1,4), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1), (3,2), (3,3), (4,0), (4,1), (4,2), (5,0), (5,1), (5,2), (6,0), (6,1), (7,0), (7,1), (8,0), (9,0)] := by decide +kernel
theorem secondEndpointT17 : typeCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT17List]
  simp only [List.all_cons, List.all_nil, secondEndpointT17B0, secondEndpointT17B1, secondEndpointT17B2, secondEndpointT17B3, secondEndpointT17B4, secondEndpointT17B5, secondEndpointT17B6, secondEndpointT17B7, secondEndpointT17B8, secondEndpointT17B9, secondEndpointT17B10, secondEndpointT17B11, secondEndpointT17B12, secondEndpointT17B13, secondEndpointT17B14, secondEndpointT17B15, secondEndpointT17B16, secondEndpointT17B17, secondEndpointT17B18, secondEndpointT17B19, secondEndpointT17B20, secondEndpointT17B21, secondEndpointT17B22, secondEndpointT17B23, secondEndpointT17B24, secondEndpointT17B25, secondEndpointT17B26, secondEndpointT17B27, secondEndpointT17B28, secondEndpointT17B29]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17

end Conjectures.Erdos.P931.JetThirdCore
