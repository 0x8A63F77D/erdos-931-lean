module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType17Part0
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType17Part1
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType17Part2
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType17Part3
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType17Part4

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT17List : localBlocks ⟨1, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (1,4), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1), (3,2), (3,3), (4,0), (4,1), (4,2), (5,0), (5,1), (5,2), (6,0), (6,1), (7,0), (7,1), (8,0), (9,0)] := by decide +kernel
theorem thirdEndpointT17 : typeCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT17List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT17B0, thirdEndpointT17B1, thirdEndpointT17B2, thirdEndpointT17B3, thirdEndpointT17B4, thirdEndpointT17B5, thirdEndpointT17B6, thirdEndpointT17B7, thirdEndpointT17B8, thirdEndpointT17B9, thirdEndpointT17B10, thirdEndpointT17B11, thirdEndpointT17B12, thirdEndpointT17B13, thirdEndpointT17B14, thirdEndpointT17B15, thirdEndpointT17B16, thirdEndpointT17B17, thirdEndpointT17B18, thirdEndpointT17B19, thirdEndpointT17B20, thirdEndpointT17B21, thirdEndpointT17B22, thirdEndpointT17B23, thirdEndpointT17B24, thirdEndpointT17B25, thirdEndpointT17B26, thirdEndpointT17B27, thirdEndpointT17B28, thirdEndpointT17B29]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17

end Conjectures.Erdos.P931.JetThirdCore
