module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType4Part0
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType4Part1
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType4Part2
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType4Part3
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType4Part4
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType4Part5
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType4Part6
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType4Part7
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType4Part8
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType4Part9

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT4List : localBlocks ⟨0, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1)] := by decide +kernel
theorem thirdEndpointT4 : typeCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT4List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT4B0, thirdEndpointT4B1, thirdEndpointT4B2, thirdEndpointT4B3, thirdEndpointT4B4, thirdEndpointT4B5, thirdEndpointT4B6, thirdEndpointT4B7, thirdEndpointT4B8, thirdEndpointT4B9, thirdEndpointT4B10, thirdEndpointT4B11, thirdEndpointT4B12, thirdEndpointT4B13, thirdEndpointT4B14, thirdEndpointT4B15, thirdEndpointT4B16, thirdEndpointT4B17, thirdEndpointT4B18, thirdEndpointT4B19, thirdEndpointT4B20, thirdEndpointT4B21, thirdEndpointT4B22, thirdEndpointT4B23, thirdEndpointT4B24, thirdEndpointT4B25, thirdEndpointT4B26, thirdEndpointT4B27, thirdEndpointT4B28, thirdEndpointT4B29, thirdEndpointT4B30, thirdEndpointT4B31, thirdEndpointT4B32, thirdEndpointT4B33, thirdEndpointT4B34, thirdEndpointT4B35, thirdEndpointT4B36, thirdEndpointT4B37, thirdEndpointT4B38, thirdEndpointT4B39, thirdEndpointT4B40, thirdEndpointT4B41]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4

end Conjectures.Erdos.P931.JetThirdCore
