module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType4Part0
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType4Part1
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType4Part2
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType4Part3
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType4Part4
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType4Part5
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType4Part6
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType4Part7
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType4Part8
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType4Part9

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT4List : localBlocks ⟨0, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1)] := by decide +kernel
theorem firstEndpointT4 : typeCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT4List]
  simp only [List.all_cons, List.all_nil, firstEndpointT4B0, firstEndpointT4B1, firstEndpointT4B2, firstEndpointT4B3, firstEndpointT4B4, firstEndpointT4B5, firstEndpointT4B6, firstEndpointT4B7, firstEndpointT4B8, firstEndpointT4B9, firstEndpointT4B10, firstEndpointT4B11, firstEndpointT4B12, firstEndpointT4B13, firstEndpointT4B14, firstEndpointT4B15, firstEndpointT4B16, firstEndpointT4B17, firstEndpointT4B18, firstEndpointT4B19, firstEndpointT4B20, firstEndpointT4B21, firstEndpointT4B22, firstEndpointT4B23, firstEndpointT4B24, firstEndpointT4B25, firstEndpointT4B26, firstEndpointT4B27, firstEndpointT4B28, firstEndpointT4B29, firstEndpointT4B30, firstEndpointT4B31, firstEndpointT4B32, firstEndpointT4B33, firstEndpointT4B34, firstEndpointT4B35, firstEndpointT4B36, firstEndpointT4B37, firstEndpointT4B38, firstEndpointT4B39, firstEndpointT4B40, firstEndpointT4B41]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4

end Conjectures.Erdos.P931.JetThirdCore
