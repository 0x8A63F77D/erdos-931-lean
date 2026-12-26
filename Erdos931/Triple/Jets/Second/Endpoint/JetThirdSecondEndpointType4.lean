module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType4Part0
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType4Part1
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType4Part2
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType4Part3
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType4Part4
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType4Part5
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType4Part6
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType4Part7
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType4Part8
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType4Part9

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT4List : localBlocks ⟨0, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1)] := by decide +kernel
theorem secondEndpointT4 : typeCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT4List]
  simp only [List.all_cons, List.all_nil, secondEndpointT4B0, secondEndpointT4B1, secondEndpointT4B2, secondEndpointT4B3, secondEndpointT4B4, secondEndpointT4B5, secondEndpointT4B6, secondEndpointT4B7, secondEndpointT4B8, secondEndpointT4B9, secondEndpointT4B10, secondEndpointT4B11, secondEndpointT4B12, secondEndpointT4B13, secondEndpointT4B14, secondEndpointT4B15, secondEndpointT4B16, secondEndpointT4B17, secondEndpointT4B18, secondEndpointT4B19, secondEndpointT4B20, secondEndpointT4B21, secondEndpointT4B22, secondEndpointT4B23, secondEndpointT4B24, secondEndpointT4B25, secondEndpointT4B26, secondEndpointT4B27, secondEndpointT4B28, secondEndpointT4B29, secondEndpointT4B30, secondEndpointT4B31, secondEndpointT4B32, secondEndpointT4B33, secondEndpointT4B34, secondEndpointT4B35, secondEndpointT4B36, secondEndpointT4B37, secondEndpointT4B38, secondEndpointT4B39, secondEndpointT4B40, secondEndpointT4B41]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4

end Conjectures.Erdos.P931.JetThirdCore
