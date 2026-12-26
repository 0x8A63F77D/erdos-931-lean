module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType10Part0
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType10Part1
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType10Part2
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType10Part3
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType10Part4
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType10Part5
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType10Part6
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType10Part7
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType10Part8
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType10Part9

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT10List : localBlocks ⟨1, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (2,4), (3,0), (3,1), (3,2), (3,3), (3,4), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1), (5,2), (5,3), (6,0), (6,1), (6,2), (7,0), (7,1), (7,2), (8,0), (8,1), (9,0), (9,1), (10,0), (11,0)] := by decide +kernel
theorem secondEndpointT10 : typeCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT10List]
  simp only [List.all_cons, List.all_nil, secondEndpointT10B0, secondEndpointT10B1, secondEndpointT10B2, secondEndpointT10B3, secondEndpointT10B4, secondEndpointT10B5, secondEndpointT10B6, secondEndpointT10B7, secondEndpointT10B8, secondEndpointT10B9, secondEndpointT10B10, secondEndpointT10B11, secondEndpointT10B12, secondEndpointT10B13, secondEndpointT10B14, secondEndpointT10B15, secondEndpointT10B16, secondEndpointT10B17, secondEndpointT10B18, secondEndpointT10B19, secondEndpointT10B20, secondEndpointT10B21, secondEndpointT10B22, secondEndpointT10B23, secondEndpointT10B24, secondEndpointT10B25, secondEndpointT10B26, secondEndpointT10B27, secondEndpointT10B28, secondEndpointT10B29, secondEndpointT10B30, secondEndpointT10B31, secondEndpointT10B32, secondEndpointT10B33, secondEndpointT10B34, secondEndpointT10B35, secondEndpointT10B36, secondEndpointT10B37, secondEndpointT10B38, secondEndpointT10B39, secondEndpointT10B40, secondEndpointT10B41]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10

end Conjectures.Erdos.P931.JetThirdCore
