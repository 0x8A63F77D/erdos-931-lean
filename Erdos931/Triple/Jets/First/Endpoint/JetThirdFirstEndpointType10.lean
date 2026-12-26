module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType10Part0
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType10Part1
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType10Part2
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType10Part3
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType10Part4
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType10Part5
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType10Part6
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType10Part7
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType10Part8
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType10Part9

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT10List : localBlocks ⟨1, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (2,4), (3,0), (3,1), (3,2), (3,3), (3,4), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1), (5,2), (5,3), (6,0), (6,1), (6,2), (7,0), (7,1), (7,2), (8,0), (8,1), (9,0), (9,1), (10,0), (11,0)] := by decide +kernel
theorem firstEndpointT10 : typeCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT10List]
  simp only [List.all_cons, List.all_nil, firstEndpointT10B0, firstEndpointT10B1, firstEndpointT10B2, firstEndpointT10B3, firstEndpointT10B4, firstEndpointT10B5, firstEndpointT10B6, firstEndpointT10B7, firstEndpointT10B8, firstEndpointT10B9, firstEndpointT10B10, firstEndpointT10B11, firstEndpointT10B12, firstEndpointT10B13, firstEndpointT10B14, firstEndpointT10B15, firstEndpointT10B16, firstEndpointT10B17, firstEndpointT10B18, firstEndpointT10B19, firstEndpointT10B20, firstEndpointT10B21, firstEndpointT10B22, firstEndpointT10B23, firstEndpointT10B24, firstEndpointT10B25, firstEndpointT10B26, firstEndpointT10B27, firstEndpointT10B28, firstEndpointT10B29, firstEndpointT10B30, firstEndpointT10B31, firstEndpointT10B32, firstEndpointT10B33, firstEndpointT10B34, firstEndpointT10B35, firstEndpointT10B36, firstEndpointT10B37, firstEndpointT10B38, firstEndpointT10B39, firstEndpointT10B40, firstEndpointT10B41]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10

end Conjectures.Erdos.P931.JetThirdCore
