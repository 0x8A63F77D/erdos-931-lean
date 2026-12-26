module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType10Part0
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType10Part1
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType10Part2
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType10Part3
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType10Part4
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType10Part5
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType10Part6
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType10Part7
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType10Part8
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType10Part9

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT10List : localBlocks ⟨1, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (2,4), (3,0), (3,1), (3,2), (3,3), (3,4), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1), (5,2), (5,3), (6,0), (6,1), (6,2), (7,0), (7,1), (7,2), (8,0), (8,1), (9,0), (9,1), (10,0), (11,0)] := by decide +kernel
theorem thirdEndpointT10 : typeCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT10List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT10B0, thirdEndpointT10B1, thirdEndpointT10B2, thirdEndpointT10B3, thirdEndpointT10B4, thirdEndpointT10B5, thirdEndpointT10B6, thirdEndpointT10B7, thirdEndpointT10B8, thirdEndpointT10B9, thirdEndpointT10B10, thirdEndpointT10B11, thirdEndpointT10B12, thirdEndpointT10B13, thirdEndpointT10B14, thirdEndpointT10B15, thirdEndpointT10B16, thirdEndpointT10B17, thirdEndpointT10B18, thirdEndpointT10B19, thirdEndpointT10B20, thirdEndpointT10B21, thirdEndpointT10B22, thirdEndpointT10B23, thirdEndpointT10B24, thirdEndpointT10B25, thirdEndpointT10B26, thirdEndpointT10B27, thirdEndpointT10B28, thirdEndpointT10B29, thirdEndpointT10B30, thirdEndpointT10B31, thirdEndpointT10B32, thirdEndpointT10B33, thirdEndpointT10B34, thirdEndpointT10B35, thirdEndpointT10B36, thirdEndpointT10B37, thirdEndpointT10B38, thirdEndpointT10B39, thirdEndpointT10B40, thirdEndpointT10B41]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10

end Conjectures.Erdos.P931.JetThirdCore
