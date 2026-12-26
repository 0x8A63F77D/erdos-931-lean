module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType16Part0
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType16Part1
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType16Part2
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType16Part3
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType16Part4
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType16Part5
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType16Part6
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType16Part7
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType16Part8
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType16Part9
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType16Part10
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType16Part11
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType16Part12

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT16List : localBlocks ⟨1, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (3,7), (4,0), (4,1), (4,2), (4,3), (4,4), (4,5), (4,6), (5,0), (5,1), (5,2), (5,3), (5,4), (5,5), (6,0), (6,1), (6,2), (6,3), (6,4), (7,0), (7,1), (7,2), (7,3), (8,0), (8,1), (8,2), (9,0), (9,1), (10,0)] := by decide +kernel
theorem thirdEndpointT16 : typeCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT16List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT16B0, thirdEndpointT16B1, thirdEndpointT16B2, thirdEndpointT16B3, thirdEndpointT16B4, thirdEndpointT16B5, thirdEndpointT16B6, thirdEndpointT16B7, thirdEndpointT16B8, thirdEndpointT16B9, thirdEndpointT16B10, thirdEndpointT16B11, thirdEndpointT16B12, thirdEndpointT16B13, thirdEndpointT16B14, thirdEndpointT16B15, thirdEndpointT16B16, thirdEndpointT16B17, thirdEndpointT16B18, thirdEndpointT16B19, thirdEndpointT16B20, thirdEndpointT16B21, thirdEndpointT16B22, thirdEndpointT16B23, thirdEndpointT16B24, thirdEndpointT16B25, thirdEndpointT16B26, thirdEndpointT16B27, thirdEndpointT16B28, thirdEndpointT16B29, thirdEndpointT16B30, thirdEndpointT16B31, thirdEndpointT16B32, thirdEndpointT16B33, thirdEndpointT16B34, thirdEndpointT16B35, thirdEndpointT16B36, thirdEndpointT16B37, thirdEndpointT16B38, thirdEndpointT16B39, thirdEndpointT16B40, thirdEndpointT16B41, thirdEndpointT16B42, thirdEndpointT16B43, thirdEndpointT16B44, thirdEndpointT16B45, thirdEndpointT16B46, thirdEndpointT16B47, thirdEndpointT16B48, thirdEndpointT16B49, thirdEndpointT16B50, thirdEndpointT16B51, thirdEndpointT16B52, thirdEndpointT16B53, thirdEndpointT16B54, thirdEndpointT16B55, thirdEndpointT16B56, thirdEndpointT16B57, thirdEndpointT16B58, thirdEndpointT16B59, thirdEndpointT16B60, thirdEndpointT16B61, thirdEndpointT16B62, thirdEndpointT16B63, thirdEndpointT16B64, thirdEndpointT16B65]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16

end Conjectures.Erdos.P931.JetThirdCore
