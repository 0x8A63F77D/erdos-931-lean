module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType16Part0
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType16Part1
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType16Part2
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType16Part3
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType16Part4
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType16Part5
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType16Part6
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType16Part7
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType16Part8
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType16Part9
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType16Part10
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType16Part11
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType16Part12

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16List : localBlocks ⟨1, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (3,7), (4,0), (4,1), (4,2), (4,3), (4,4), (4,5), (4,6), (5,0), (5,1), (5,2), (5,3), (5,4), (5,5), (6,0), (6,1), (6,2), (6,3), (6,4), (7,0), (7,1), (7,2), (7,3), (8,0), (8,1), (8,2), (9,0), (9,1), (10,0)] := by decide +kernel
theorem secondEndpointT16 : typeCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT16List]
  simp only [List.all_cons, List.all_nil, secondEndpointT16B0, secondEndpointT16B1, secondEndpointT16B2, secondEndpointT16B3, secondEndpointT16B4, secondEndpointT16B5, secondEndpointT16B6, secondEndpointT16B7, secondEndpointT16B8, secondEndpointT16B9, secondEndpointT16B10, secondEndpointT16B11, secondEndpointT16B12, secondEndpointT16B13, secondEndpointT16B14, secondEndpointT16B15, secondEndpointT16B16, secondEndpointT16B17, secondEndpointT16B18, secondEndpointT16B19, secondEndpointT16B20, secondEndpointT16B21, secondEndpointT16B22, secondEndpointT16B23, secondEndpointT16B24, secondEndpointT16B25, secondEndpointT16B26, secondEndpointT16B27, secondEndpointT16B28, secondEndpointT16B29, secondEndpointT16B30, secondEndpointT16B31, secondEndpointT16B32, secondEndpointT16B33, secondEndpointT16B34, secondEndpointT16B35, secondEndpointT16B36, secondEndpointT16B37, secondEndpointT16B38, secondEndpointT16B39, secondEndpointT16B40, secondEndpointT16B41, secondEndpointT16B42, secondEndpointT16B43, secondEndpointT16B44, secondEndpointT16B45, secondEndpointT16B46, secondEndpointT16B47, secondEndpointT16B48, secondEndpointT16B49, secondEndpointT16B50, secondEndpointT16B51, secondEndpointT16B52, secondEndpointT16B53, secondEndpointT16B54, secondEndpointT16B55, secondEndpointT16B56, secondEndpointT16B57, secondEndpointT16B58, secondEndpointT16B59, secondEndpointT16B60, secondEndpointT16B61, secondEndpointT16B62, secondEndpointT16B63, secondEndpointT16B64, secondEndpointT16B65]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16

end Conjectures.Erdos.P931.JetThirdCore
