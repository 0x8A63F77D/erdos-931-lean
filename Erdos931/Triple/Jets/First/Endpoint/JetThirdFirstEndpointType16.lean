module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType16Part0
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType16Part1
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType16Part2
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType16Part3
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType16Part4
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType16Part5
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType16Part6
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType16Part7
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType16Part8
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType16Part9
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType16Part10
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType16Part11
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType16Part12

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT16List : localBlocks ⟨1, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (3,7), (4,0), (4,1), (4,2), (4,3), (4,4), (4,5), (4,6), (5,0), (5,1), (5,2), (5,3), (5,4), (5,5), (6,0), (6,1), (6,2), (6,3), (6,4), (7,0), (7,1), (7,2), (7,3), (8,0), (8,1), (8,2), (9,0), (9,1), (10,0)] := by decide +kernel
theorem firstEndpointT16 : typeCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT16List]
  simp only [List.all_cons, List.all_nil, firstEndpointT16B0, firstEndpointT16B1, firstEndpointT16B2, firstEndpointT16B3, firstEndpointT16B4, firstEndpointT16B5, firstEndpointT16B6, firstEndpointT16B7, firstEndpointT16B8, firstEndpointT16B9, firstEndpointT16B10, firstEndpointT16B11, firstEndpointT16B12, firstEndpointT16B13, firstEndpointT16B14, firstEndpointT16B15, firstEndpointT16B16, firstEndpointT16B17, firstEndpointT16B18, firstEndpointT16B19, firstEndpointT16B20, firstEndpointT16B21, firstEndpointT16B22, firstEndpointT16B23, firstEndpointT16B24, firstEndpointT16B25, firstEndpointT16B26, firstEndpointT16B27, firstEndpointT16B28, firstEndpointT16B29, firstEndpointT16B30, firstEndpointT16B31, firstEndpointT16B32, firstEndpointT16B33, firstEndpointT16B34, firstEndpointT16B35, firstEndpointT16B36, firstEndpointT16B37, firstEndpointT16B38, firstEndpointT16B39, firstEndpointT16B40, firstEndpointT16B41, firstEndpointT16B42, firstEndpointT16B43, firstEndpointT16B44, firstEndpointT16B45, firstEndpointT16B46, firstEndpointT16B47, firstEndpointT16B48, firstEndpointT16B49, firstEndpointT16B50, firstEndpointT16B51, firstEndpointT16B52, firstEndpointT16B53, firstEndpointT16B54, firstEndpointT16B55, firstEndpointT16B56, firstEndpointT16B57, firstEndpointT16B58, firstEndpointT16B59, firstEndpointT16B60, firstEndpointT16B61, firstEndpointT16B62, firstEndpointT16B63, firstEndpointT16B64, firstEndpointT16B65]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16

end Conjectures.Erdos.P931.JetThirdCore
