module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType0Part0
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType0Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT0List : localBlocks ⟨0, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel
theorem secondEndpointT0 : typeCheck secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT0List]
  simp only [List.all_cons, List.all_nil, secondEndpointT0B0, secondEndpointT0B1, secondEndpointT0B2, secondEndpointT0B3, secondEndpointT0B4, secondEndpointT0B5, secondEndpointT0B6, secondEndpointT0B7, secondEndpointT0B8, secondEndpointT0B9, secondEndpointT0B10, secondEndpointT0B11, secondEndpointT0B12, secondEndpointT0B13, secondEndpointT0B14]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT0

end Conjectures.Erdos.P931.JetThirdCore
