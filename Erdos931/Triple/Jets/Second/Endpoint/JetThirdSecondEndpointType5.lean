module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType5Part0
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType5Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT5List : localBlocks ⟨0, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel
theorem secondEndpointT5 : typeCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT5List]
  simp only [List.all_cons, List.all_nil, secondEndpointT5B0, secondEndpointT5B1, secondEndpointT5B2, secondEndpointT5B3, secondEndpointT5B4, secondEndpointT5B5, secondEndpointT5B6, secondEndpointT5B7, secondEndpointT5B8, secondEndpointT5B9, secondEndpointT5B10, secondEndpointT5B11, secondEndpointT5B12, secondEndpointT5B13, secondEndpointT5B14]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5

end Conjectures.Erdos.P931.JetThirdCore
