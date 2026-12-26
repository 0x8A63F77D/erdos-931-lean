module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType6Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT6List : localBlocks ⟨0, 1, 1, 3⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0)] := by decide +kernel
theorem secondEndpointT6 : typeCheck secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT6List]
  simp only [List.all_cons, List.all_nil, secondEndpointT6B0, secondEndpointT6B1, secondEndpointT6B2, secondEndpointT6B3, secondEndpointT6B4]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT6

end Conjectures.Erdos.P931.JetThirdCore
