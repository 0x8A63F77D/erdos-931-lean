module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType9Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT9List : localBlocks ⟨0, 1, 2, 2⟩ = [(0,0), (0,1)] := by decide +kernel
theorem secondEndpointT9 : typeCheck secondEndpointCachedGroups ⟨0, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT9List]
  simp only [List.all_cons, List.all_nil, secondEndpointT9B0, secondEndpointT9B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT9

end Conjectures.Erdos.P931.JetThirdCore
