module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType3Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT3List : localBlocks ⟨0, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (1,0)] := by decide +kernel
theorem secondEndpointT3 : typeCheck secondEndpointCachedGroups ⟨0, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT3List]
  simp only [List.all_cons, List.all_nil, secondEndpointT3B0, secondEndpointT3B1, secondEndpointT3B2, secondEndpointT3B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT3

end Conjectures.Erdos.P931.JetThirdCore
