module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType24Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT24List : localBlocks ⟨1, 1, 3, 1⟩ = [(0,0), (0,1), (0,2)] := by decide +kernel
theorem secondEndpointT24 : typeCheck secondEndpointCachedGroups ⟨1, 1, 3, 1⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT24List]
  simp only [List.all_cons, List.all_nil, secondEndpointT24B0, secondEndpointT24B1, secondEndpointT24B2]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT24

end Conjectures.Erdos.P931.JetThirdCore
