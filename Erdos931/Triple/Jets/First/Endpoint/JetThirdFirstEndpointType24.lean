module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType24Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT24List : localBlocks ⟨1, 1, 3, 1⟩ = [(0,0), (0,1), (0,2)] := by decide +kernel
theorem firstEndpointT24 : typeCheck firstEndpointCachedGroups ⟨1, 1, 3, 1⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT24List]
  simp only [List.all_cons, List.all_nil, firstEndpointT24B0, firstEndpointT24B1, firstEndpointT24B2]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT24

end Conjectures.Erdos.P931.JetThirdCore
