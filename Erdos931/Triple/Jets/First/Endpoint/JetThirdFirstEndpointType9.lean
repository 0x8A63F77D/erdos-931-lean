module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType9Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT9List : localBlocks ⟨0, 1, 2, 2⟩ = [(0,0), (0,1)] := by decide +kernel
theorem firstEndpointT9 : typeCheck firstEndpointCachedGroups ⟨0, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT9List]
  simp only [List.all_cons, List.all_nil, firstEndpointT9B0, firstEndpointT9B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT9

end Conjectures.Erdos.P931.JetThirdCore
