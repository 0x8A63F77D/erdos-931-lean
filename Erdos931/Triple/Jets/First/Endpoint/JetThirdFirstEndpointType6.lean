module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType6Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT6List : localBlocks ⟨0, 1, 1, 3⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0)] := by decide +kernel
theorem firstEndpointT6 : typeCheck firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT6List]
  simp only [List.all_cons, List.all_nil, firstEndpointT6B0, firstEndpointT6B1, firstEndpointT6B2, firstEndpointT6B3, firstEndpointT6B4]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT6

end Conjectures.Erdos.P931.JetThirdCore
