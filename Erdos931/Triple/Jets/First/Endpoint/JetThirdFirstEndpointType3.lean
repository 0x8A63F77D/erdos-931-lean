module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType3Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT3List : localBlocks ⟨0, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (1,0)] := by decide +kernel
theorem firstEndpointT3 : typeCheck firstEndpointCachedGroups ⟨0, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT3List]
  simp only [List.all_cons, List.all_nil, firstEndpointT3B0, firstEndpointT3B1, firstEndpointT3B2, firstEndpointT3B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT3

end Conjectures.Erdos.P931.JetThirdCore
